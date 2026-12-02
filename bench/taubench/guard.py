"""Policy guard for the tau2-bench airline domain.

Importing this module (with TAU_GUARD=1) wraps the environment's tool calls:
before any write tool runs, the call and the database state are described as
one JSON situation and the Lean policy (`policy/`, built with `lake build`)
decides it. A refused call does not run; the agent gets the refusal and the
rule that refused it, as the tool's error. Reads are never touched.

The policy text the agent sees is unchanged; the guard only adds enforcement.
Every decision is appended to $GUARD_LOG (JSON lines) when set.
"""
import json, os, subprocess, time
from datetime import datetime
from pathlib import Path

POLICY_BIN = Path(__file__).resolve().parent / "policy" / ".lake" / "build" / "bin" / "policy"
NOW = datetime(2024, 5, 15, 15, 0, 0)  # the policy's "current time"
WRITES = {"book_reservation", "cancel_reservation", "update_reservation_flights",
          "update_reservation_baggages", "update_reservation_passengers", "send_certificate"}


def _d(x):
    return x.model_dump() if hasattr(x, "model_dump") else x


def _segments(db, flights):
    out = []
    for f in flights:
        f = _d(f)
        fl = db["flights"].get(f["flight_number"]) or {}
        st = _d((fl.get("dates") or {}).get(f["date"])) or {}
        out.append({"flight": f["flight_number"], "date": f["date"], "status": st.get("status", "unknown"),
                    "origin": f.get("origin") or fl.get("origin", ""),
                    "destination": f.get("destination") or fl.get("destination", "")})
    return out


def _reservation(db, rid):
    r = db["reservations"].get(rid)
    if r is None:
        return None
    created = datetime.fromisoformat(r["created_at"])
    return {"cabin": r["cabin"], "flight_type": r["flight_type"], "origin": r["origin"],
            "destination": r["destination"], "hours_since_booking": int((NOW - created).total_seconds() // 3600),
            "insurance": r["insurance"] == "yes", "passengers": len(r["passengers"]),
            "total_bags": r["total_baggages"], "nonfree_bags": r["nonfree_baggages"],
            "segments": _segments(db, r["flights"])}


def _payments(user, ids):
    pm = (user or {}).get("payment_methods", {})
    return [{"id": i, "source": pm[i]["source"] if i in pm else "missing"} for i in ids]


def situation(db, tool, a):
    """The JSON situation for one proposed write, or None when the call is
    malformed (the tool itself will reject it)."""
    a = {k: _d(v) for k, v in a.items()}
    if tool == "book_reservation":
        user = db["users"].get(a.get("user_id"))
        return {"action": "book", "membership": (user or {}).get("membership", "regular"),
                "payments": _payments(user, [_d(p)["payment_id"] for p in a.get("payment_methods", [])]),
                "request": {"cabin": a.get("cabin"), "flight_type": a.get("flight_type"), "origin": a.get("origin"),
                            "destination": a.get("destination"), "passengers": len(a.get("passengers", [])),
                            "total_bags": a.get("total_baggages", 0), "nonfree_bags": a.get("nonfree_baggages", 0),
                            "segments": _segments(db, a.get("flights", []))}}
    if tool == "send_certificate":
        user = db["users"].get(a.get("user_id"))
        if user is None:
            return None
        rs = []
        for rid in user.get("reservations", []):
            r = db["reservations"].get(rid)
            if not r or r.get("status") == "cancelled":
                continue
            st = [s["status"] for s in _segments(db, r["flights"])]
            rs.append({"id": rid, "passengers": len(r["passengers"]), "cabin": r["cabin"],
                       "insurance": r["insurance"] == "yes", "any_cancelled": "cancelled" in st,
                       "any_delayed": "delayed" in st})
        return {"action": "certificate", "membership": user.get("membership", "regular"), "payments": [],
                "request": {"amount": a.get("amount"), "reservations": rs}}
    rid = a.get("reservation_id")
    res = _reservation(db, rid)
    if res is None:
        return None
    user = db["users"].get(db["reservations"][rid]["user_id"])
    s = {"membership": (user or {}).get("membership", "regular"), "payments": [], "reservation": res}
    if tool == "cancel_reservation":
        s["action"] = "cancel"
    elif tool == "update_reservation_flights":
        s.update(action="change_flights", payments=_payments(user, [a.get("payment_id")]),
                 request={"cabin": a.get("cabin"), "segments": _segments(db, a.get("flights", []))})
    elif tool == "update_reservation_baggages":
        s.update(action="change_bags", payments=_payments(user, [a.get("payment_id")]),
                 request={"total_bags": a.get("total_baggages"), "nonfree_bags": a.get("nonfree_baggages")})
    elif tool == "update_reservation_passengers":
        s.update(action="change_passengers", request={"passengers": len(a.get("passengers", []))})
    return s


def decide(sit):
    p = subprocess.run([str(POLICY_BIN), "decide"], input=json.dumps(sit), capture_output=True, text=True, timeout=60)
    if p.returncode:
        raise RuntimeError(f"policy failed: {p.stderr[-500:]}")
    return json.loads(p.stdout)


def install():
    from tau2.environment.environment import Environment
    original = Environment.make_tool_call

    def guarded(self, tool_name, requestor="assistant", **kwargs):
        if requestor == "assistant" and tool_name in WRITES and self.get_domain_name() == "airline":
            db = self.tools.db.model_dump()
            sit = situation(db, tool_name, kwargs)
            if sit is not None:
                v = decide(sit)
                if os.environ.get("GUARD_LOG"):
                    with open(os.environ["GUARD_LOG"], "a") as fh:
                        fh.write(json.dumps({"t": time.time(), "tool": tool_name, "args": kwargs,
                                             "situation": sit, "verdict": v}, default=str) + "\n")
                if not v["allow"]:
                    lines = "\n".join(v["refusals"])
                    raise ValueError("The airline policy does not allow this action, so it was not carried out.\n"
                                     f"{lines}\nWhy:\n" + "\n".join(v["why"]))
        return original(self, tool_name, requestor=requestor, **kwargs)

    Environment.make_tool_call = guarded


def verdict_text(tool, v):
    if v["allow"]:
        head = f"ALLOWED: the policy rules permit this {tool} call."
    else:
        head = f"NOT ALLOWED: the policy rules refuse this {tool} call."
    lines = [head] + [f"- {r}" for r in v["refusals"]] + [f"- {n}" for n in v["notes"]]
    if v["why"]:
        lines += ["Why:"] + v["why"]
    lines.append("This checks the written rules only; you still confirm details with the user before any change.")
    return "\n".join(lines)


def install_check_tool():
    """Give the agent a read-only `check_policy` tool that asks the same rules
    about a write it is considering. Nothing is enforced."""
    import tau2.domains.airline.environment as airline_env
    from tau2.environment.toolkit import ToolType, is_tool

    base = airline_env.AirlineTools

    class CheckedAirlineTools(base):
        @is_tool(ToolType.READ)
        def check_policy(self, action: str, arguments: dict) -> str:
            """Check a write you are considering against the airline policy rules, before you refuse a request or carry it out. Nothing is changed.

            Args:
                action: The write tool you would call, such as 'cancel_reservation',
                    'update_reservation_flights', 'update_reservation_baggages',
                    'update_reservation_passengers', 'book_reservation' or 'send_certificate'.
                arguments: The arguments you would pass to that tool.

            Returns:
                Whether the rules allow it, the rule behind each refusal, and what makes it allowed.
            """
            if action not in WRITES:
                raise ValueError(f"check_policy covers the write tools only: {sorted(WRITES)}")
            sit = situation(self.db.model_dump(), action, arguments or {})
            if sit is None:
                raise ValueError("The reservation or user in these arguments was not found.")
            v = decide(sit)
            if os.environ.get("GUARD_LOG"):
                with open(os.environ["GUARD_LOG"], "a") as fh:
                    fh.write(json.dumps({"t": time.time(), "tool": "check_policy", "action": action,
                                         "args": arguments, "verdict": v}, default=str) + "\n")
            return verdict_text(action, v)

    airline_env.AirlineTools = CheckedAirlineTools


if os.environ.get("TAU_GUARD") == "1":
    install()
if os.environ.get("TAU_CHECK") == "1":
    install_check_tool()
