"""An OpenAI-compatible chat endpoint that answers through headless Claude Code.

  python bridge.py --port 8765 --model claude-sonnet-5-5 [--effort high]

tau-bench (and anything else built on LiteLLM) can then use the model
`openai/bridge` with `api_base=http://127.0.0.1:8765/v1`. Each request
becomes one `claude -p` call with no tools: the conversation is rendered as
text, the request's tool definitions are described in the system prompt, and
the reply comes back as structured JSON (text and/or tool calls), which is
turned into an OpenAI chat completion. This runs on a Claude plan; no API key
is involved.

Usage and cost from Claude Code's result are reported in `usage` and in
headers, and every call is appended to calls.jsonl next to this file (or
$BRIDGE_LOG).
"""
import argparse, json, os, subprocess, threading, time, uuid
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

REPLY_SCHEMA = {
    "type": "object",
    "properties": {
        "content": {"type": "string", "description": "Text for the other party; empty when only calling tools."},
        "tool_calls": {"type": "array", "items": {
            "type": "object",
            "properties": {"name": {"type": "string"}, "arguments": {"type": "object"}},
            "required": ["name", "arguments"]}},
    },
    "required": ["content", "tool_calls"],
}

PROTOCOL = """

# How to reply

You are one participant in the conversation below. Reply with the next
message only, as JSON: `content` is the text you say (empty if you only call
tools), and `tool_calls` lists the tools you call now with their arguments
(empty if none). Tool results will be shown to you in the next request. Never
invent tool results.
"""

LOCK = threading.Lock()


def render(messages):
    out = []
    for m in messages:
        role = m.get("role")
        if role == "system":
            continue
        content = m.get("content")
        if isinstance(content, list):
            content = "\n".join(p.get("text", "") for p in content if isinstance(p, dict))
        if role == "tool":
            out.append(f"[tool result for {m.get('tool_call_id', '?')}]\n{content}")
        elif role == "assistant":
            calls = m.get("tool_calls") or []
            text = f"[you]\n{content or ''}".rstrip()
            for c in calls:
                f = c.get("function", {})
                text += f"\n[you called {f.get('name')} id={c.get('id')}] {f.get('arguments')}"
            out.append(text)
        else:
            out.append(f"[{role}]\n{content}")
    return "\n\n".join(out)


def system_prompt(messages, tools):
    sys_parts = []
    for m in messages:
        if m.get("role") == "system":
            c = m.get("content")
            sys_parts.append(c if isinstance(c, str) else json.dumps(c))
    s = "\n\n".join(sys_parts)
    if tools:
        s += "\n\n# Tools you can call\n\n" + "\n".join(
            json.dumps({"name": t["function"]["name"], "description": t["function"].get("description", ""),
                        "parameters": t["function"].get("parameters", {})}) for t in tools)
    return s + PROTOCOL


class Handler(BaseHTTPRequestHandler):
    def log_message(self, *a):
        pass

    def do_POST(self):
        n = int(self.headers.get("Content-Length", 0))
        req = json.loads(self.rfile.read(n) or b"{}")
        msgs, tools = req.get("messages", []), req.get("tools") or []
        cmd = ["claude", "-p", render(msgs) + "\n\nYour reply:", "--model", ARGS.model, "--effort", ARGS.effort,
               "--tools", "", "--system-prompt", system_prompt(msgs, tools), "--no-session-persistence",
               "--strict-mcp-config", "--mcp-config", '{"mcpServers":{}}', "--output-format", "json",
               "--json-schema", json.dumps(REPLY_SCHEMA)]
        t0 = time.time()
        res, err = None, None
        for attempt in range(3):
            p = subprocess.run(cmd, capture_output=True, text=True, cwd="/tmp")
            try:
                res = json.loads(p.stdout)
                if res.get("structured_output") is not None:
                    break
                err = res.get("result")
            except json.JSONDecodeError:
                err = (p.stderr or p.stdout)[-500:]
            time.sleep(2 * (attempt + 1))
        out = (res or {}).get("structured_output") or {"content": str(err or ""), "tool_calls": []}
        valid = {t["function"]["name"] for t in tools}
        calls = [{"id": "call_" + uuid.uuid4().hex[:16], "type": "function",
                  "function": {"name": c["name"], "arguments": json.dumps(c.get("arguments", {}))}}
                 for c in out.get("tool_calls") or [] if c.get("name") in valid]
        u = (res or {}).get("usage", {})
        prompt_tokens = u.get("input_tokens", 0) + u.get("cache_read_input_tokens", 0) + u.get("cache_creation_input_tokens", 0)
        body = {"id": "chatcmpl-" + uuid.uuid4().hex, "object": "chat.completion", "created": int(time.time()),
                "model": req.get("model", "bridge"),
                "choices": [{"index": 0, "finish_reason": "tool_calls" if calls else "stop",
                             "message": {"role": "assistant", "content": out.get("content") or None,
                                         **({"tool_calls": calls} if calls else {})}}],
                "usage": {"prompt_tokens": prompt_tokens, "completion_tokens": u.get("output_tokens", 0),
                          "total_tokens": prompt_tokens + u.get("output_tokens", 0)}}
        with LOCK, open(os.environ.get("BRIDGE_LOG", os.path.join(os.path.dirname(os.path.abspath(__file__)), "calls.jsonl")), "a") as fh:
            fh.write(json.dumps({"t": round(time.time() - t0, 2), "tag": self.headers.get("X-Bridge-Tag", ""),
                                 "n_msgs": len(msgs), "tools": len(tools), "calls": len(calls),
                                 "dropped": [c.get("name") for c in out.get("tool_calls") or [] if c.get("name") not in valid],
                                 "usage": u, "cost_usd_list": (res or {}).get("total_cost_usd"),
                                 "error": None if (res or {}).get("structured_output") is not None else str(err)[:300]}) + "\n")
        data = json.dumps(body).encode()
        self.send_response(200)
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(data)))
        self.end_headers()
        self.wfile.write(data)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--port", type=int, default=8765)
    ap.add_argument("--model", default="claude-sonnet-5-5")
    ap.add_argument("--effort", default="high")
    ARGS = ap.parse_args()
    ThreadingHTTPServer(("127.0.0.1", ARGS.port), Handler).serve_forever()
