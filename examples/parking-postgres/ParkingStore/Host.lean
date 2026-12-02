import ParkingStore.Model
import ParkingStore.Tables
import Tribrach.Export

/-!
# Host code: a manifest and replay vectors for `persist`

The tables (`ParkingStore.Export`) say what a database must hold after each
request. These files say what the application's store layer must answer and
keep, from the same requests, for the language instruments:

* `exported/parking.manifest.json` links `Parking.Store.persist` to the Go
  function that implements it, with its stamp, so `go vet` with tribrach-go
  flags host code whose model changed since it was checked;
* `exported/parking.vectors.json` (`parking.store.v1`) replays the requests:
  after each one, the reply and every stored session and authorization.

Both come from the same scenarios as the model's table cases (`scenarios`
below), so the SQL replay and the code replay can't disagree about what
correct means. `#tribrach_export` writes the files whenever this module is
compiled.
-/

open Lean Tribrach Tribrach.Export Parking Payments Meters Store

namespace Parking.Host

/-- One request as data: what the server knows (the time, the session id it
would give, the token on file, and how payments answers), the request, and
the wire decoder's check that the minutes are valid. -/
structure Request where
  now : Int
  sessionId : String
  token : String := "tok-test-visa"
  approve : Bool := true
  authId : String
  request : StartRequest
  valid : validMinutes request.minutes

def Request.env (q : Request) : Env := ⟨q.now, q.sessionId, q.token, authorize q.approve q.authId⟩

/-- What the store layer holds after a request: the stored state, and its
answer to the last request. -/
structure Host where
  store : State := {}
  reply : Option StartResponse := none

def model : Model where
  State := Host
  Inv h := Inv h.store
  Op := Request
  step q h := let (resp, st) := persist q.env q.request h.store; { store := st, reply := some resp }

/-- Every request keeps the store's invariants (`persist_preserves`), so
every state in the vectors is one a correct store may hold. -/
theorem model_preserves : model.Preserves := fun q h hinv =>
  persist_preserves q.env q.request h.store hinv q.valid

theorem vectors_keep_invariants (ops : List model.Op) (h : model.State) (hinv : model.Inv h) :
    ∀ x ∈ model.trace ops h, model.Inv x :=
  model.trace_preserves model_preserves ops h hinv

def now : Int := 1795721400

/-- A request with the defaults the cases use. -/
def req (sid aid zone plate : String) (minutes : Nat) (approve := true) (at_ : Int := now)
    (h : validMinutes minutes := by unfold validMinutes; decide) : Request :=
  { now := at_, sessionId := sid, approve, authId := aid, request := ⟨zone, plate, minutes⟩, valid := h }

/-- The scenarios behind both the model's table cases and these vectors. -/
def scenarios : List (String × String × List Request) := [
  ("model.three-zones", "a session in each zone, each with its own authorization",
    [req "s-1001" "auth-1" "A1" "AB12CD" 60, req "s-1002" "auth-2" "B2" "EV42XYZ9" 240,
     req "s-1003" "auth-3" "C3" "ZZ" 15]),
  ("model.declined", "a declined card stores nothing",
    [req "s-1001" "auth-1" "A1" "AB12CD" 60 (approve := false)]),
  ("model.unknown-zone", "a zone with no rate stores nothing",
    [req "s-1001" "auth-1" "Z9" "AB12CD" 60]),
  ("model.same-session-id", "a second request given an id already stored is rejected and stores nothing",
    [req "s-1001" "auth-1" "A1" "AB12CD" 60, req "s-1001" "auth-2" "B2" "CD34EF" 30]),
  ("model.same-authorization", "an authorization id already stored is rejected and stores nothing",
    [req "s-1001" "auth-1" "A1" "AB12CD" 60, req "s-1002" "auth-1" "A1" "AB12CD" 60]),
  ("model.longest-at-the-last-instant", "the longest session ending at the last second a column holds",
    [req "s-1001" "auth-1" "A1" "AB12CD" 240 (at_ := Table.instantMax - 60 * 240)])]

/-! ## Encoding -/

def sessionJson (s : Session) : Json :=
  Json.mkObj [("id", Json.str s.id), ("zone", Json.str s.zone), ("plate", Json.str s.plate),
    ("startsAt", toJson s.startsAt), ("expiresAt", toJson s.expiresAt), ("charged", toJson s.charged),
    ("currency", Json.str s.currency), ("auth", Json.str s.auth)]

def authJson (a : Auth) : Json :=
  Json.mkObj [("id", Json.str a.id), ("amount", toJson a.amount), ("currency", Json.str a.currency)]

def replyJson : StartResponse → Json
  | .started sid a b c => Json.mkObj [("started", Json.mkObj [("sessionId", Json.str sid),
      ("startsAt", toJson a), ("expiresAt", toJson b), ("charged", toJson c)])]
  | .rejected why => Json.mkObj [("rejected", Json.str why)]

/-- States are `{"sessions": […], "authorizations": […], "reply": …}`, with
instants as Unix seconds and amounts in cents; operations are `{"op":
"start", …}` with the request and what payments answers. -/
def codec : Codec model where
  model := "parking.store.v1"
  encodeState := fun (h : Host) => Json.mkObj [("sessions", Json.arr (h.store.sessions.map sessionJson).toArray),
    ("authorizations", Json.arr (h.store.auths.map authJson).toArray),
    ("reply", (h.reply.map replyJson).getD Json.null)]
  encodeOp := fun (q : Request) => Json.mkObj [("op", Json.str "start"), ("zone", Json.str q.request.zone),
    ("plate", Json.str q.request.plate), ("minutes", toJson q.request.minutes), ("now", toJson q.now),
    ("sessionId", Json.str q.sessionId), ("token", Json.str q.token),
    ("payment", Json.mkObj [("approve", Json.bool q.approve), ("authId", Json.str q.authId)])]

def cases : List (Case model) := scenarios.map fun (id, _, ops) => { id, start := ({} : Host), ops }

def manifest : Manifest :=
  { package := "parking-postgres",
    links := [link (lean% Parking.Store.persist) InstrumentId.go
      "github.com/tribrach-dev/tribrach-data/examples/parking-postgres.Persist"] }

def bundle : Bundle :=
  { manifest, manifestPath := "../exported/parking.manifest.json",
    files := [(vectors codec cases).file "../exported/parking.vectors.json"] }

end Parking.Host

#tribrach_export Parking.Host.bundle
