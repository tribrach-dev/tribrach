import ParkingStore.Model
import Tribrach.Table

/-!
# The tables, and the mapping from the model to rows

Two tables come from wire types with `Table.ofTy`: `authorizations` and
`sessions`. A session points at its authorization (a foreign key that
refuses to delete an authorization still in use) and no authorization
backs two sessions (a unique key). `State.toDb` writes the model's state as
rows.

What the tables enforce and what they can't:

| Invariant | Enforced by |
| --- | --- |
| session ids unique | primary key `sessions.id` |
| authorization ids unique | primary key `authorizations.id` |
| no authorization backs two sessions | unique key `sessions.auth` |
| a session's authorization exists | foreign key `sessions.auth` |
| amounts within payments' limit, CAD only, instants in range | column checks |
| the authorization's amount and currency match the session's | nothing in the tables: it spans two rows |
| expiry is start plus a valid length, charge is the zone's rate for it | nothing in the tables: it spans columns |

The last two are proved of the model (`persist_preserves`). In a real
database they need a query over the stored rows, not a constraint; core
holds no database code, so the store adapter's example runs that query.
-/

namespace Parking.Store

open Lean Tribrach Schema Table Meters Payments

def authTy : Ty := .obj [
  req "id" (.str (some 1) (some 40) (some .slug)),
  req "amount" (.decimal (some 1) (some maxAmount)),
  req "currency" (.constStr "CAD")]

def sessionTy : Ty := .obj [
  req "id" (.str (some 1) (some 40) (some .slug)),
  req "zone" (.enum (zones.map (·.1))),
  req "plate" (.str (some 2) (some 8) (some .upperAlnum)),
  req "starts_at" (.str (pat := some .instant)),
  req "expires_at" (.str (pat := some .instant)),
  req "charged" (.decimal (some 1) (some maxAmount)),
  req "currency" (.constStr "CAD"),
  req "auth" (.str (some 1) (some 40) (some .slug))]

def build : Except String (List Table) := do
  return [
    ← Table.ofTy "authorizations" authTy ["id"],
    ← Table.ofTy "sessions" sessionTy ["id"] (unique := [["auth"]])
      (foreignKeys := [{ cols := ["auth"], table := "authorizations", refCols := ["id"], onDelete := .restrict }])]

def tables : List Table := match build with
  | .ok ts => ts
  | .error _ => []

def Auth.row (a : Auth) : Row :=
  [("id", .text a.id), ("amount", .int a.amount), ("currency", .text a.currency)]

def Session.row (s : Session) : Row :=
  [("id", .text s.id), ("zone", .text s.zone), ("plate", .text s.plate), ("starts_at", .int s.startsAt),
   ("expires_at", .int s.expiresAt), ("charged", .int s.charged), ("currency", .text s.currency),
   ("auth", .text s.auth)]

/-- The model's state as rows, in insertion order. -/
def State.toDb (st : State) : Db :=
  [("authorizations", st.auths.map Auth.row), ("sessions", st.sessions.map Session.row)]

/-- What a store must write for one request: nothing, or the authorization
then the session. -/
def stepsFor (before after : State) : List Step :=
  ((after.auths.drop before.auths.length).map (.insert "authorizations" ·.row)) ++
  ((after.sessions.drop before.sessions.length).map (.insert "sessions" ·.row))

/-- The steps a run of requests writes, request by request. -/
def stepsOf (reqs : List (Env × StartRequest)) : List Step :=
  (reqs.foldl (fun (steps, st) (e, r) =>
    let st' := (persist e r st).2
    (steps ++ stepsFor st st', st')) (([] : List Step), ({} : State))).1

end Parking.Store
