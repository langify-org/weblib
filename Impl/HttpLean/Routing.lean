import Http.Routing
import HttpLean.Connection
import HttpLean.Method

/-! RFC 9110 §§7, 7.3, 7.6–7.7. Select a route, then test dispatch
and any proposed transformation separately. -/
namespace Http.Routing

def Client.route (c : Client) (target : Uri.Components) : Option Route :=
  if c.cache target then some .cache
  else match c.proxy target with
    | some u => some (.proxy u)
    | none => target.scheme.map Route.handler

theorem Client.route_iff : Client.route c t = some r ↔ Client.Routes c t r := by
  unfold route
  cases r <;> cases k : c.cache t <;> cases h : c.proxy t <;>
    simp [Routes, k, h, Option.map_eq_some_iff]

def dispatch (expected actual requested carried : Uri.Components) (established : Bool) :=
  established && expected == actual && requested == carried

theorem dispatch_iff : dispatch e a r c h ↔ Dispatch e a r c h := by
  simp [dispatch, Dispatch, and_assoc]
  grind

def originDispatch (p : Peer) (a : Address) (carried : Uri.Components) :=
  carried == a.components && (origin a).any p.authority

theorem originDispatch_iff : originDispatch p a c ↔ OriginDispatch p a c := by
  simp [originDispatch, OriginDispatch, ← origin_iff, ← Peer.authority_iff, Option.any]
  cases origin a <;> simp

def returnPath (inbound : List Nat) := inbound.reverse

theorem returnPath_iff : returnPath xs = ys ↔ ReturnPath xs ys := eq_comm

def loopSafe (own : List Origin) (next : Origin) (guarded : Bool) :=
  !own.contains next || guarded

theorem loopSafe_iff : loopSafe own n g ↔ LoopSafe own n g := by
  simp [loopSafe, LoopSafe]
  grind

def handleLocal (own : List Origin) (next : Origin) (direct : Bool) :=
  direct || !own.contains next

theorem handleLocal_iff : handleLocal own n d ↔ HandleLocal own n d := by
  simp [handleLocal, HandleLocal]
  grind

def extensions (permitted recognized forwarded : Bool) := !permitted || recognized || forwarded

theorem extensions_iff : extensions p k f ↔ Extensions p k f := by
  simp [extensions, Extensions]
  grind

def buffer (chunks : List Octets) := [chunks.flatten]

theorem buffer_iff : buffer chunks = out ↔ Buffering chunks out := eq_comm

def hostChange (fullyQualified : Bool) (domain before after : String) :=
  before == after || (!fullyQualified && after == before ++ "." ++ domain)

theorem hostChange_iff : hostChange f d a b ↔ HostChange f d a b := by
  simp [hostChange, HostChange, eq_comm (a := b) (b := a)]

def pathChange (before after : Uri.Components) (required : Option (String × Option String)) :=
  (after.path,after.query) == required.getD (before.path,before.query)

theorem pathChange_iff : pathChange a b r ↔ PathChange a b r := by
  rcases r with _ | ⟨p,q⟩ <;> simp [pathChange, PathChange]

def contentChange (noTransform : Bool) (before after : Option Octets) :=
  !noTransform || after == before

theorem contentChange_iff : contentChange n a b ↔ ContentChange n a b := by
  cases n <;> simp [contentChange, ContentChange]

def transformationStatus (changed : Bool) (before after : Nat) :=
  after == before || (changed && before == 200 && after == 203)

theorem transformationStatus_iff :
    transformationStatus c a b ↔ TransformationStatus c a b := by
  simp [transformationStatus, TransformationStatus, and_assoc]

def headerAdvice (sensitive definition privacy security : Bool) (before after : List String) :=
  !sensitive || before == after || definition || privacy || security

theorem headerAdvice_iff : headerAdvice p d x y a b ↔ HeaderAdvice p d x y a b := by
  simp [headerAdvice, HeaderAdvice]
  grind

end Http.Routing
