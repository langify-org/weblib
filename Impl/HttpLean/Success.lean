import Http.Success
import HttpLean.Status
import HttpLean.Actions
import HttpLean.Length

/-! RFC 9110 §§15.3–15.3.7, 15.4.5. Interpret successful operations
and validate header projections, links, document views and part lists. -/
namespace Http.Status

def requires (rep : String → Bool) (code : Nat) (ifRange : Bool) (full sent : Fields) :=
  full.all fun f =>
    let need := ((code == 206 || code == 304) && names f.name common) ||
      (code == 206 && !ifRange && rep f.name.toLower)
    !need || sent.any (fun g => sameName f.name g.name)

theorem requires_iff : requires r n i full sent ↔ Requires r n i full sent := by
  simp [requires, Requires, ← names_iff, sameName_iff]
  grind

def minimal (rep required guides : String → Bool) (n : Nat) (ifRange : Bool) (sent : Fields) :=
  sent.all fun f =>
    let key := f.name.toLower
    !rep key || names f.name common ||
      ((n != 206 || !ifRange || required key) && (n != 304 || guides key))

theorem minimal_iff : minimal r req g n i sent ↔ Minimal r req g n i sent := by
  simp [minimal, Minimal, names_iff]
  grind

namespace Success

def ok : Method.Purpose → Meaning
  | .retrieve => .target
  | .metadata => .metadata
  | .process => .result
  | .replace | .remove => .action
  | .options => .options
  | .reflect => .echo
  | .tunnel => .tunnel

theorem ok_iff : ok p = m ↔ Ok p m := by cases p <;> simp [ok, Ok, eq_comm]

def expectedContent (method : String) (zero : Bool) (content : Option Octets) :=
  if ["CONNECT","HEAD"].contains method then content.isNone
  else content.any fun bytes => bytes.isEmpty == zero

theorem expectedContent_iff : expectedContent m z c ↔ ExpectedContent m z c := by
  cases c <;> cases z <;> simp [expectedContent, ExpectedContent] <;> grind

def noContentAdvice (prefer : Bool) (code : Nat) := !prefer || code == 204

theorem noContentAdvice_iff : noContentAdvice p n ↔ NoContentAdvice p n := by
  cases p <;> simp [noContentAdvice, NoContentAdvice]

def validators (method : String) (available sent : Fields) :=
  !["GET","HEAD"].contains method || available.all fun v =>
    sent.any (fun f => sameName f.name v.name && f.value == v.value)

theorem validators_iff : validators m a s ↔ Validators m a s := by
  simp [validators, Validators, sameName_iff]
  grind

def preferredPair (strong : Field → Bool) (sent : Fields) :=
  sent.any (fun f => sameName f.name "etag" && strong f) &&
    sent.any (fun f => sameName f.name "last-modified")

theorem preferredPair_iff : preferredPair f s ↔ PreferredPair f s := by
  simp [preferredPair, PreferredPair, sameName_iff]

def current (after : Representation) (reflects : Representation → Field → Bool) (vs : Fields) :=
  vs.all (reflects after)

theorem current_iff : current a r vs ↔ Current a r vs := by simp [current, Current]

def created (target : Uri.Components) (location : Option Uri.Components)
    (new : List Uri.Components) :=
  let primary := location.getD target
  checked (new.contains primary) primary

theorem created_iff : created t l ns = some p ↔ Created t l ns p := by
  cases l <;> simp [created, Created, checked_iff] <;> grind

def accepted (a c : Bool) (later : Option Nat) := a && !c && later.isNone

theorem accepted_iff : accepted a c s ↔ Accepted a c s := by
  simp [accepted, Accepted, and_assoc]

def monitor (describes points embeds estimate : Bool) :=
  describes && (points || embeds) && estimate

theorem monitor_iff : monitor d p e t ↔ Monitor d p e t := by
  simp [monitor, Monitor, and_assoc]

def nonAuthoritative (proxy : Bool) (n : Nat) (before after : Octets) :=
  proxy && n == 200 && before != after

theorem nonAuthoritative_iff : nonAuthoritative p n a b ↔ NonAuthoritative p n a b := by
  simp [nonAuthoritative, NonAuthoritative, and_assoc]

def view [DecidableEq α] (n : Nat) (initial active : α) (updates applied : Fields) (out : α) :=
  (n == 204 && out == active && applied == updates) || (n == 205 && out == initial)

theorem view_iff [DecidableEq α] (i a x : α) :
    view n i a u p x ↔ View n i a u p x := by
  simp [view, View, and_assoc]

def partialResponse (requested : Bool) (selected : Representation)
    (partOf : Representation → Part → Bool) (parts : List Part)
    (content : Octets) (length : Option String) :=
  requested && !parts.isEmpty && parts.all (partOf selected) &&
    ContentLength.Context.response ⟨"GET",206,some selected.data.length,content.length⟩ length

theorem partialResponse_iff : partialResponse r s check ps c l ↔ Partial r s check ps c l := by
  simp [partialResponse, Partial, ContentLength.Context.response_iff, and_assoc]

def inspected (readType : Bool) (parts : List Part) (observed : List String) :=
  readType && observed == parts.map Part.descriptor

theorem inspected_iff : inspected t ps obs ↔ Inspected t ps obs := by
  simp [inspected, Inspected]

end Success
end Http.Status
