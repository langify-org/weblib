import Http.ContentLocation
import HttpLean.Representation

/-! RFC 9110 §8.7. Resolve a claim and interpret implications of
a successful response, without changing a request's target. -/
namespace Http.ContentLocation

def valid (s : String) := Uri.isAbsolute s || (partialUri s).isSome

theorem valid_iff : valid s ↔ Syntax s := by
  simp [valid, Syntax, Uri.isAbsolute_iff, Option.isSome_iff_exists, partialUri_iff]

def resolve (target raw : String) :=
  if valid raw then Uri.resolve target raw else none

theorem resolve_iff : resolve t s = some u ↔ Resolves t s u := by
  simp [resolve, Resolves, valid_iff, Uri.resolve_iff]

def corresponds (t : Timestamp) (uri : Uri.Components) (r : Representation)
    (get : Timestamp → Uri.Components → Option (Nat × Representation)) :=
  get t uri == some (200,r)

theorem corresponds_iff : corresponds t u r f ↔ Corresponds t u r f := beq_iff_eq

def Context.interpret (c : Context) (uri : Uri.Components) : Option Meaning :=
  checked (successful c.status) <|
    if uri == c.target then .current
    else if ["GET","HEAD"].contains c.method then .negotiated
    else if c.status == 201 && c.stateChanging && c.location == some uri then .created
    else .report

theorem Context.interpret_iff : Context.interpret c u = some m ↔ Context.Interprets c u m := by
  simp [interpret, Interprets, checked_iff, successful_iff]
  grind

def Context.trust (c : Context) (uri : Uri.Components) (sameOwner : Bool) :=
  successful c.status && (uri == c.target || sameOwner)

theorem Context.trust_iff : Context.trust c u same ↔ Context.Trust c u same := by
  simp [trust, Trust, successful_iff]
  grind

def update (before : α) (metadata : Fields) (source : Uri.Components) (keep : Bool) : Update α :=
  ⟨before, metadata.filter (fun f => !sameName f.name "content-location"),
    if keep then some source else none⟩

theorem update_iff : update before fs u keep = out ↔ Transient before fs u keep out := by
  cases out; cases keep <;> simp [update, Transient, sameName, bne, eq_comm]

end Http.ContentLocation
