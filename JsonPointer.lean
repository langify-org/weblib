import JsonPointer.Fragment
import JsonPointer.Grammar
import JsonText

/-!
# JSON Pointer (RFC 6901 §§3–7)

Start with `syntax_iff` for the grammar and `Selects` for evaluation.
A pointer here is a Unicode string after JSON string or URI decoding.
See `decodeFragment_iff` for §6 and `fragment_roundtrip` for the inverse.
-/
namespace JsonPointer
open JsonText

/-- Exactly one matching object member is required, even if two values
happen to be equal. A dash after an array has no target in this relation. -/
def Step (root : Value) (key : String) (child : Value) : Prop :=
  match root with
  | .obj fields =>
    (fields.filter (·.1 == Units.encode key)).map Prod.snd = [child]
  | .arr values => ArrayIndex key ∧ values[Number.decimal key.toList]? = some child
  | _ => False

/-- §4. Begin at the root, then traverse decoded tokens in order. -/
inductive Follows : Value → List String → Value → Prop where
  | root : Follows v [] v
  | next : Step v k w → Follows w ks u → Follows v (k :: ks) u

/-- §7. Failure means absence of a target. The surrounding application
chooses how to report an error. -/
def Selects (document : Value) (pointer : String) (target : Value) : Prop :=
  ∃ path, encode path = pointer ∧ Follows document path target

theorem Step.unique (a : Step v k x) (b : Step v k y) : x = y := by
  cases v with
  | obj => exact (List.cons.inj (a.symm.trans b)).1
  | arr => exact Option.some.inj (a.2.symm.trans b.2)
  | _ => contradiction

theorem Follows.unique (a : Follows v ks x) (b : Follows v ks y) : x = y := by
  induction a with
  | root => cases b; rfl
  | next p _ ih =>
    cases b with
    | next q rest =>
      obtain rfl := p.unique q
      exact ih rest

theorem Follows.append_iff :
    Follows v (ks ++ ls) u ↔ ∃ w, Follows v ks w ∧ Follows w ls u := by
  induction ks generalizing v with
  | nil =>
    constructor
    · exact fun h => ⟨_, .root, h⟩
    · rintro ⟨_, h, q⟩; cases h; exact q
  | cons k ks ih =>
    constructor
    · intro h
      cases h with
      | next p q =>
        obtain ⟨w, a, b⟩ := ih.mp q
        exact ⟨w, .next p a, b⟩
    · rintro ⟨_, h, q⟩
      cases h with
      | next p a => exact .next p (ih.mpr ⟨_, a, q⟩)

theorem Selects.syntax (h : Selects v s t) : Syntax s :=
  (syntax_iff s).mpr (let ⟨ks, eq, _⟩ := h; ⟨ks, eq⟩)

theorem Selects.unique (a : Selects v s x) (b : Selects v s y) : x = y := by
  obtain ⟨_, h, p⟩ := a
  obtain ⟨_, k, q⟩ := b
  obtain rfl := encode_injective (h.trans k.symm)
  exact p.unique q

theorem selects_encode_iff : Selects v (encode ks) x ↔ Follows v ks x := by
  constructor
  · rintro ⟨_, eq, h⟩
    exact encode_injective eq ▸ h
  · exact fun h => ⟨_, rfl, h⟩

/-- Concatenating well-formed pointers composes their selection relations. -/
theorem selects_append_iff (hs : Syntax s) (ht : Syntax t) :
    Selects v (s ++ t) u ↔ ∃ w, Selects v s w ∧ Selects w t u := by
  obtain ⟨p, rfl⟩ := (syntax_iff _).mp hs
  obtain ⟨q, rfl⟩ := (syntax_iff _).mp ht
  simp only [← encode_append, selects_encode_iff, Follows.append_iff]

end JsonPointer
