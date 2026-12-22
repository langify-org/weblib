import Http.Combination
import Http.Print

/-!
# Why the qualifications in §§5.2–5.6 matter
RFC 9110 (June 2022). These are counterexamples about the operations
themselves, independent of any particular implementation.
-/

namespace Http

theorem ascii_token : AsciiField Token := by
  have ascii : ∀ b, tchar b → b < 128 := by decide +kernel
  exact fun _ token => ⟨token.fieldValue, fun _ m => ascii _ (token.2 _ m)⟩

namespace Witness

/-- Reversing identical-name lines need not preserve their value. -/
theorem order_matters :
    ¬ SameFields [⟨[65], [49]⟩, ⟨[97], [50]⟩] [⟨[97], [50]⟩, ⟨[65], [49]⟩] := by
  intro same
  have e : [[49], [50]] = ([[50], [49]] : List Octets) := same [97]
  contradiction

/-- The comma and the space in the second path are permitted by the
path-value alphabet (RFC 6265 §4.1.1, verified erratum 3444).
See also the recommendation in §3, verified erratum 6093.
One response cookie and two response cookies can therefore give
exactly the same comma-SP string. This uses just the path alphabet,
without claiming a general Set-Cookie parser. -/
theorem cookie_collision :
    let lines := [bytes "a=; Path=/", bytes "b="]
    let one := bytes "a=; Path=/, b="
    (∀ b ∈ bytes "/, b=", 32 ≤ b ∧ b ≤ 126 ∧ b ≠ 59) ∧
    lines ≠ [one] ∧ CommaSP lines one ∧ CommaSP [one] one := by
  refine ⟨?_, by simp, ⟨by simp, rfl⟩, ⟨by simp, rfl⟩⟩
  change ∀ b ∈ ([47,44,32,98,61] : Octets), _
  simp

theorem no_cookie_inverse :
    ¬ ∃ split : Octets → List Octets, ∀ vs s, CommaSP vs s → split s = vs := by
  rintro ⟨split, recover⟩
  obtain ⟨_, diff, two, one⟩ := cookie_collision
  exact diff ((recover _ _ two).symm.trans (recover _ _ one))

/-- A deliberately unconstrained member grammar, for comparison with
a token or quoted string. -/
def Bare (s x : Octets) : Prop := FieldValue s ∧ s = x

theorem comma_ambiguous :
    ListRule.Sends Bare {} (bytes "a,b") [bytes "a,b"] ∧
    ListRule.Sends Bare {} (bytes "a,b") [bytes "a", bytes "b"] := by
  have a : ListRule.Member Bare [97] [97] :=
    ⟨by simp, by simp [FieldValue]; decide, rfl⟩
  have b : ListRule.Member Bare [98] [98] :=
    ⟨by simp, by simp [FieldValue]; decide, rfl⟩
  have both : ListRule.Member Bare [97,44,98] [97,44,98] :=
    ⟨by simp, by simp [FieldValue]; decide, rfl⟩
  exact ⟨⟨by simp [Bounds.Allows], .inr (.last both)⟩,
    ⟨by simp [Bounds.Allows], .inr (.more (l := []) (r := []) a
      (by simp [OWS]) (by simp [OWS]) (.last b))⟩⟩

theorem bare_not_delimited : ¬ ListRule.Delimited Bare := by
  intro d
  have eq := d.unique (comma_ambiguous.1.receive 0) (comma_ambiguous.2.receive 0)
  contradiction

/-- The first two slots and the last slot are vacant. Quoting the comma
still gives exactly one nonempty member even though it is a comma. -/
theorem quoted_comma :
    ListRule.Receives Quoted.Reads {minimum := 1} budget (bytes ",,\",\",") qs ↔
    3 ≤ budget ∧ qs = [[.plain 44]] := by
  have q : ListRule.Member Quoted.Reads [34,44,34] [.plain 44] :=
    ⟨by simp, by simp [Quoted.Valid, Fragment.Valid]; decide, rfl⟩
  have step {s xs} (h : ListRule.Separated (ListRule.Optional Quoted.Reads) s xs) :
      ListRule.Separated (ListRule.Optional Quoted.Reads) (44 :: s) (none :: xs) :=
    .more (x := []) (l := []) (r := []) rfl (by simp [OWS]) (by simp [OWS]) h
  have read : ListRule.Separated (ListRule.Optional Quoted.Reads) (bytes ",,\",\",")
      [none, none, some [.plain 44], none] :=
    step (step (.more (l := []) (r := []) (x := [34,44,34]) (y := [])
      q (by simp [OWS]) (by simp [OWS]) (.last rfl)))
  rw [ListRule.quoted_delimited.accepts_iff read]
  change _ ∧ 3 ≤ budget ∧ [[Fragment.plain 44]] = qs ↔ _
  constructor
  · exact fun ⟨_, ok, eq⟩ => ⟨ok, eq.symm⟩
  · rintro ⟨ok, rfl⟩
    exact ⟨by simp [Bounds.Allows], ok, rfl⟩

end Witness
end Http
