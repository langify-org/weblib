import Http.Fields
import Http.ListInterpretation

/-!
# Combined field values
RFC 9110 §§5.2–5.3, 5.5–5.6.1 and 8.3. Joining is a spelling relation.
Permission to replace the original occurrences requires information
about the field definition and the particular values.
-/

namespace Http

/-- Joining is local to one section. Each comma can have its own OWS.
Absence has no combined value, even though a present empty line has one. -/
inductive Joined : List Octets → Octets → Prop where
  | one : Joined [x] x
  | more : OWS pad → Joined (y :: ys) rest →
      Joined (x :: y :: ys) (x ++ 44 :: (pad ++ rest))

def Combined (name : Octets) (s : Section) (out : Octets) : Prop :=
  ∃ vs, Selects name s vs ∧ Joined vs out

theorem Joined.nonempty (h : Joined vs s) : vs ≠ [] := by cases h <;> simp

theorem Combined.single (h : Selects name fs [x]) : Combined name fs y ↔ x = y := by
  constructor
  · rintro ⟨vs, k, join⟩
    cases h.unique k
    cases join
    rfl
  · rintro rfl
    exact ⟨_, h, .one⟩

theorem Combined.absent (h : Selects name fs []) : ¬ Combined name fs y := by
  rintro ⟨_, sel, joined⟩
  exact joined.nonempty (sel.unique h)

/-- Preferred spelling for a nonempty sequence. This is an abstract
combined value. In particular if the final line is empty the final SP
must still be excluded when extracting a field value. -/
def CommaSP (vs : List Octets) (out : Octets) : Prop :=
  vs ≠ [] ∧ out = List.intercalate [44, 32] vs

theorem CommaSP.joined (h : CommaSP vs out) : Joined vs out := by
  obtain ⟨ne, rfl⟩ := h
  induction vs with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => rw [List.intercalate_singleton]; exact .one
    | cons y ys =>
      rw [List.intercalate_cons_cons, List.append_assoc]
      exact .more (pad := [32]) (by simp [OWS]; decide) (ih (by simp))

/-- A declared comma-list alternative. The definition supplies bounds
and a relation to ordered member data. It may also have nonlist
alternatives, which do not by themselves justify joining those data. -/
structure ListAlternative where
  Value : Type
  member : Octets → Value → Prop
  bounds : Bounds := {}

/-- Two useful building blocks. A registry can expose several alternatives
and heterogeneous results without erasing the member readings. -/
def ListAlternative.tokens (bounds : Bounds := {}) : ListAlternative :=
  ⟨Octets, ListRule.TokenMember, bounds⟩

def ListAlternative.quoted (bounds : Bounds := {}) : ListAlternative :=
  ⟨Quoted, Quoted.Reads, bounds⟩

/-- External field definitions indexed by lowercase names. Absence of
a list declaration gives no authority to generate repeated lines. -/
abbrev ListRegistry := Octets → List ListAlternative

def ListRegistry.lookup (r : ListRegistry) (n : Octets) : List ListAlternative :=
  let k := foldCase n
  if k = bytes "set-cookie" ∨ k = bytes "content-type" then []
  else if k = bytes "connection" then [.tokens {}] else r k

/-- The note in §5.3 expressly describes a violation of the general
sender rule. Keep that rule available even for responses. Use the
second profile for response cookies as deployed (RFC 6265 §3). -/
inductive Multiplicity where
  | standard
  | cookieResponse
  deriving DecidableEq, Repr

/-- §5.3. The widely deployed Set-Cookie exception concerns *response
header lines*. It is not permission to comma-join or to use trailers. -/
def Repeatable (r : ListRegistry) (profile : Multiplicity) (fs : Fields) (n : Octets) : Prop :=
  r.lookup n ≠ [] ∨
    (profile = .cookieResponse ∧ SameName n (bytes "set-cookie") ∧ Selects n fs.trailers [])

/-- A sender's cross-section multiplicity rule. Validity of the actual
values under the field-specific grammars is a separate condition. -/
def Fields.Repetition (r : ListRegistry) (profile : Multiplicity) (fs : Fields) : Prop :=
  ∀ n, (values n fs.headers ++ values n fs.trailers).length ≤ 1 ∨ Repeatable r profile fs n

theorem Fields.Repetition.cookieResponse (h : Repetition r .standard fs) :
    Repetition r .cookieResponse fs := by
  intro n
  rcases h n with one | ok | ⟨eq, _⟩
  · exact .inl one
  · exact .inr (.inl ok)
  · cases eq

theorem Fields.Repetition.contentType (h : Repetition r profile fs) :
    (values (bytes "content-type") fs.headers).length +
      (values (bytes "content-type") fs.trailers).length ≤ 1 := by
  have no : ¬ Repeatable r profile fs (bytes "content-type") := by
    have eq : foldCase (bytes "content-type") = bytes "content-type" := by decide +kernel
    have ne : ¬ SameName (bytes "content-type") (bytes "set-cookie") := by decide +kernel
    simp [Repeatable, ListRegistry.lookup, eq, ne]
  simpa using (h _).resolve_right no

namespace ListRule

/-- Each original line spells a nonempty sequence of members of the
same list alternative. The bounds belong to the combined value. -/
inductive Lines (p : Octets → α → Prop) : List Octets → List α → Prop where
  | nil : Lines p [] []
  | cons : Separated (Member p) x xs → Lines p vs ys → Lines p (x :: vs) (xs ++ ys)

/-- Combining these lines preserves the interpretation in encounter
order, for *any* permitted separator padding. -/
theorem Lines.join (h : Lines p vs xs) (j : Joined vs s) : Separated (Member p) s xs := by
  induction j generalizing xs with
  | one =>
    cases h with
    | cons hd tl => cases tl; simpa
  | more pad _ ih =>
    cases h with
    | cons hd tl => simpa using hd.join (ih tl) (l := []) (by simp [OWS]) pad

theorem Lines.received (h : Lines p vs xs) (j : Joined vs s)
    (bound : b.Allows xs.length) (budget : Nat) : Receives p b budget s xs :=
  Sends.receive ⟨bound, .inr (h.join j)⟩ budget

end ListRule

/-- A sufficient, grammar-based certificate for §5.3. Other field
definitions can have their own proofs that a merge preserves meaning. -/
def ListMerge (r : ListRegistry) (name : Octets) (d : ListAlternative) (fs : Section)
    (out : Octets) (members : List d.Value) : Prop :=
  d ∈ r.lookup name ∧ ∃ vs, Selects name fs vs ∧ Joined vs out ∧
    ListRule.Lines d.member vs members ∧ d.bounds.Allows members.length

private theorem after_comma (h : FieldValue x) (ne : x ≠ []) (pad : OWS ws) :
    FieldValue (44 :: (ws ++ x)) := by
  have comma : FieldValue [44] := by simp [FieldValue]; decide
  simpa using comma.between (by simp) pad h ne

/-- A nonempty member on the final line matters. With an empty final
line the preferred comma-SP spelling would end in whitespace. -/
theorem ListMerge.fieldValue (h : ListMerge r name d fs out members)
    (ok : ∀ v ∈ values name fs, FieldValue v) : FieldValue out := by
  obtain ⟨_, vs, sel, join, lines, count⟩ := h
  rw [values_iff.mpr sel] at ok
  clear sel count
  induction join generalizing members with
  | one => exact ok _ List.mem_cons_self
  | more pad _ ih =>
    obtain ⟨valid, next⟩ := List.forall_mem_cons.mp ok
    cases lines with
    | cons _ tail =>
      have ne : ∀ {x xs}, ListRule.Separated (ListRule.Member d.member) x xs → x ≠ [] := by
        intro x xs seq
        cases seq with
        | last m => exact m.1
        | more => simp
      exact valid.append (after_comma (ih next tail) (ne (tail.join (by assumption))) pad)

/-- A concrete sending profile for the choice of separator in a list
merge. It does not restrict the more general relation above. -/
def PreferredMerge (r : ListRegistry) (name : Octets) (d : ListAlternative) (fs : Section)
    (out : Octets) (members : List d.Value) : Prop :=
  Token name ∧ (∀ v ∈ values name fs, FieldValue v) ∧
    ListMerge r name d fs out members ∧ CommaSP (values name fs) out

theorem PreferredMerge.valid (h : PreferredMerge r name d fs out members) :
    Field.Valid ⟨name, out⟩ := ⟨h.1, h.2.2.1.fieldValue h.2.1⟩

theorem ListMerge.preserves (h : ListMerge r name d fs out members)
    (budget : Nat) :
    Combined name fs out ∧ ListRule.Receives d.member d.bounds budget out members := by
  obtain ⟨_, vs, sel, join, lines, count⟩ := h
  exact ⟨⟨vs, sel, join⟩, lines.received join count budget⟩

/-- For a locally delimited member language, *all* readings of the
combined spelling are exactly the original ordered members. Without
this hypothesis an alternative could consume a separator as data. -/
theorem ListMerge.read_iff (h : ListMerge r name d fs out members)
    (cut : ListRule.Delimited d.member) :
    ListRule.Receives d.member d.bounds budget out xs ↔ xs = members := by
  have sent := (h.preserves budget).2
  exact ⟨fun k => cut.unique k sent, fun e => e.symm ▸ sent⟩

theorem ListMerge.not_cookie (h : ListMerge r name d fs out members) :
    ¬ SameName name (bytes "set-cookie") := by
  obtain ⟨decl, _⟩ := h
  intro cookie
  have eq : foldCase name = bytes "set-cookie" := cookie
  simp [ListRegistry.lookup, eq] at decl

end Http
