import Html.Name

/-!
# HTML §13.2.5.33, attribute name state

The input is the remaining preprocessed character stream on entry to this
state. We record just the contribution of this state to the current name.
Any existing prefix (e.g. '=' from §13.2.5.32) belongs to the caller.
-/
namespace Html.NameState

inductive Next where
  | afterName
  | beforeValue
  deriving Repr, DecidableEq

inductive Error where
  | unexpectedNull
  | unexpectedCharacter
  deriving Repr, DecidableEq

def error? (c : Char) : Option Error :=
  if c = '\x00' then some .unexpectedNull
  else if c ∈ ['"', '\'', '<'] then some .unexpectedCharacter
  else none

/-- Slash, greater-than and the four whitespace characters in this state
must be reconsumed. CR has already been handled by input preprocessing. -/
def Reconsume (c : Char) : Prop := c ∈ ['\t', '\n', '\x0c', ' ', '/', '>']

instance (c : Char) : Decidable (Reconsume c) := by
  unfold Reconsume
  infer_instance

structure Result where
  raw : List Char
  next : Next
  rest : List Char
  deriving Repr, DecidableEq

def Result.name (r : Result) := tokenKey (String.ofList r.raw)

def Result.errors (r : Result) := r.raw.filterMap error?

/-- A maximal name segment and the unconsumed suffix. EOF is reconsumed
in the after attribute name state, which is responsible for eof-in-tag. -/
inductive Reads : List Char → Result → Prop where
  | eof : Reads [] ⟨[], .afterName, []⟩
  | delimiter : Reconsume c → Reads (c :: cs) ⟨[], .afterName, c :: cs⟩
  | equals : Reads ('=' :: cs) ⟨[], .beforeValue, cs⟩
  | append : ¬ Reconsume c → c ≠ '=' → Reads cs r →
      Reads (c :: cs) { r with raw := c :: r.raw }

theorem Reads.reconstruct {cs r} (h : Reads cs r) :
    r.raw ++ (if r.next = .beforeValue then '=' :: r.rest else r.rest) = cs := by
  induction h <;> simp_all

theorem Reads.unique {cs r s} (h : Reads cs r) (g : Reads cs s) : r = s := by
  induction h generalizing s with
  | eof => cases g; rfl
  | delimiter hc => cases g <;> simp_all [Reconsume]
  | equals => cases g <;> simp_all [Reconsume]
  | append _ _ _ ih =>
    cases g with
    | append _ _ h => rw [ih h]
    | _ => contradiction

private theorem valid_ne {c : Char} (h : NameChar c) : ¬ Reconsume c ∧ c ≠ '=' := by
  simp only [Reconsume, List.mem_cons, List.not_mem_nil, or_false]
  rcases h with ⟨h, _, h'⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
  have ht : c ≠ '\t' := by rintro rfl; exact h (Or.inl (by decide))
  have hl : c ≠ '\n' := by rintro rfl; exact h (Or.inl (by decide))
  have hf : c ≠ '\x0c' := by rintro rfl; exact h (Or.inl (by decide))
  grind

/-- A locally well-spelled name cannot terminate this state prematurely. -/
theorem Reads.prepend {cs r} (h : Reads cs r) (name : List Char)
    (valid : ∀ c ∈ name, NameChar c) :
    Reads (name ++ cs) {r with raw := name ++ r.raw} := by
  induction name with
  | nil => simpa using h
  | cons c name ih =>
    obtain ⟨hd, he⟩ := valid_ne (valid c (by simp))
    exact .append hd he (ih (fun c hc => valid c (by simp [hc])))

end Html.NameState
