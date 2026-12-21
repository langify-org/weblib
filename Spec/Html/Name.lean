/-!
# Attribute names in HTML syntax

HTML §13.1.2.3, Infra §§4.6–4.7. The input is a Lean string of Unicode
scalars. This is the local spelling rule, independent of whether an element
permits an attribute or a tokenizer encounters a parse error.
-/
namespace Html

def Control (c : Char) : Prop :=
  c.toNat ≤ 0x1F ∨ (0x7F ≤ c.toNat ∧ c.toNat ≤ 0x9F)

def Noncharacter (c : Char) : Prop :=
  (0xFDD0 ≤ c.toNat ∧ c.toNat ≤ 0xFDEF) ∨ 0xFFFE ≤ c.toNat % 0x10000

def NameChar (c : Char) : Prop :=
  ¬ Control c ∧ ¬ Noncharacter c ∧ c ∉ [' ', '"', '\'', '>', '/', '=']

instance (c : Char) : Decidable (NameChar c) := by
  unfold NameChar Control Noncharacter
  infer_instance

def ValidName (s : String) : Prop :=
  s.toList ≠ [] ∧ ∀ c ∈ s.toList, NameChar c

/-- Infra ASCII lowercase. In particular there is no Unicode case folding. -/
def lower (c : Char) : Char :=
  if 0x41 ≤ c.toNat ∧ c.toNat ≤ 0x5A then Char.ofNat (c.toNat + 0x20) else c

def asciiKey (s : String) := s.map lower

def AsciiMatch (s t : String) : Prop := asciiKey s = asciiKey t

/-- In the attribute name state, NUL becomes U+FFFD even though it is
forbidden in an authored name. The input here excludes delimiters. -/
def tokenChar (c : Char) := if c = '\x00' then '�' else lower c

def tokenKey (s : String) := s.map tokenChar

theorem tokenKey_eq {s : String} (h : ValidName s) : tokenKey s = asciiKey s := by
  apply String.toList_inj.mp
  rw [tokenKey, asciiKey, String.toList_map, String.toList_map, List.map_inj_left]
  intro c hc
  have hn : c ≠ '\x00' := by
    intro e
    subst c
    exact (h.2 _ hc).1 (Or.inl (by decide))
  simp [tokenChar, hn]

structure Attribute where
  name : String
  value : String
  deriving DecidableEq, Repr

def Attribute.normalized (a : Attribute) : Attribute := { a with name := tokenKey a.name }

/-- Quantify over occurrences, including multiple copies of the same pair. -/
def Unique (xs : List Attribute) : Prop :=
  xs.Pairwise fun a b => ¬ AsciiMatch a.name b.name

theorem unique_iff (xs : List Attribute) :
    Unique xs ↔ (xs.map fun a => asciiKey a.name).Nodup := by
  simp [Unique, AsciiMatch, List.Nodup, List.pairwise_map]

theorem lower_code (c : Char) : (lower c).toNat =
    if 0x41 ≤ c.toNat ∧ c.toNat ≤ 0x5A then c.toNat + 0x20 else c.toNat := by
  unfold lower
  split
  · unfold Char.ofNat
    rw [dite_eq_left (by unfold Nat.isValidChar; omega)]
    rfl
  · rfl

private theorem tokenChar_fixed (c : Char) : tokenChar (tokenChar c) = tokenChar c := by
  by_cases h : c = '\x00'
  · subst c; decide
  have hn : c.toNat ≠ 0 := by
    change c.toNat ≠ Char.toNat '\x00'
    exact fun e => h (Char.toNat_inj.mp e)
  have nz : lower c ≠ '\x00' := by
    rw [Ne, ← Char.toNat_inj, lower_code]
    change _ ≠ 0
    split <;> omega
  simp only [tokenChar, ite_eq_right h, ite_eq_right nz]
  rw [← Char.toNat_inj, lower_code, lower_code]
  grind

theorem tokenKey_fixed (s : String) : tokenKey (tokenKey s) = tokenKey s := by
  unfold tokenKey
  rw [String.map_map, show tokenChar ∘ tokenChar = tokenChar from funext tokenChar_fixed]

theorem Attribute.normalized_fixed (a : Attribute) :
    a.normalized.normalized = a.normalized := by
  simp [normalized, tokenKey_fixed]

end Html
