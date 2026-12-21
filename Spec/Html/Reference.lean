import Html.Entities
import Html.Name

/-! HTML §§13.1.4, 13.2.5.77–84 and 13.5. The caller has consumed '&'.
Offsets count preprocessed Unicode scalars, starting immediately after it. -/
namespace Html.Reference

inductive Fault where
  | missingSemicolon | unknownName | noDigits | null | outside | surrogate | noncharacter | control
  deriving DecidableEq, Repr

def Fault.code : Fault → String
  | .missingSemicolon => "missing-semicolon-after-character-reference"
  | .unknownName => "unknown-named-character-reference"
  | .noDigits => "absence-of-digits-in-numeric-character-reference"
  | .null => "null-character-reference"
  | .outside => "character-reference-outside-unicode-range"
  | .surrogate => "surrogate-character-reference"
  | .noncharacter => "noncharacter-character-reference"
  | .control => "control-character-reference"

/-- Numeric references in author syntax must denote a scalar. TAB, LF and FF
are exceptions to the control prohibition. CR is explicitly excluded. -/
def Allowed (n : Nat) : Prop :=
  n ≤ 0x10FFFF ∧ ¬ (0xD800 ≤ n ∧ n ≤ 0xDFFF) ∧
  ¬ (0xFDD0 ≤ n ∧ n ≤ 0xFDEF) ∧ n % 65536 < 65534 ∧
  (n ∈ [9, 10, 12] ∨ (31 < n ∧ ¬ (127 ≤ n ∧ n ≤ 159)))

def fault (n : Nat) : Option Fault :=
  if n = 0 then some .null
  else if 0x10FFFF < n then some .outside
  else if 0xD800 ≤ n ∧ n ≤ 0xDFFF then some .surrogate
  else if (0xFDD0 ≤ n ∧ n ≤ 0xFDEF) ∨ 65534 ≤ n % 65536 then some .noncharacter
  else if (n ≤ 31 ∧ n ∉ [9, 10, 12]) ∨ (127 ≤ n ∧ n ≤ 159) then some .control
  else none

theorem fault_none_iff (n : Nat) : fault n = none ↔ Allowed n := by
  simp [fault, Allowed]
  grind

/-- Only the 27 rows listed in the numeric character reference end state
are remapped. Other C1 controls are emitted unchanged with an error. -/
def legacy : Nat → Nat
  | 0x80 => 0x20AC | 0x82 => 0x201A | 0x83 => 0x0192 | 0x84 => 0x201E
  | 0x85 => 0x2026 | 0x86 => 0x2020 | 0x87 => 0x2021 | 0x88 => 0x02C6
  | 0x89 => 0x2030 | 0x8A => 0x0160 | 0x8B => 0x2039 | 0x8C => 0x0152
  | 0x8E => 0x017D | 0x91 => 0x2018 | 0x92 => 0x2019 | 0x93 => 0x201C
  | 0x94 => 0x201D | 0x95 => 0x2022 | 0x96 => 0x2013 | 0x97 => 0x2014
  | 0x98 => 0x02DC | 0x99 => 0x2122 | 0x9A => 0x0161 | 0x9B => 0x203A
  | 0x9C => 0x0153 | 0x9E => 0x017E | 0x9F => 0x0178
  | n => n

def emit (n : Nat) : Char :=
  match fault n with
  | some .null | some .outside | some .surrogate => '�'
  | some .control => Char.ofNat (legacy n)
  | _ => Char.ofNat n

theorem emit_allowed {n : Nat} (h : Allowed n) : (emit n).toNat = n := by
  have hn : n.isValidChar := by
    unfold Allowed at h
    unfold Nat.isValidChar
    omega
  simp only [emit, (fault_none_iff _).mpr h, Char.ofNat, dite_eq_left hn]
  rfl

inductive Radix where
  | decimal | hex
  deriving DecidableEq, Repr

def Radix.base : Radix → Nat
  | .decimal => 10
  | .hex => 16

def digit (b : Radix) (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48)
  else if b = .hex ∧ 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 55)
  else if b = .hex ∧ 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87)
  else none

/-- Value of a sequence of digits, starting with accumulator n. -/
inductive Digits (b : Radix) : Nat → List Char → Nat → Prop where
  | nil : Digits b n [] n
  | cons : digit b c = some d → Digits b (n * b.base + d) cs m → Digits b n (c :: cs) m

abbrev Entry := String × List Char

def Longest (table : List Entry) (input : List Char) : Option Entry → Prop
  | none => ∀ e ∈ table, ¬ e.1.toList <+: input
  | some e => e ∈ table ∧ e.1.toList <+: input ∧
      ∀ x ∈ table, x.1.toList <+: input → x.1.toList.length ≤ e.1.toList.length

/-- Source spellings include both delimiters. Legacy table keys without a
semicolon are available to the tokenizer only. -/
inductive Denotes : List Char → List Char → Prop where
  | named : (k, v) ∈ Entities.table → k.toList.getLast? = some ';' →
      Denotes ('&' :: k.toList) v
  | decimal : ds ≠ [] → Digits .decimal 0 ds n → Allowed n →
      Denotes (['&', '#'] ++ ds ++ [';']) [Char.ofNat n]
  | hex : x ∈ ['x', 'X'] → ds ≠ [] → Digits .hex 0 ds n → Allowed n →
      Denotes (['&', '#', x] ++ ds ++ [';']) [Char.ofNat n]

structure Result where
  used : Nat
  chars : List Char
  faults : List Fault
  deriving Repr, DecidableEq

end Html.Reference
