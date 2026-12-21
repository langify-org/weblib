import Abnf.Characters
import Abnf.Notation
import JsonPointer.Token

namespace JsonPointer
open Abnf

/- Copyright (c) 2013 IETF Trust and the persons identified as authors of the code. All
rights reserved.

Redistribution and use in source and binary forms, with or without modification, is
permitted pursuant to, and subject to the license terms contained in, the Simplified
BSD License set forth in Section 4.c of the IETF Trust’s Legal Provisions Relating to
IETF Documents (http://trustee.ietf.org/license-info). -/

/-- RFC 6901 §§3–4. Terminals are character codes. An array index is
a restriction imposed on a decoded token only when visiting an array. -/
def grammar : Grammar := abnf% r#"
json-pointer    = *( "/" reference-token )
reference-token = *( unescaped / escaped )
unescaped       = %x00-2E / %x30-7D / %x7F-10FFFF
escaped         = "~" ( "0" / "1" )

array-index     = %x30 / ( %x31-39 *(%x30-39) )
"#

def Syntax (s : String) : Prop := Matches grammar (.ref "json-pointer") s.toList

def ArrayIndex (s : String) : Prop := Matches grammar (.ref "array-index") s.toList

/-- A second characterization convenient for proving facts about indices. -/
theorem arrayIndex_iff (s : String) :
    ArrayIndex s ↔ s.toList = ['0'] ∨
      ∃ c cs, s.toList = c :: cs ∧ 49 ≤ c.toNat ∧ c.toNat ≤ 57 ∧
        ∀ d ∈ cs, 48 ≤ d.toNat ∧ d.toNat ≤ 57 := by
  unfold ArrayIndex Matches
  rw [Derives.ref_iff (e := .alt (.range '0'.toNat '0'.toNat)
    (.seq (.range 49 57) (.rep 0 none (.range 48 57)))) (by rfl), Derives.alt_iff]
  change Matches grammar _ _ ∨ Matches grammar _ _ ↔ _
  rw [Matches.char_iff '0', Matches.seq_iff]
  have tail (cs) : Matches grammar (.rep 0 none (.range 48 57)) cs ↔
      ∀ d ∈ cs, 48 ≤ d.toNat ∧ d.toNat ≤ 57 := by
    simp [Matches, Derives.star_range_iff]
  refine or_congr Iff.rfl ?_
  simp only [Matches.range_iff, tail]
  constructor
  · rintro ⟨_, cs, ⟨c, rfl, p, q⟩, h, eq⟩
    exact ⟨c, cs, eq.symm, p, q, h⟩
  · rintro ⟨c, cs, h, p, q, r⟩
    exact ⟨_, _, ⟨c, rfl, p, q⟩, r, h.symm⟩

private def piece := Expr.alt (.ref "unescaped") (.ref "escaped")

private theorem unescaped (xs : List Char) :
    Matches grammar (.ref "unescaped") xs ↔ ∃ c, xs = [c] ∧ c ≠ '/' ∧ c ≠ '~' := by
  unfold Matches
  rw [Derives.ref_iff (e := .alt (.alt (.range 0 46) (.range 48 125)) (.range 127 1114111))
    (by rfl), Derives.alt_iff, Derives.alt_iff]
  change (Matches grammar _ xs ∨ Matches grammar _ xs) ∨ Matches grammar _ xs ↔ _
  simp only [Matches.range_iff]
  have valid (c : Char) : c.toNat < 1114112 := by
    have h : Nat.isValidChar c.toNat := c.valid
    unfold Nat.isValidChar at h
    omega
  have eqs (c : Char) : (c ≠ '/' ∧ c ≠ '~') ↔ (c.toNat ≠ 47 ∧ c.toNat ≠ 126) := by
    simp only [Ne, ← Char.toNat_inj]
    rfl
  constructor
  · rintro ((⟨c, rfl, p, q⟩ | ⟨c, rfl, p, q⟩) | ⟨c, rfl, p, q⟩) <;>
      exact ⟨c, rfl, (eqs c).mpr (by omega)⟩
  · rintro ⟨c, rfl, h⟩
    have := (eqs c).mp h
    have := valid c
    simp only [List.cons.injEq, and_true, exists_eq_left']
    omega

private theorem escaped (xs : List Char) :
    Matches grammar (.ref "escaped") xs ↔ xs = ['~', '0'] ∨ xs = ['~', '1'] := by
  unfold Matches
  rw [Derives.ref_iff (e := .seq (.range '~'.toNat '~'.toNat) (.alt (.range '0'.toNat '0'.toNat) (.range 49 49))) (by rfl)]
  change Matches grammar _ xs ↔ _
  rw [Matches.seq_iff]
  have digits (cs : List Char) :
      Matches grammar (.alt (.range '0'.toNat '0'.toNat) (.range 49 49)) cs ↔ cs = ['0'] ∨ cs = ['1'] :=
    Derives.alt_iff.trans (or_congr (Matches.char_iff '0') (Matches.char_iff '1'))
  simp only [Matches.char_iff '~', digits]
  constructor
  · rintro ⟨_, _, rfl, rfl | rfl, rfl⟩
    · exact .inl rfl
    · exact .inr rfl
  · rintro (rfl | rfl)
    · exact ⟨_, _, rfl, .inl rfl, rfl⟩
    · exact ⟨_, _, rfl, .inr rfl, rfl⟩

private theorem piece_iff (xs : List Char) :
    Matches grammar piece xs ↔ ∃ c, spell c = xs := by
  rw [show Matches grammar piece xs ↔ _ from Derives.alt_iff, ← Matches, ← Matches,
    unescaped, escaped]
  constructor
  · rintro (⟨c, rfl, p, q⟩ | rfl | rfl)
    · exact ⟨c, by simp [spell, p, q]⟩
    · exact ⟨'~', rfl⟩
    · exact ⟨'/', rfl⟩
  · rintro ⟨c, rfl⟩
    by_cases a : c = '~'
    · subst c; exact .inr (.inl rfl)
    by_cases b : c = '/'
    · subst c; exact .inr (.inr rfl)
    exact .inl ⟨c, by simp [spell, a, b], b, a⟩

theorem referenceToken_iff (xs : List Char) :
    Matches grammar (.ref "reference-token") xs ↔ ∃ s, (encodeToken s).toList = xs := by
  refine (Derives.ref_iff (e := .rep 0 none piece) (by rfl)).trans ?_
  refine (Matches.star_iff spell piece_iff).trans ?_
  constructor
  · rintro ⟨cs, rfl⟩
    exact ⟨.ofList cs, by simp [encodeToken]⟩
  · rintro ⟨s, rfl⟩
    exact ⟨s.toList, by simp [encodeToken]⟩

private theorem segment_iff (xs : List Char) :
    Matches grammar (.seq (.range '/'.toNat '/'.toNat) (.ref "reference-token")) xs ↔
      ∃ s, (segment s).toList = xs := by
  simp only [Matches.seq_iff, Matches.char_iff '/', referenceToken_iff]
  constructor
  · rintro ⟨_, _, rfl, ⟨s, rfl⟩, rfl⟩
    exact ⟨s, by simp [segment]⟩
  · rintro ⟨s, rfl⟩
    exact ⟨_, _, rfl, ⟨s, rfl⟩, by simp [segment]⟩

/-- A Unicode string matches the RFC grammar exactly when it is the
encoding of some path. This includes the empty path and empty tokens. -/
theorem syntax_iff (s : String) : Syntax s ↔ ∃ path, encode path = s := by
  refine (Derives.ref_iff (e := .rep 0 none (.seq (.range '/'.toNat '/'.toNat) (.ref "reference-token")))
    (by rfl)).trans ?_
  refine (Matches.star_iff (fun key => (segment key).toList) segment_iff).trans ?_
  constructor
  · rintro ⟨path, h⟩
    exact ⟨path, by simp [encode, h]⟩
  · rintro ⟨path, rfl⟩
    exact ⟨path, by simp [encode]⟩

/-- Format checks apply to decoded JSON strings. URI fragment syntax
belongs to a separate representation (RFC 6901 §§5–6). -/
def isPointer (s : String) : Bool := (decode s).isSome

theorem isPointer_iff : isPointer s ↔ Syntax s := by
  simp only [isPointer, Option.isSome_iff_exists, decode_iff, syntax_iff]

end JsonPointer
