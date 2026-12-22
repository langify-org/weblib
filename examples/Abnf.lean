import Abnf.Notation
import Abnf.Codec
import Abnf.Decision

open Abnf

-- Test each strict edition before any excerpt indentation or newline repair.
#guard [Source.Edition.rfc5234, .rfc7405].all fun edition =>
  !(Source.read edition "x = <a date>\r\n").isEmpty &&
  !(Source.read edition "x = \"A\"\r\n").isEmpty &&
  (Source.read edition "x = \"A\"\n").isEmpty &&
  ["%i", "%s"].all fun tag =>
    (Source.read edition s!"x = {tag}\"A\"\r\n").isEmpty == (edition == .rfc5234)

-- Cross-check the hand-written core table and selected expansions.
/- Copyright (C) The IETF Trust 2008. This version of this ABNF grammar is part of RFC
5234; see the RFC itself for full legal notices. -/
example : (abnf% r#"
ALPHA = %x41-5A / %x61-7A
BIT = "0" / "1"
CHAR = %x01-7F
CR = %x0D
CRLF = CR LF
CTL = %x00-1F / %x7F
DIGIT = %x30-39
DQUOTE = %x22
HEXDIG = DIGIT / "A" / "B" / "C" / "D" / "E" / "F"
HTAB = %x09
LF = %x0A
LWSP = *(WSP / CRLF WSP)
OCTET = %x00-FF
SP = %x20
VCHAR = %x21-7E
WSP = SP / HTAB
"#) = Source.core := rfl

example : (abnf% r#"A = "x" / %i"x"
a =/ %s"x""#) =
    [("a", .alt (.alt (.alt (.range 88 88) (.range 120 120))
                       (.alt (.range 88 88) (.range 120 120))) (.range 120 120))] := rfl

example : (abnf% r#"tag = [%b11.100 %d5-7] ; inline
  / 2*3DIGIT
"#) = [("tag", .alt (.rep 0 (some 1) (.seq (.seq (.range 3 3) (.range 4 4)) (.range 5 7)))
                      (.rep 2 (some 3) (.ref "digit"))),
       ("digit", .range 48 57)] := rfl

example : (abnf% "x = 0%xFF *2v\r\nv = 1*%x61\r\n") =
    [("x", .seq (.rep 0 (some 0) (.range 255 255)) (.rep 0 (some 2) (.ref "v"))),
     ("v", .rep 1 none (.range 97 97))] := rfl

#guard ["foo = bar", "foo =/ %x00", "x = %x00\nX = %x01", "x = %xFF-10", "x = 3*2BIT",
        "x = <a date>", "x = %b2", "x = /", "x = %x41%x42", "x = (A / B",
        "x = %d0\ntrailing junk", "x = %sabc", "x = *", ""].all fun s =>
    (Reader.read s).isOk == false

-- Non-prioritized choice. The first branch consumes too little.
private def nested := abnf% r#"
    word = ("a" / "ab") "c"
    list = [word
            / "(" list ")"]
"#

example : Accepts nested "LIST" ("(AbC)".toList.map Char.toNat) := by
  fail_if_success prove_abnf 1
  prove_abnf

-- A cut branch can still match any prefix. Shallow failure cannot reject.
example : ¬Accepts nested "list" ("(ab)".toList.map Char.toNat) := by
  fail_if_success prove_abnf 1
  prove_abnf

example : ¬Accepts (abnf% "x = 2*3DIGIT") "x" [49, 50, 51, 52] := by prove_abnf
example : ¬Accepts (abnf% "x = 2*3DIGIT") "x" [49] := by prove_abnf

-- Even a nullable repetition can have a required number of occurrences.
example : Accepts (abnf% r#"a = 2*3"""#) "a" [] := by
  prove_abnf 5

-- After expansion, repetition can still accept words of unbounded length.
-- The body may be nullable and have a nonzero lower bound.
private def gaps := abnf% r#"phrase = 3*["a"]"#
private theorem gaps_ok : Covered gaps "phrase" 8 := by decide +kernel
example : check gaps "phrase" 8 gaps_ok [] = true := by decide +kernel
example : check gaps "phrase" 8 gaps_ok [88] = false := by decide +kernel

-- A cycle alone cannot provide a finite derivation.
private def loop : Grammar := abnf% "x = x"

example : ¬ Covered loop "x" 10 := by decide +kernel

example (xs) : ¬ Accepts loop "x" xs := by
  have impossible (e) (p : Derives loop e xs) : e ≠ .ref "x" := by
    induction p with
    | ref found _ ih =>
      intro he
      cases he
      change some (Expr.ref "x") = some _ at found
      exact ih (Option.some.inj found).symm
    | _ => simp
  intro h
  exact impossible _ h (by decide)

-- Finite overestimates need not rule out every invalid word.
example : [] ∈ possible loop n (.ref "x") [] := by
  induction n with
  | zero => exact List.mem_singleton_self _
  | succ _ ih => exact ih

-- The type interpreter can expand "word" independently of the recursive
-- "list" in the same block. A construction failure is not a rejection.
example : (codec? nested "LIST").isNone := by decide +kernel
private def word := codec nested "WORD"
example : (word.parse [65, 98, 67]).map word.render = some [65, 98, 67] := by decide +kernel

-- Nullable repetitions keep the lower bound. The public type exposes
-- optional elements, even when several spellings denote the same count.
private def phrase := codec gaps "phrase"
example : phrase.Value = Codec.Series (Option (Sum (Codec.Terminal 65 65)
    (Codec.Terminal 97 97))) 3 none := rfl
example : (phrase.parse []).isSome := by decide +kernel

-- A value round trip would be false in general.
private def two := codec (abnf% "x = %x41 / %x41") "x"
example : ∃ a b : two.Value, a ≠ b ∧ two.render a = two.render b := by
  exact ⟨.inl ⟨65, by decide⟩, .inr ⟨65, by decide⟩, (by intro h; cases h), rfl⟩

-- Bounds count occurrences even on an alphabet where symbols may
-- share the same terminal code. A positive minimum can accept the empty word.
example (code : α → Nat) (xs : List α) (lo hi : Nat) :
    Derives [] (.rep lo (some hi) .empty) (xs.map code) ↔ lo ≤ hi ∧ xs = [] := by
  have silent (w : List α) :
      Derives [] .empty (w.map code) ↔ ∃ _ : Unit, True ∧ w = [] := by
    constructor
    · intro h
      generalize eq : w.map code = word at h
      cases h
      simpa using eq
    · rintro ⟨_, _, rfl⟩
      exact .empty
  rw [Derives.repeats_iff code silent]
  simp only [Repeats.spells (fun _ : Unit => ([] : List α)) (fun _ => True)]
  constructor
  · rintro ⟨vs, small, large, _, rfl⟩
    exact ⟨Nat.le_trans small (large hi rfl), by simp⟩
  · rintro ⟨ok, rfl⟩
    exact ⟨List.replicate lo (), by simp [ok]⟩
