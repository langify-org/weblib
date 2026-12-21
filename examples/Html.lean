import HtmlLean

/-! One start tag. Input names are raw. Attribute values stand for values
supplied by the caller. Compare the author rule with tokenizer recovery. -/
open Html HtmlLean

private def attrs : List Attribute := [⟨"id", "a"⟩, ⟨"ID", "b"⟩, ⟨"Id", "c"⟩, ⟨"class", "x"⟩]

example : ¬ Unique attrs := by rw [← HtmlLean.unique_iff]; decide +kernel
example : Recovery attrs [.keep ⟨"id", "a"⟩, .duplicate "id", .duplicate "id",
                           .keep ⟨"class", "x"⟩] := by
  rw [← recover_iff]
  decide +kernel

-- No Unicode case folding, including in foreign-content attribute names.
example : unique [⟨"Ä", ""⟩, ⟨"ä", ""⟩] = true := by decide +kernel
example : unique [⟨"a", ""⟩, ⟨"a", ""⟩] = false := by decide +kernel
example : recover [] = [] := by decide +kernel

-- The no-NUL precondition matters. Two distinct raw names can collide.
private def malformed : List Attribute := [⟨"a\x00", "first"⟩, ⟨"a�", "second"⟩]
example : unique malformed = true := by decide +kernel
example : recover malformed = [.keep ⟨"a�", "first"⟩, .duplicate "a�"] := by decide +kernel

example : validName "data-京" = true := by decide +kernel
example : validName "" = false := by decide +kernel
example : validName "a=" = false := by decide +kernel
example : validName "a\x7f" = false := by decide +kernel
example : validName "a\x9f" = false := by decide +kernel
example : validName "a\xa0" = true := by decide +kernel
example : validName "\uFDD0" = false := by decide +kernel
example : validName "\uFDEF" = false := by decide +kernel
example : validName "\uFDF0" = true := by decide +kernel
example : validName (String.singleton (Char.ofNat 0x10FFFE)) = false := by decide +kernel

-- Name spelling alone does not establish the absence of parse errors.
example : validName "a<b" = true := by decide +kernel
example : (readName "A<B>".toList).errors = [.unexpectedCharacter] := by decide +kernel
example : (readName "A\x00B='v'".toList).name = "a�b" := by decide +kernel
example : (readName "'\x00\"".toList).errors =
    [.unexpectedCharacter, .unexpectedNull, .unexpectedCharacter] := by decide +kernel
example : readName "ID=v".toList = ⟨['I', 'D'], .beforeValue, ['v']⟩ := by decide +kernel
example : readName "id/>".toList = ⟨['i', 'd'], .afterName, ['/', '>']⟩ := by decide +kernel
example : readName "a\tb".toList = ⟨['a'], .afterName, ['\t', 'b']⟩ := by decide +kernel
example : readName "ID".toList = ⟨['I', 'D'], .afterName, []⟩ := by decide +kernel

example (xs : List Attribute) (n : String) :
    (kept (recover xs)).find? (fun a => a.name == n) =
    (xs.map Attribute.normalized).find? (fun a => a.name == n) :=
  Resolves.first (recover_correct xs) n (by simp)
