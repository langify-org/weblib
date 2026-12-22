import Sse.Decode

/-! HTML §9.2.6. CR always completes a line immediately. Remember
it just long enough to absorb the LF of a CRLF, across any boundary. -/
namespace Sse

structure Cursor where
  reversed : List Char := []
  afterCR : Bool := false
  deriving Repr, DecidableEq

def Cursor.text (c : Cursor) := c.reversed.reverse

inductive LineStep : Cursor → Char → Cursor → List (List Char) → Prop where
  | cr : LineStep s '\r' {afterCR := true} [s.text]
  | pair : s.afterCR = true → LineStep s '\n' {} []
  | lf : s.afterCR = false → LineStep s '\n' {} [s.text]
  | char : c ≠ '\r' → c ≠ '\n' → t.afterCR = false → t.text = s.text ++ [c] →
      LineStep s c t []

inductive Line where
  | blank
  | comment
  | field (name value : String)
  deriving DecidableEq, Repr

/-- Only a single U+0020 immediately after the first colon is optional. -/
def unspace : List Char → List Char
  | ' ' :: cs => cs
  | cs => cs

inductive ReadsLine : List Char → Line → Prop where
  | blank : ReadsLine [] .blank
  | comment : ReadsLine (':' :: cs) .comment
  | bare : name ≠ [] → ':' ∉ name → ReadsLine name (.field (String.ofList name) "")
  | colon : name ≠ [] → ':' ∉ name →
      ReadsLine (name ++ ':' :: value) (.field (String.ofList name) (String.ofList (unspace value)))

end Sse
