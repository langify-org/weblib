import Abnf
import Lean.Elab.Term
import Std.Internal.Parsec.String

/-!
ABNF transcription aid. The reader runs only at elaboration. Its output is
ordinary data, so the intended expansion can be checked independently by rfl.
-/
namespace Abnf
open Std.Internal Parsec Parsec.String

deriving instance Lean.ToExpr for Expr

namespace Reader

private def space : Parser Unit := skipChar ' ' <|> skipChar '\t'

private def newline : Parser Unit := do
  if (← peek?) == some ';' then
    skip
    discard <| manyChars funChar
  skipChar '\n'
where
  funChar := satisfy fun c => c == '\t' || (' ' ≤ c && c ≤ '~')

-- RFC 5234 §4. A newline only continues a rule if followed by WSP.
private def wsp : Parser Unit := space <|> attempt (newline *> space)
private def pad : Parser Unit := discard (many wsp)

private def name : Parser String := do
  let first ← asciiLetter
  let tail ← manyChars (satisfy fun c => c.isAlphanum || c == '-')
  return canonical (String.singleton first ++ tail)

private def chain (es : List Expr) : Expr :=
  match es with
  | [] => .empty
  | [e] => e
  | e :: es => .seq e (chain es)

private def literal (sensitive : Bool) : Parser Expr := do
  skipChar '"'
  let s ← manyChars (satisfy fun c => ' ' ≤ c && c ≤ '~' && c != '"')
  skipChar '"'
  return chain <| s.toList.map fun c =>
    let exactChar := fun (d : Char) => Expr.range d.toNat d.toNat
    if sensitive || !c.isAlpha then exactChar c
    else .alt (exactChar c.toUpper) (exactChar c.toLower)

private def numeral (base : Nat) : Parser Nat := do
  let digitValue := fun c => if Char.isDigit c then c.toNat - 48 else c.toUpper.toNat - 55
  let ds ← many1Chars (satisfy fun c => c.isHexDigit && digitValue c < base)
  return ds.toList.foldl (fun acc c => base * acc + digitValue c) 0

private def numeric (base : Nat) : Parser Expr := do
  let n ← numeral base
  if (← peek?) == some '-' then
    skip
    let m ← numeral base
    if n > m then fail "descending terminal range"
    return .range n m
  let rest ← many (skipChar '.' *> numeral base)
  return chain ((n :: rest.toList).map fun x => .range x x)

/-- Precedence from tight to loose: repeat, concatenation, alternation. -/
private partial def expression : Parser Expr := do
  let head ← concatenation
  let more ← many (attempt (pad *> skipChar '/') *> pad *> concatenation)
  return more.foldl Expr.alt head
where
  concatenation : Parser Expr := do
    let head ← repetition
    let rest ← many do
      attempt do
        discard (many1 wsp)
        let c ← peek!
        if ['/', ')', ']', ';', '\n'].contains c then fail "end of concatenation"
      repetition
    return chain (head :: rest.toList)
  repetition : Parser Expr := do
    let lo ← optional digits
    if (← peek?) == some '*' then
      skip
      let hi ← optional digits
      if hi.any (· < lo.getD 0) then fail "descending repetition range"
      return .rep (lo.getD 0) hi (← element)
    let body ← element
    return match lo with
      | none => body
      | some n => .rep n (some n) body
  element : Parser Expr := do
    match ← peek! with
    | '(' => skip *> pad *> expression <* pad <* skipChar ')'
    | '[' => Expr.rep 0 (some 1) <$> (skip *> pad *> expression <* pad <* skipChar ']')
    | '"' => literal false
    | '%' =>
      skip
      match (← any).toLower with
      | 'x' => numeric 16
      | 'b' => numeric 2
      | 'd' => numeric 10
      | 's' => literal true
      | 'i' => literal false
      | _ => fail "expected b, d, x, s or i after %"
    | '<' => fail "prose-val requires a separate definition"
    | _ => Expr.ref <$> name

private def rules : Parser Grammar := do
  let mut g : Grammar := []
  while !(← isEof) do
    if (← peek!).isAlpha then
      let key ← name
      pad
      skipChar '='
      let extend := (← peek?) == some '/'
      if extend then skip
      pad
      let body ← expression
      match extend, g.lookup key with
      | true, none => fail s!"no previous rule for {key} =/"
      | false, some _ => fail s!"duplicate rule {key}"
      | true, some prev => g := g.map fun p => if p.1 == key then (key, .alt prev body) else p
      | false, none => g := g ++ [(key, body)]
      pad
    else
      discard (many space)
    newline
  return g

private def references : Expr → List String
  | .ref key => [key]
  | .alt a b | .seq a b => references a ++ references b
  | .rep _ _ e => references e
  | _ => []

/-- RFC 5234 Appendix B.1. A local definition takes precedence. -/
/- Copyright (C) The IETF Trust 2008.  This version of this ABNF grammar is part of RFC
5234; see the RFC itself for full legal notices. -/
private def core := r#"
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
"#

/-- Discard the left margin common to the whole excerpt, preserving the
extra indentation that marks continuation lines in RFC 5234. -/
private def excerpt (source : String) : String :=
  let lines := (source.replace "\r\n" "\n").splitOn "\n"
  let margins := lines.filterMap fun line =>
    let indent := (line.toList.takeWhile fun c => c == ' ' || c == '\t').length
    if line.length == indent then none else some indent
  let width := margins.min?.getD 0
  String.join (lines.map fun line => (line.drop width).toString ++ "\n")

/-- Close references after collecting all local rules, allowing forward
and recursive calls. Pull in only the core rules the block needs. -/
def read (source : String) : Except String Grammar := do
  let mut g ← rules.run (excerpt source)
  if g.isEmpty then throw "expected a rule"
  let library ← rules.run core
  for _ in [:library.length + 1] do
    let missing := (g.flatMap fun p => references p.2).eraseDups.filter (g.lookup · |>.isNone)
    if missing.isEmpty then return g
    for key in missing do
      let some body := library.lookup key | throw s!"undefined rule {key}"
      g := g ++ [(key, body)]
  throw "could not close core references"

end Reader

elab "abnf% " source:str : term => do
  match Reader.read source.getString with
  | .error msg => Lean.throwErrorAt source s!"ABNF: {msg}"
  | .ok g => return Lean.toExpr g

end Abnf
