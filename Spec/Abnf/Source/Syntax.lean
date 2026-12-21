import Abnf
import Abnf.Source.Form

/-!
# ABNF source (RFC 5234 §§2–4 and RFC 7405)

The products of the metagrammar are definitions, in source order. A
reference, extension or prose description need not be resolvable in the
same document. Resolution and the policy for self-contained excerpts are
separate from spelling.

Copyright (C) The IETF Trust 2008. This version of this ABNF grammar is
part of RFC 5234; see the RFC itself for full legal notices.
-/
namespace Abnf.Source

inductive Edition where
  | rfc5234
  | rfc7405
  deriving DecidableEq, Repr

structure Rule where
  name : String
  extend : Bool
  body : Expr
  deriving DecidableEq, Repr

def chain : List Expr → Expr
  | [] => .empty
  | [e] => e
  | e :: es => .seq e (chain es)

def terminal (n : Nat) := Expr.range n n

def letter (sensitive : Bool) (c : Char) : Expr :=
  if sensitive || !c.isAlpha then terminal c.toNat
  else .alt (terminal c.toUpper.toNat) (terminal c.toLower.toNat)

def literal (sensitive : Bool) (cs : Text) := chain (cs.map (letter sensitive))

/-- The angle brackets keep the external name disjoint from all rulenames.
A host supplies a binding for the description if it knows its meaning. -/
def prose (cs : Text) : Expr := .ref (String.ofList ('<' :: cs ++ ['>']))

abbrev Production := Form Expr

namespace Production

def skipLeft (p : Production α) (q : Production β) : Production β := (p.pair q).map Prod.snd
def skipRight (p : Production α) (q : Production β) : Production α := (p.pair q).map Prod.fst
def plus (p : Production α) := (p.pair p.many).map (fun (a, as) => a :: as)
def optional (p : Production α) := (p.map some).alt (.pure none)
def char (c : Char) : Production Char := .atom (· == c)
def tag (c : Char) : Production Char := .atom (·.toLower == c)

end Production
open Production
local infixl:55 " <· " => skipRight
local infixl:55 " ·> " => skipLeft
local infixl:50 " <+> " => Form.alt

def name : Production String :=
  ((Form.atom Char.isAlpha).pair (.many (.atom fun c => c.isAlphanum || c == '-'))).map
    fun (c,cs) => canonical (String.ofList (c::cs))

def wsp : Production Char := .atom fun c => c == ' ' || c == '\t'

def comment : Production Text :=
  char ';' ·> Form.many (.atom fun c => c == '\t' || (' ' ≤ c && c ≤ '~'))

/-- A comment can appear only where a CRLF can occur. -/
def newline := optional comment ·> char '\r' ·> char '\n'
def cWsp := wsp <+> (newline ·> wsp)
def padding := cWsp.many

def quoted : Production Text :=
  char '"' ·> Form.many (.atom fun c => ' ' ≤ c && c ≤ '~' && c != '"') <· char '"'

def charVal (edition : Edition) : Production Expr :=
  let plain := quoted.map (literal false)
  match edition with
  | .rfc5234 => plain
  | .rfc7405 => plain <+> (char '%' ·> tag 'i' ·> plain) <+>
      (char '%' ·> tag 's' ·> quoted.map (literal true))

def proseVal : Production Expr :=
  (char '<' ·> Form.many (.atom fun c => ' ' ≤ c && c ≤ '~' && c != '>') <· char '>').map prose

def digitValue (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toUpper.toNat - 55

def number (base : Nat) : Production Nat :=
  (plus (.atom fun c => c.isHexDigit && digitValue c < base)).map fun ds =>
    ds.foldl (fun acc c => base * acc + digitValue c) 0

def numeric (base : Nat) : Production Expr :=
  let n := number base
  let range := ((n <· char '-').pair n).map fun (lo,hi) => Expr.range lo hi
  let series := (n.pair (char '.' ·> n).many).map fun (x,xs) => chain ((x::xs).map terminal)
  range <+> series

def numVal := char '%' ·> ((tag 'b' ·> numeric 2) <+> (tag 'd' ·> numeric 10) <+>
  (tag 'x' ·> numeric 16))

def bounds : Production (Nat × Option Nat) :=
  let n := number 10
  let exactCount := n.map (fun x => (x, some x))
  let interval := ((optional n <· char '*').pair (optional n)).map fun (x,y) => (x.getD 0, y)
  exactCount <+> interval

/-- The only recursive cases are group and option. Their contents use
the same padded alternation, including the same choice of edition. -/
def element (edition : Edition) : Production Expr :=
  name.map Expr.ref <+> .inside '(' ')' <+> (Form.inside '[' ']').map (Expr.rep 0 (some 1))
    <+> charVal edition <+> numVal <+> proseVal

def repetition (edition : Edition) :=
  ((optional bounds).pair (element edition)).map fun
    | (none, e) => e
    | (some (lo,hi), e) => Expr.rep lo hi e

def concatenation (edition : Edition) :=
  let factor := repetition edition
  (factor.pair (plus cWsp ·> factor).many).map fun (e,es) => chain (e::es)

def alternation (edition : Edition) :=
  let term := concatenation edition
  (term.pair (padding ·> char '/' ·> padding ·> term).many).map fun (e,es) => es.foldl Expr.alt e

def nested (edition : Edition) := padding ·> alternation edition <· padding

def definedAs := padding ·> char '=' ·> (optional (char '/')).map Option.isSome <· padding

/-- At the end of a rule, a folded blank or comment line is itself a
rulelist item. Splitting it there avoids multiple partitions of blank
lines. Interior folds (including before a slash) remain c-wsp. -/
def line (edition : Edition) : Production (Option Rule) :=
  let rule := (name.pair (definedAs.pair (alternation edition))).map
    fun (key,extend,e) => Rule.mk key extend e
  optional rule <· wsp.many <· newline

def rulelist (edition : Edition) :=
  (plus (line edition)).map (List.filterMap id)

/-- Complete, strictly CRLF-terminated source, including blank and
comment lines. No resolution, dedenting or end-of-file repair. -/
def Reads (edition : Edition) (source : String) (rules : List Rule) : Prop :=
  Form.Generates (nested edition) (rulelist edition) source.toList rules

end Abnf.Source
