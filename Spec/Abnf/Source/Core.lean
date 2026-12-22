import Abnf.Source.Rules

/-!
# RFC 5234 Appendix B.1

Copyright (C) The IETF Trust 2008. This version of this ABNF grammar is
part of RFC 5234; see the RFC itself for full legal notices.
-/
namespace Abnf.Source

/-- A separate library, interpreted over terminal numbers. In particular
CHAR excludes zero and OCTET does not. -/
def core : Grammar := [
  ("alpha", .alt (.range 65 90) (.range 97 122)),
  ("bit", .alt (terminal 48) (terminal 49)),
  ("char", .range 1 127),
  ("cr", terminal 13),
  ("crlf", .seq (.ref "cr") (.ref "lf")),
  ("ctl", .alt (.range 0 31) (terminal 127)),
  ("digit", .range 48 57),
  ("dquote", terminal 34),
  ("hexdig", "ABCDEF".toList.foldl (fun acc c => .alt acc (letter false c)) (.ref "digit")),
  ("htab", terminal 9),
  ("lf", terminal 10),
  ("lwsp", .rep 0 none (.alt (.ref "wsp") (.seq (.ref "crlf") (.ref "wsp")))),
  ("octet", .range 0 255),
  ("sp", terminal 32),
  ("vchar", .range 33 126),
  ("wsp", .alt (.ref "sp") (.ref "htab"))
]

def references : Expr → List String
  | .ref key => [key]
  | .alt a b | .seq a b => references a ++ references b
  | .rep _ _ e => references e
  | _ => []

def ordered : Expr → Bool
  | .range lo hi => lo ≤ hi
  | .alt a b | .seq a b => ordered a && ordered b
  | .rep lo hi e => hi.all (lo ≤ ·) && ordered e
  | _ => true

def missing (g : Grammar) : List String :=
  (g.flatMap fun p => references p.2).eraseDups.filter fun k => (g.lookup k).isNone

private def supply (g : Grammar) : Grammar :=
  g ++ (missing g).filterMap fun k => (core.lookup k).map (k, ·)

/-- Three layers suffice for the longest dependency path, for example
LWSP → CRLF → CR. The final check still rejects any unbound reference. -/
def withCore (g : Grammar) : Grammar := supply (supply (supply g))

private theorem supply_lookup (h : g.lookup k = some e) : (supply g).lookup k = some e := by
  simp [supply, List.lookup_append, h]

theorem local_first (h : g.lookup k = some e) : (withCore g).lookup k = some e :=
  supply_lookup (supply_lookup (supply_lookup h))

/-- Policy for a closed block. Bare syntax also admits fragments,
prose, reversed bounds and documents consisting only of comments. -/
def Closed (g : Grammar) : Prop :=
  g ≠ [] ∧ (∀ p ∈ g, ordered p.2 = true) ∧ missing g = []

def link (g : Grammar) : Except String Grammar :=
  if g.isEmpty then .error "expected a rule"
  else if g.all (fun p => ordered p.2) then
    match missing g with
    | [] => .ok g
    | k :: _ => .error s!"undefined rule {k}"
  else .error "descending bounds"

theorem link_iff : link g = .ok out ↔ out = g ∧ Closed out := by
  unfold link Closed
  split <;> try split <;> try split
  all_goals simp_all [List.isEmpty_iff, List.all_eq_true] <;> grind

def Compiles (edition : Edition) (source : String) (initial out : Grammar) : Prop :=
  ∃ rules g, Reads edition source rules ∧ Assembles initial rules g ∧
    out = withCore g ∧ Closed out

end Abnf.Source
