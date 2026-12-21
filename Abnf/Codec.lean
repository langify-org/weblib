import Abnf.Codec.Repetition

/-! Derive syntax, a parser and a printer together by interpreting a
grammar in typed codecs. Acyclic references can be unfolded at most
once per rule on a branch. No bound is imposed on input length. -/
namespace Abnf

private def interpret (env : ∀ key, Option (Codec g (.ref key))) :
    (e : Expr) → Option (Codec g e)
  | .empty => some .empty
  | .range lo hi => some (.range lo hi)
  | .ref key => env key
  | .alt a b => return .alt (← interpret env a) (← interpret env b)
  | .seq a b => return .seq (← interpret env a) (← interpret env b)
  | .rep lo hi e => return .repetition lo hi (← interpret env e)

private def expand (g : Grammar) : Nat → (key : String) → Option (Codec g (.ref key))
  | 0, _ => none
  | n+1, key =>
    match found : g.lookup key with
    | none => none
    | some body => (interpret (expand g n) body).map (Codec.ref found)

/-- Missing rules and reachable cycles fail at construction time.
A failed construction says nothing about membership of any word. -/
def codec? (g : Grammar) (rule : String) : Option (Codec g (.ref (canonical rule))) :=
  expand g g.length (canonical rule)

/-- For a concrete grammar the kernel checks expansion once. -/
def codec (g : Grammar) (rule : String) (ok : (codec? g rule).isSome := by decide +kernel) :
    Codec g (.ref (canonical rule)) :=
  (codec? g rule).get ok

end Abnf
