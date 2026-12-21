/-! HTML §13.2.6.3. Current node first. No foreign element qualifies.
The label type is a projection of the stack retaining only the namespace
distinction and the HTML local name relevant to these two operations. -/
namespace Html.Tree

inductive OpenElement where
  | html (name : String)
  | foreign
  deriving Repr, DecidableEq

inductive Implied where
  | normal (exclude : Option String := none)
  | thorough
  deriving Repr, DecidableEq

def Implied.pops (rule : Implied) : OpenElement → Bool
  | .foreign => false
  | .html n =>
    let normal := decide (n ∈ ["dd", "dt", "li", "optgroup", "option", "p", "rb", "rp", "rt", "rtc"])
    match rule with
    | .normal exclude => normal && exclude != some n
    | .thorough => normal || decide (n ∈ ["caption", "colgroup", "tbody", "td", "tfoot", "th", "thead", "tr"])

/-- Exactly the qualifying prefix is removed. -/
def Generated (rule : Implied) (stack rest : List OpenElement) : Prop :=
  ∃ removed, stack = removed ++ rest ∧ (∀ e ∈ removed, rule.pops e) ∧
    (∀ e, rest.head? = some e → rule.pops e = false)

theorem excluded (name : String) :
    (Implied.normal (some name)).pops (.html name) = false := by simp [Implied.pops]

end Html.Tree
