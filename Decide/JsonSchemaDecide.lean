import JsonSchema.Document
import JsonTextDecide
import JsonSchemaDecide.Compile
import JsonSchemaDecide.Correctness
import JsonSchemaDecide.Value

namespace JsonSchema.Draft202012

def decideText (rules : Syntax) (env : Environment) (uri schema input : String) (n : Nat) :
    Option Outcome :=
  checkText JsonText.parse rules env uri schema input n

theorem decideText_iff {rules : Syntax} {env : Environment} {uri schema input : String} {r : Outcome} :
    (∃ n, decideText rules env uri schema input n = some r) ↔
      Judgment rules env uri schema input r :=
  (judgment_iff JsonText.parse_exact).symm

end JsonSchema.Draft202012
