import Html.Reference

/-! A kernel-checked certificate for the generated table. Sortedness
reduces the number of comparisons needed for unique keys to n - 1. -/
namespace Html.Entities
open Reference

def check : List Entry → Bool
  | [] => true
  | e :: es =>
    e.1.toList.head?.any Char.isAlphanum && e.1.toList.dropLast.all Char.isAlphanum &&
    (es.head?.all fun f => decide (e.1 < f.1)) && check es

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem checked : check table = true := by decide +kernel

end Html.Entities
