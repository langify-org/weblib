import Lean.Data.Json

namespace JsonData
open Lean

/-- A member value is a strict subterm of the object that contains it. -/
theorem member_smaller (obj : Std.TreeMap.Raw String Json) (p : String × Json)
    (h : p ∈ obj.toList) : sizeOf p.2 < sizeOf (Json.obj obj) := by
  let entries := fun (t : Std.DTreeMap.Internal.Impl String (fun _ => Json)) =>
    t.foldr (fun k v acc => (k, v) :: acc)
  have sub (t) (acc : List (String × Json)) (mem : p ∈ entries t acc) :
      sizeOf p.2 < sizeOf t ∨ p ∈ acc := by
    induction t generalizing acc with
    | leaf => exact .inr mem
    | inner n k v l r left right =>
      change p ∈ entries l ((k, v) :: entries r acc) at mem
      simp only [Std.DTreeMap.Internal.Impl.inner.sizeOf_spec]
      rcases left _ mem with lt | mem
      · left; omega
      rcases List.mem_cons.mp mem with rfl | mem
      · simp; omega
      rcases right _ mem with lt | mem
      · left; omega
      · exact .inr mem
  rcases obj with ⟨⟨t⟩⟩
  have smaller := sub t [] h
  simp at smaller ⊢
  omega

end JsonData
