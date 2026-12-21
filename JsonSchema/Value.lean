import Init.Data.Rat

namespace JsonSchema

/-- Core §4.2. Values for validation. Numbers are exact rationals. An object's
members are listed once each in key order by the JSON adapter. Array order matters. -/
inductive Value where
  | null
  | boolean (b : Bool)
  | num (n : Rat)
  | str (s : String)
  | arr (xs : List Value)
  | obj (fields : List (String × Value))

namespace Value

-- Decidable equality for nested lists, recursing on a strict subvalue.
private def listEq {α : Type} (xs ys : List α)
    (eq : ∀ x ∈ xs, ∀ y, Decidable (x = y)) : Decidable (xs = ys) :=
  match xs, ys with
  | [], [] => isTrue rfl
  | [], _::_ | _::_, [] => isFalse (by simp)
  | x::xs, y::ys =>
    letI := eq x List.mem_cons_self y
    letI := listEq xs ys (fun z h => eq z (List.mem_cons_of_mem x h))
    decidable_of_iff (x = y ∧ xs = ys) (by simp)

private def valEq (x y : Value) : Decidable (x = y) := by
  cases x <;> cases y
  all_goals try { apply isFalse; intro h; solve | cases h }
  · exact isTrue rfl
  · rw [Value.boolean.injEq]; infer_instance
  · rw [Value.num.injEq]; infer_instance
  · rw [Value.str.injEq]; infer_instance
  · rename_i xs ys
    exact @decidable_of_iff _ (xs = ys) (by simp) (listEq xs ys fun a _ b => valEq a b)
  · rename_i xs ys
    refine @decidable_of_iff _ (xs = ys) (by simp) (listEq xs ys ?_)
    rintro ⟨k,a⟩ h ⟨l,b⟩
    letI := valEq a b
    rw [Prod.mk.injEq]; infer_instance
termination_by sizeOf x
decreasing_by
  all_goals first | decreasing_tactic | (have := List.sizeOf_lt_of_mem h; simp at *; omega)

instance : DecidableEq Value := valEq

end Value
end JsonSchema
