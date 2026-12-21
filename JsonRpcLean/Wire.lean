import JsonRpcLean.Specification

/-!
A number in Lean is an integer times 10^(-scale). Writing the two components
directly avoids rounding, very long runs of zeroes and the `0.e-90` produced
by Lean 4.35 for `0e-100`. Use Lean's string escaping for both keys and values.
-/
namespace JsonRpc.Wire
open Lean

def number (n : JsonNumber) : String :=
  if n.exponent = 0 then toString n.mantissa
  else s!"{n.mantissa}e-{n.exponent}"

/-- A member value is a strict subterm of the object that contains it. -/
private theorem member_smaller (obj : Std.TreeMap.Raw String Json) (p : String × Json)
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

/-- Encode containers in the order of Lean's array and object iterators. -/
def render : Json → String
  | .null => "null"
  | .bool b => toString b
  | .num n => number n
  | .str s => Json.renderString s
  | .arr xs =>
    "[" ++ String.intercalate "," (xs.toList.attach.map (fun x => render x.val)) ++ "]"
  | .obj kv =>
    let fields := kv.toList.attach.map fun p =>
      Json.renderString p.val.1 ++ ":" ++ render p.val.2
    "{" ++ String.intercalate "," fields ++ "}"
termination_by j => sizeOf j
decreasing_by
  · simp; have := Array.sizeOf_lt_of_mem (Array.mem_toList_iff.mp x.property); omega
  · exact member_smaller _ _ p.property

theorem render_correct (j : Json) : Spec.Printed j (render j) := by
  rw [render.eq_def]
  cases j with
  | null => exact .null
  | bool b => cases b <;> constructor
  | num n =>
    rcases n with ⟨m, _ | e⟩
    · exact .int m
    · exact .decimal m e
  | str s => exact .str s
  | arr xs =>
    simp only [List.attach_map_val]
    exact .arr xs render fun x _ => render_correct x
  | obj kv =>
    simp only [List.attach_map_val (f := fun p : String × Json => Json.renderString p.1 ++ ":" ++ render p.2)]
    exact .obj kv render fun p _ => render_correct p.2
termination_by sizeOf j
decreasing_by
  · simp; have := Array.sizeOf_lt_of_mem ‹x ∈ xs›; omega
  · exact member_smaller _ _ ‹p ∈ kv.toList›

end JsonRpc.Wire
