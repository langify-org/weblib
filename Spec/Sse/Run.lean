/-! One input may produce no output, one output, or multiple outputs.
Separate the transition relation from the implementation's accumulator. -/
namespace Sse

inductive Runs (step : σ → α → σ → List β → Prop) : σ → List α → σ → List β → Prop where
  | nil : Runs step s [] s []
  | cons : step s a t xs → Runs step t as u ys → Runs step s (a :: as) u (xs ++ ys)

theorem Runs.append (h : Runs step s as t xs) (k : Runs step t bs u ys) :
    Runs step s (as ++ bs) u (xs ++ ys) := by
  induction h with
  | nil => exact k
  | cons one _ ih =>
    rw [List.cons_append,List.append_assoc]
    exact .cons one (ih k)

end Sse
