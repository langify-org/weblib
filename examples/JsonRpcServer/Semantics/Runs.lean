import JsonRpcServer.Semantics.Trace

namespace JsonRpc.Semantics

variable {F : Type → Type} [Monad F]

/-- A derivation records how a computation uses its handler. Returning a value
emits nothing. Invoking a method must work for every possible result. Sequencing
concatenates traces. The rules do not assume that effects terminate or commute. -/
inductive Runs (invoke : Handler F) : {α : Type} → (Trace → α → Prop) → F α → Prop where
  | pure {post : Trace → α → Prop} (ok : post [] a) : Runs invoke post (pure a)
  | call {post : Trace → Result → Prop} (ok : ∀ r, post [(c, r)] r) :
      Runs invoke post (invoke c)
  | bind {pre : Trace → α → Prop} {post : Trace → β → Prop} {x : F α} {k : α → F β}
      (first : Runs invoke pre x)
      (next : ∀ t a, pre t a → Runs invoke (fun u b => post (t ++ u) b) (k a)) :
      Runs invoke post (x >>= k)

theorem Runs.consequence {invoke : Handler F} {x : F α} {p q : Trace → α → Prop}
    (run : Runs invoke p x) (step : ∀ t v, p t v → q t v) : Runs invoke q x := by
  induction run with
  | pure ok => exact .pure (step _ _ ok)
  | call ok => exact .call fun r => step _ _ (ok r)
  | bind first _ _ ih =>
    exact .bind first fun t a h => ih t a h fun u b ok => step _ _ ok

/-- Interpret the derivation as an actual input-output guarantee for pure methods. -/
theorem Runs.pure_result {invoke : Handler Id} {x : Id α} {post : Trace → α → Prop}
    (run : Runs invoke post x) : ∃ t, (∀ e ∈ t, invoke e.1 = e.2) ∧ post t x := by
  induction run with
  | pure ok => exact ⟨[], by simp, ok⟩
  | @call c _ ok => exact ⟨[(c, invoke c)], by simp, ok _⟩
  | bind _ _ first next =>
    obtain ⟨t, ht, pre⟩ := first
    obtain ⟨u, hu, post⟩ := next _ _ pre
    exact ⟨t ++ u, fun e h => (List.mem_append.mp h).elim (ht e) (hu e), post⟩

end JsonRpc.Semantics
