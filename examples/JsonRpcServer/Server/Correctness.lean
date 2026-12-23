import JsonRpcDecide.Codec.Correctness
import JsonRpcServer.Server.Dispatch
import JsonRpcServer.Semantics.Runs

namespace JsonRpc
open Lean Semantics

variable {F : Type → Type} [Monad F] (invoke : Handler F)

namespace Server

theorem reports_result (r : Result) : reports r (.ofResult r) := by
  rcases r with (_ | _ | _ | ⟨_, _⟩ | ⟨_, _⟩) | _
  all_goals first | rfl | exact ⟨rfl, by decide, rfl⟩

theorem evaluate_correct (c : Call) :
    Runs invoke (Evaluation c) (evaluate invoke c) := by
  unfold evaluate
  split
  next h => exact .pure (.reserved h ⟨rfl, by decide, rfl⟩)
  next h =>
    have ordinary : c.method.startsWith "rpc." = false := by simpa using h
    refine .bind (pre := fun t r => t = [(c, r)]) (.call fun _ => rfl) ?_
    rintro _ r rfl
    exact .pure (.invoked ordinary (reports_result r))

private theorem invalid_request :
    diagnostic (-32600) (unidentified .invalidRequest) :=
  ⟨.failure .invalidRequest, ⟨rfl, by decide, rfl⟩, Response.encode_correct _⟩

theorem process_correct (j : Json) :
    Runs invoke (Item j) (process invoke j) := by
  unfold process
  cases h : Request.decode j with
  | none =>
    exact .pure (.invalid ((Request.decode_none_iff j).mp h) invalid_request)
  | some m =>
    have input := (Request.decode_correct j m).mp h
    cases m with
    | withId rid c =>
      exact .bind (evaluate_correct invoke c) fun t o ev =>
        .pure (by simpa [respond] using Item.request input ev (Response.encode_correct ⟨rid, o⟩))
    | notification c =>
      have run : Runs invoke (fun t (_ : Unit) => ∃ o, Evaluation c t o)
          (handle invoke (.notification c)) := by
        refine .bind (evaluate_correct invoke c) ?_
        intro t o ev
        exact .pure ⟨o, by simpa using ev⟩
      refine .bind run ?_
      rintro t _ ⟨o, ev⟩
      exact .pure (by simpa [respond] using Item.notification input ev)

theorem collect_correct (js acc : List Json) :
    Runs invoke (fun t out => ∃ vs, Batch js t vs ∧ out = acc.reverse ++ vs)
      (collect invoke js acc) := by
  induction js generalizing acc with
  | nil => exact .pure ⟨[], .nil, by simp⟩
  | cons j js ih =>
    rw [collect]
    refine .bind (process_correct invoke j) ?_
    intro t out head
    apply (ih _).consequence
    rintro ts _ ⟨vs, tail, rfl⟩
    exact ⟨_, .cons head tail, by cases out <;> simp⟩

theorem batch_correct (xs : Array Json) :
    Runs invoke (document (.arr xs)) (batch invoke xs.toList) := by
  rcases xs with ⟨xs⟩
  cases xs with
  | nil => exact .pure ⟨rfl, _, rfl, invalid_request⟩
  | cons j js =>
    refine .bind (collect_correct invoke (j :: js) []) ?_
    rintro t out ⟨vs, items, eq⟩
    subst out
    exact .pure ⟨vs, by simpa using items, by cases vs <;> rfl⟩

end Server

theorem dispatch_correct (j : Json) :
    Runs invoke (document j) (dispatch invoke j) := by
  cases j
  all_goals first | exact Server.batch_correct invoke _ | exact Server.process_correct invoke _

/-- Every handler result leads to an exchange described by the server specification.
See `serveIO_correct` for the corresponding theorem about concrete IO states. -/
theorem serve_correct (wire : String) :
    Runs invoke (exchange wire) (serve invoke wire) := by
  unfold serve
  cases h : Json.parse wire with
  | error _ =>
    apply Runs.pure
    refine ⟨_, .some (Wire.render_correct _), ?_⟩
    rw [h]
    exact ⟨rfl, _, rfl, .failure .parseError, ⟨rfl, by decide, rfl⟩, Response.encode_correct _⟩
  | ok j =>
    refine .bind (dispatch_correct invoke j) ?_
    intro t payload ok
    apply Runs.pure
    refine ⟨payload, ?_, ?_⟩
    · cases payload with
      | none => exact .none
      | some v => exact .some (Wire.render_correct v)
    · simpa [h] using ok

end JsonRpc
