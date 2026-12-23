import JsonRpcServer.Server.Correctness

namespace JsonRpc

/-- Catch at the method boundary so a failed method cannot abort its batch. -/
def Server.isolate (invoke : Handler IO) : Handler BaseIO :=
  fun c => (invoke c).catchExceptions fun _ => pure (.error .internalError)

/-- Run effectful methods. Only the failing call becomes an internal error. -/
def serveIO (invoke : Handler IO) (wire : String) : BaseIO (Option String) :=
  serve (Server.isolate invoke) wire

namespace Semantics

/-- The state token used by Lean's IO model. -/
abbrev World := ST.Internal.Void IO.RealWorld

/-- Sequential execution in Lean's model of IO. An exception keeps the state
reached by that method. Its private diagnostic is never part of the reply. -/
inductive IOTrace (invoke : Handler IO) :
    World → Trace → World → Prop where
  | nil : IOTrace invoke s [] s
  | returned (ok : invoke c s = .ok r u) (tail : IOTrace invoke u t v) :
      IOTrace invoke s ((c, r) :: t) v
  | threw (err : invoke c s = .error e u) (tail : IOTrace invoke u t v) :
      IOTrace invoke s ((c, .error .internalError) :: t) v

theorem IOTrace.append {invoke : Handler IO} (a : IOTrace invoke s t u)
    (b : IOTrace invoke u ts v) : IOTrace invoke s (t ++ ts) v := by
  induction a with
  | nil => exact b
  | returned ok _ ih => exact .returned ok (ih b)
  | threw err _ ih => exact .threw err (ih b)

theorem Runs.io_result {invoke : Handler IO} {x : BaseIO α} {post : Trace → α → Prop}
    (run : Runs (Server.isolate invoke) post x) (s : World) :
    ∃ t, IOTrace invoke s t (x s).state ∧ post t (x s).val := by
  induction run generalizing s with
  | pure ok => exact ⟨[], .nil, ok⟩
  | @call c _ ok =>
    unfold Server.isolate EIO.catchExceptions
    cases h : invoke c s with
    | ok r u => exact ⟨[(c, r)], .returned h .nil, ok _⟩
    | error e u => exact ⟨[(c, .error .internalError)], .threw h .nil, ok _⟩
  | bind _ _ first next =>
    obtain ⟨t, ht, pre⟩ := first s
    obtain ⟨u, hu, result⟩ := next _ _ pre _
    exact ⟨t ++ u, ht.append hu, result⟩

end Semantics

/-- One trace witnesses both the executed IO actions and the protocol exchange. -/
theorem serveIO_correct (invoke : Handler IO) (wire : String) (s : Semantics.World) :
    let out := serveIO invoke wire s
    ∃ t, Semantics.IOTrace invoke s t out.state ∧ Semantics.exchange wire t out.val :=
  (serve_correct (Server.isolate invoke) wire).io_result s

end JsonRpc
