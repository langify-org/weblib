import JsonSchema.Document.Outcome

namespace JsonSchema.Draft202012

/-- One schema object can ask about a child or a reference. Which question
comes next may depend on the previous answer, as in if/then/else. -/
inductive Plan (α : Type) where
  | done (value : α)
  | stop (why : Problem)
  | ask (site : Site) (instanceValue : Value) (next : Outcome → Plan α)

namespace Plan

protected def bind (p : Plan α) (f : α → Plan β) : Plan β :=
  match p with
  | .done a => f a
  | .stop e => .stop e
  | .ask site v next => .ask site v fun r => (next r).bind f

instance : Monad Plan where
  pure := .done
  bind := Plan.bind

abbrev Answers := Site → Value → Evaluation

def interpret (answers : Answers) : Plan α → Except Problem α
  | .done value => .ok value
  | .stop e => .error e
  | .ask site v next =>
    match answers site v with
    | .error e => .error e
    | .ok r => interpret answers (next r)

/-- Once every question asked has an answer, learning more cannot change it. -/
theorem stable {a b : Answers}
    (extendsAnswers : ∀ site v r, a site v = .ok r → b site v = .ok r)
    (p : Plan α) (h : interpret a p = .ok result) :
    interpret b p = .ok result := by
  induction p with
  | done => exact h
  | stop => contradiction
  | ask site v next ih =>
    rw [interpret] at h ⊢
    cases eq : a site v with
    | error => rw [eq] at h; contradiction
    | ok r =>
      rw [eq] at h
      rw [extendsAnswers _ _ _ eq]
      exact ih r h

end Plan
end JsonSchema.Draft202012
