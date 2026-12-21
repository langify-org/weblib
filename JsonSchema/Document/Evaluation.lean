import JsonSchema.Document.Plan

namespace JsonSchema.Draft202012

abbrev Visit := Document → Value → Plan Outcome

private def bound (es : Entries) (key : String) : Option Nat := do
  let .num n ← es.data key | none
  return n.num.toNat

/-- §10.3.1. The count for contains includes every matching position. -/
def arrayRules (visit : Visit) (es : Entries) (xs : List Value) : Plan Outcome := do
  let initial := es.series "prefixItems"
  let indexed ← (xs.zip initial).zipIdx.mapM fun ((v, s), i) => do
    return Outcome.atChild (.item i) (← visit s v)
  let remaining ← match es.child "items" with
    | none => pure []
    | some s => (xs.zipIdx.drop initial.length).mapM fun (v, i) => do
      return Outcome.atChild (.item i) (← visit s v)
  let matchesAll ← match es.child "contains" with
    | none => pure (.valid [] : Outcome)
    | some s => do
      let rs ← xs.zipIdx.mapM fun (v, i) => do
        return Outcome.atChild (.item i) (← visit s v)
      let lo := (bound es "minContains").getD 1
      let hi := bound es "maxContains"
      pure (Outcome.combine (fun n => lo ≤ n && hi.all (n ≤ ·)) rs)
  return Outcome.all (matchesAll :: indexed ++ remaining)

/-- §10.3.2. All matching patterns apply. Additional properties depend only
on the two adjacent declarations, even when a matched subschema fails. -/
def objectRules (visit : Visit) (search : String → String → Bool)
    (es : Entries) (fs : Fields) : Plan Outcome := do
  let props := es.named "properties"
  let patterns := es.named "patternProperties"
  let fields ← fs.mapM fun (name, v) => do
    let named := (props.lookup name).toList
    let matched := patterns.filterMap fun (pat, s) => if search pat name then some s else none
    let declared := named ++ matched
    let applicable := if declared.isEmpty then (es.child "additionalProperties").toList
      else declared
    let ok ← match es.child "propertyNames" with
      | none => pure true
      | some s => do pure (← visit s (.str name)).success
    let rs ← applicable.mapM fun s => do
      return Outcome.atChild (.property name) (← visit s v)
    return Outcome.all (.assertion ok :: rs)
  let deps ← (es.named "dependentSchemas").mapM fun (name, s) =>
    if (fs.lookup name).isSome then visit s (.obj fs) else pure (.valid [])
  return Outcome.all (fields ++ deps)

/-- §§10.2.1–2. An absent if suppresses both branches. A successful if also
contributes coverage. Neither not nor a failed if propagates annotations. -/
def branches (visit : Visit) (es : Entries) (v : Value) : Plan Outcome := do
  let apply := fun s => visit s v
  let mut results := []
  for (name, combine) in [("allOf", Outcome.all), ("anyOf", Outcome.any), ("oneOf", Outcome.one)] do
    if let some (.series ss) := es.lookup name then
      results := combine (← ss.mapM apply) :: results
  if let some s := es.child "not" then
    results := .assertion (!(← apply s).success) :: results
  if let some s := es.child "if" then
    let condition ← apply s
    if condition.success then results := condition :: results
    if let some branch := es.child (if condition.success then "then" else "else") then
      results := (← apply branch) :: results
  return Outcome.all results

/-- §11. In-place applicators, including references, contribute to this set.
Child positions belonging to a different instance are never tested here. -/
def unevaluated (visit : Visit) (es : Entries) (v : Value) (base : Outcome) : Plan Outcome := do
  let (s, children) : Document × List (Location × Value) ← match v with
    | .obj fs => do
      let some s := es.child "unevaluatedProperties" | return base
      pure (s, fs.map fun (k, x) => (.property k, x))
    | .arr xs => do
      let some s := es.child "unevaluatedItems" | return base
      pure (s, xs.zipIdx.map fun (x, i) => (.item i, x))
    | _ => return base
  let todo := children.filter fun (loc, _) => !base.coverage.contains loc
  let rs ← todo.mapM fun (loc, x) => do
    return Outcome.atChild loc (← visit s x)
  return Outcome.all (base :: rs)

/-- One layer. Missing references cannot be masked by a successful disjunction. -/
def step (env : Environment) (visit : Visit) (follow : String → Bool → Plan Outcome)
    (es : Entries) (v : Value) : Plan Outcome := do
  let rules ← es.mapM fun (key, entry) => do
    match key, entry with
    | _, .check s => return Outcome.assertion (env.test s v)
    | _, .format name =>
      match env.format name v with
      | some b => return .assertion b
      | none => .stop (.unknownFormat name)
    | "$ref", .data (.str ref) => follow ref false
    | "$dynamicRef", .data (.str ref) => follow ref true
    | "pattern", .data (.str pat) =>
      match v with
      | .str x => return .assertion (env.search pat x)
      | _ => return .valid []
    | _, _ => return .valid []
  let applied ← branches visit es v
  let children ← match v with
    | .obj fs => objectRules visit env.search es fs
    | .arr xs => arrayRules visit es xs
    | _ => pure (.valid [])
  let base := Outcome.all (applied :: children :: rules)
  if base.success then unevaluated visit es v base else return .invalid

def plan (env : Environment) (index : Index) (scope : List String)
    (site : Site) (v : Value) : Plan Outcome :=
  match site.doc with
  | .boolean b => .done (.assertion b)
  | .object es =>
    let visit : Visit := fun s x =>
      match enter env.resolve site.base s with
      | none => .stop .invalidId
      | some child => .ask child x .done
    let follow := fun ref dynamicRef =>
      match target env.resolve index (scope ++ [site.base]) site.base ref dynamicRef with
      | none => Plan.stop (.unresolved ref)
      | some dest => Plan.ask dest v Plan.done
    step env visit follow es v

/-- The bound measures nested schema applications. A recursive reference
may be productive when it descends into an instance. -/
def evaluate (env : Environment) (index : Index) (scope : List String)
    (site : Site) (v : Value) : Nat → Evaluation
  | 0 => .error .depth
  | n + 1 =>
    let answers := fun child x => evaluate env index (scope ++ [site.base]) child x n
    Plan.interpret answers (plan env index scope site v)

theorem evaluate_stable (le : n ≤ m)
    (h : evaluate env index scope site v n = .ok r) :
    evaluate env index scope site v m = .ok r := by
  induction n generalizing scope site v m r with
  | zero => contradiction
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [evaluate] at h ⊢
      exact Plan.stable (fun _ _ _ p => ih (by omega) p) _ h

def prepare (env : Environment) (uri : String) (d : Document) :
    Except Problem (Site × Index) := do
  let some root := enter env.resolve uri d | throw .invalidId
  let some localIndex := discover env.resolve uri [(uri, "")] d | throw .invalidId
  let index := localIndex ++ env.external
  if ¬ (index.map Prod.fst).Nodup then throw .collision
  return (root, index)

def run (env : Environment) (uri : String) (d : Document) (v : Value) (n : Nat) :
    Evaluation := do
  let (root, index) ← prepare env uri d
  evaluate env index [] root v n

theorem run_stable (le : n ≤ m) (h : run env uri d v n = .ok r) :
    run env uri d v m = .ok r := by
  unfold run at *
  cases hq : prepare env uri d with
  | error => rw [hq] at h; contradiction
  | ok pair =>
    cases pair
    rw [hq] at h
    exact evaluate_stable le h

end JsonSchema.Draft202012
