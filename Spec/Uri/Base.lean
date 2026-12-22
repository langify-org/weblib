import Uri.Resolution

/-! RFC 3986 §§4.4–5.2.2. The context supplies values, never the
mechanism for extracting them from a particular document format. -/
namespace Uri

/-- Sources in §5.1. The retrieval history is chronological. -/
structure Context where
  embedded : Option String := none
  enclosing : Option String := none
  retrievals : List String := []
  fallback : Option String := none
  deriving Repr

def Context.candidates (ctx : Context) : List String :=
  [ctx.embedded, ctx.enclosing, ctx.retrievals.getLast?, ctx.fallback].filterMap id

inductive FirstBase (ctx : Context) : String → Prop where
  | embedded : ctx.embedded = some s → FirstBase ctx s
  | enclosing : ctx.embedded = none → ctx.enclosing = some s → FirstBase ctx s
  | retrieval : ctx.embedded = none → ctx.enclosing = none →
      ctx.retrievals.getLast? = some s → FirstBase ctx s
  | fallback : ctx.embedded = none → ctx.enclosing = none →
      ctx.retrievals.getLast? = none → ctx.fallback = some s → FirstBase ctx s

theorem Context.first_iff {ctx : Context} : ctx.candidates.head? = some s ↔ FirstBase ctx s := by
  constructor
  · unfold candidates
    cases e : ctx.embedded with
    | some x => intro h; cases h; exact .embedded e
    | none =>
      cases f : ctx.enclosing with
      | some x => intro h; cases h; exact .enclosing e f
      | none =>
        cases g : ctx.retrievals.getLast? with
        | some x => intro h; cases h; exact .retrieval e f g
        | none =>
          cases h : ctx.fallback with
          | some x => intro eq; cases eq; exact .fallback e f g h
          | none => intro h; cases h
  · intro h
    cases h <;> simp_all [candidates]

def Components.withoutFragment (c : Components) := {c with fragment := none}

/-- A relative embedded base uses the next outer base. A supplied but
invalid inner base is an error. Never silently reinterpret an ambiguous
recomposition as a different authority. -/
inductive Basis : List String → String → Prop where
  | direct : Partition raw c → c.scheme.isSome →
      Basis (raw :: rest) c.withoutFragment.render
  | relative : ¬ Syntax raw → Basis rest parent → Resolves parent raw target →
      Layout target.withoutFragment → target.scheme.isSome →
      Basis (raw :: rest) target.withoutFragment.render

def Establishes (ctx : Context) (base : String) : Prop :=
  Basis ctx.candidates base

theorem Basis.absolute (h : Basis xs base) : Absolute base := by
  cases h with
  | direct p sch =>
    exact Layout.absolute_layout.mpr ⟨_,⟨p.1.withoutFragment,rfl⟩,sch,rfl⟩
  | relative _ _ _ layout sch =>
    exact Layout.absolute_layout.mpr ⟨_,⟨layout,rfl⟩,sch,rfl⟩

/-- Optional §5.2.2 compatibility behavior. Scheme names compare
case-insensitively. The strict operation remains the default. -/
def Compatible (base ref : String) (target : Components) : Prop :=
  Absolute base ∧ Reference ref ∧
    let b := split base
    let r := split ref
    if r.scheme.map String.toLower = b.scheme.map String.toLower
    then Transform b {r with scheme := none} target
    else Transform b r target

/-- §5.2.2. Non-strict resolution folds ASCII case when matching a
repeated scheme against the base URI's scheme. -/
theorem compatible_scheme_case :
    Compatible "x://a/b/c?q" "X:g" {scheme := some "x", authority := some "a", path := "/b/g"} := by
  refine ⟨isAbsolute_iff.mp (by decide +kernel), isReference_iff.mp (by decide +kernel), ?_⟩
  dsimp only
  rw [ite_eq_left (by decide +kernel)]
  exact transform_iff.mp (by decide +kernel)

end Uri
