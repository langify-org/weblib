import Uri.Comparison
import UriDecide.Normalization

namespace Uri

def exactText (x y : String) := x == y

theorem exactText_iff : exactText x y ↔ SameText x y := by
  simp only [exactText, SameText, beq_iff_eq]
  exact ⟨congrArg String.toList, fun h => by simpa using congrArg String.ofList h⟩

def comparisonKey : Method → Components → Option Components
  | .exact => some
  | .syntaxOnly => key generic
  | .scheme rules | .protocol rules _ => key rules

theorem comparisonKey_iff : comparisonKey m c = some k ↔ ComparisonKey m c k := by
  cases m <;> simp [comparisonKey, ComparisonKey, key_iff]

def aliasOf (m : Method) (x y : Components) : Bool :=
  match m with
  | .protocol _ e =>
    x.scheme == y.scheme && x.fragment == y.fragment &&
    e.observed x.withoutFragment y.withoutFragment &&
    e.licensed x.withoutFragment y.withoutFragment
  | _ => false

theorem aliasOf_iff : aliasOf m x y ↔ Alias m x y := by
  cases m <;> simp [aliasOf, Alias, and_assoc]

def compareTargets (p : Purpose) (m : Method) (x y : Components) : Option Bool := do
  let a ← comparisonKey m (p.view x)
  let b ← comparisonKey m (p.view y)
  return a == b || aliasOf m a b

theorem compareTargets_iff : compareTargets p m x y = some answer ↔ Compares p m x y answer := by
  simp only [compareTargets, bind, Option.bind_eq_some_iff, comparisonKey_iff, Compares]
  apply exists_congr; intro a
  apply and_congr_right; intro _
  apply exists_congr; intro b
  apply and_congr_right; intro _
  cases answer <;> simp [aliasOf_iff, ← Bool.not_eq_true]

def compareRefs (p : Purpose) (m : Method) (x y : RelativeTo) : Option Bool := do
  compareTargets p m (← resolve x.base x.ref) (← resolve y.base y.ref)

theorem compareRefs_iff : compareRefs p m x y = some answer ↔ ComparesRefs p m x y answer := by
  simp only [compareRefs, ComparesRefs, bind, Option.bind_eq_some_iff,
    resolve_iff, compareTargets_iff]

def retrieval (base ref : String) : Option (Option Components) := do
  let c ← resolve base ref
  return if c.withoutFragment = (split base).withoutFragment then none else some c.withoutFragment

theorem retrieval_iff : retrieval base ref = some out ↔ Retrieval base ref out := by
  simp only [retrieval, bind, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨_,ok,h⟩
    split at h <;> cases h
    · exact .localRef ⟨_,resolve_iff.mp ok,by assumption⟩
    · exact .remote (resolve_iff.mp ok) (by assumption)
  · intro h
    cases h with
    | localRef same =>
      obtain ⟨_,ok,eq⟩ := same
      exact ⟨_,resolve_iff.mpr ok,by rw [ite_eq_left eq]; rfl⟩
    | remote ok ne => exact ⟨_,resolve_iff.mpr ok,by rw [ite_eq_right ne]; rfl⟩

theorem same_document_iff : retrieval base ref = some none ↔ SameDocument base ref := by
  rw [retrieval_iff]
  exact ⟨fun h => by cases h; assumption, .localRef⟩

end Uri
