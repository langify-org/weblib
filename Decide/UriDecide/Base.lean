import Uri.Base
import UriDecide.Parse

namespace Uri

def prepare : List String → Option String
  | [] => none
  | raw :: rest =>
    if isUri raw then some (split raw).withoutFragment.render
    else do
      let parent ← prepare rest
      let target ← resolve parent raw
      if target.scheme.isSome then build target.withoutFragment else none

theorem prepare_iff : prepare xs = some base ↔ Basis xs base := by
  induction xs generalizing base with
  | nil =>
    constructor
    · intro h; cases h
    · intro h; cases h
  | cons raw rest ih =>
    rw [prepare]
    split
    · rename_i ok
      have valid := isUri_iff.mp ok
      have p := valid.reference.partition
      constructor
      · rintro eq
        cases eq
        exact .direct p (p.syntax_iff.mp valid)
      · intro h
        cases h with
        | direct d sch => rw [d.split_eq]
        | relative invalid => exact (invalid valid).elim
    · rename_i bad
      have invalid : ¬ Syntax raw := fun h => bad (isUri_iff.mpr h)
      simp only [bind, Option.bind_eq_some_iff, ih, resolve_iff]
      constructor
      · rintro ⟨parent,prior,target,resolved,last⟩
        split at last
        · obtain ⟨layout,rfl⟩ := build_iff.mp last
          exact .relative invalid prior resolved layout (by assumption)
        · contradiction
      · intro h
        cases h with
        | direct d sch => exact (invalid (d.syntax_iff.mpr sch)).elim
        | relative _ prior resolved layout sch =>
          exact ⟨_,prior,_,resolved,by rw [ite_eq_left sch]; exact build_iff.mpr ⟨layout,rfl⟩⟩

def establish (ctx : Context) : Option String := prepare ctx.candidates

theorem establish_iff : establish ctx = some base ↔ Establishes ctx base := prepare_iff

theorem established_absolute (h : establish ctx = some base) : Absolute base :=
  (prepare_iff.mp h).absolute

theorem selected (h : establish ctx = some base) : ∃ raw, FirstBase ctx raw := by
  have b := establish_iff.mp h
  unfold Establishes at b
  cases eq : ctx.candidates with
  | nil => rw [eq] at b; cases b
  | cons x xs => exact ⟨x, Context.first_iff.mp (by rw [eq]; rfl)⟩

def resolveCompat (base ref : String) : Option Components :=
  if isAbsolute base && isReference ref then
    let b := split base
    let r := split ref
    let repeated := r.scheme.map String.toLower == b.scheme.map String.toLower
    some (transform b (if repeated then {r with scheme := none} else r))
  else none

theorem resolveCompat_iff : resolveCompat base ref = some target ↔ Compatible base ref target := by
  simp [resolveCompat, Compatible, isAbsolute_iff, isReference_iff, transform_iff, and_assoc]
  split <;> simp_all

end Uri
