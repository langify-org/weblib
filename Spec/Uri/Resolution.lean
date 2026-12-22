import Uri.Partition
import Uri.Authority
import Uri.Grammar
import Uri.Components
import Uri.Path
import Uri.Percent

/-! RFC 3986 §5. Strict reference resolution. The caller supplies an
absolute base with no fragment. No scheme-specific rewriting, host lookup,
case normalization or fragment interpretation occurs here. -/
namespace Uri

/-- §5.2.2. Which components are inherited? A definition by observation
for each component of the target, including the raw fragment. -/
structure Transform (base ref target : Components) : Prop where
  scheme : target.scheme = ref.scheme.or base.scheme
  authority : target.authority =
    if ref.scheme.isSome then ref.authority else ref.authority.or base.authority
  path : target.path =
    if ref.scheme.isSome || ref.authority.isSome then Path.removeDots ref.path
    else if ref.path.isEmpty then base.path
    else if ref.path.toList.head? == some '/' then Path.removeDots ref.path
    else Path.removeDots (Path.merge base.authority.isSome base.path ref.path)
  query : target.query =
    if ref.scheme.isNone && ref.authority.isNone && ref.path.isEmpty
    then ref.query.or base.query else ref.query
  fragment : target.fragment = ref.fragment

/-- The reference algorithm, branching on the components of the reference. -/
def transform (base ref : Components) : Components :=
  if ref.scheme.isSome then
    {ref with path := Path.removeDots ref.path}
  else if ref.authority.isSome then
    {ref with scheme := base.scheme, path := Path.removeDots ref.path}
  else if ref.path.isEmpty then
    {base with query := ref.query.or base.query, fragment := ref.fragment}
  else
    let path := if ref.path.toList.head? == some '/' then ref.path
      else Path.merge base.authority.isSome base.path ref.path
    {base with path := Path.removeDots path, query := ref.query, fragment := ref.fragment}

theorem transform_iff : transform base ref = target ↔ Transform base ref target := by
  have ok : Transform base ref (transform base ref) := by
    cases ref with
    | mk scheme authority path query fragment =>
      cases scheme <;> cases authority <;> constructor <;> simp [transform, Option.or]
      all_goals split <;> simp_all <;> split <;> rfl
  constructor
  · rintro rfl
    exact ok
  · intro h
    have a := ok.scheme.trans h.scheme.symm
    have b := ok.authority.trans h.authority.symm
    have c := ok.path.trans h.path.symm
    have d := ok.query.trans h.query.symm
    have e := ok.fragment.trans h.fragment.symm
    exact Components.ext a b c d e

theorem Transform.unique (a : Transform base ref t) (b : Transform base ref u) : t = u :=
  (transform_iff.mpr a).symm.trans (transform_iff.mpr b)

theorem Transform.normal (h : Transform base ref target) (p : Path.Normal base.path) :
    Path.Normal target.path := by
  rw [h.path]
  repeat' split
  all_goals first | exact p | exact Path.normal _

/-- A target must arise from grammatical inputs using the strict rules. -/
def Resolves (base ref : String) (target : Components) : Prop :=
  Absolute base ∧ Reference ref ∧ Transform (split base) (split ref) target

def resolve (base ref : String) : Option Components :=
  if isAbsolute base && isReference ref then some (transform (split base) (split ref))
  else none

theorem resolve_iff : resolve base ref = some target ↔ Resolves base ref target := by
  simp [resolve, Resolves, isAbsolute_iff, isReference_iff, transform_iff, and_assoc]

/-- A characterization using only component grammars and §5.2.2.
Neither the splitting procedure nor a choice of derivation is needed. -/
theorem resolves_layout_iff : Resolves base ref target ↔
    ∃ b r, Partition base b ∧ b.scheme.isSome ∧ b.fragment = none ∧
      Partition ref r ∧ Transform b r target := by
  constructor
  · rintro ⟨baseOk,refOk,h⟩
    have b := baseOk.syntax.reference.partition
    obtain ⟨sch,frag⟩ := b.absolute_iff.mp baseOk
    exact ⟨_,_,b,sch,frag,refOk.partition,h⟩
  · rintro ⟨b,r,hb,sch,frag,hr,t⟩
    exact ⟨hb.absolute_iff.mpr ⟨sch,frag⟩,hr.reference,by rw [hb.split_eq,hr.split_eq]; exact t⟩

theorem Resolves.unique (a : Resolves base ref t) (b : Resolves base ref u) : t = u :=
  a.2.2.unique b.2.2

/-- A fragment-only reference preserves every component of the base. -/
theorem Resolves.fragment (b : Absolute base) (h : Fragment payload) :
    Resolves base ("#" ++ payload) {split base with fragment := some payload} := by
  refine ⟨b, h.reference, ?_⟩
  rw [split_fragment]
  constructor <;> rfl

/-- §5.2.2 & §5.2.4. Cancelling the initial segment of a rootless path
retains the following slash rather than stripping it. -/
theorem resolves_rootless_dot :
    Resolves "x://a/b/c?q" "x:a/../b" {scheme := some "x", path := "/b"} :=
  resolve_iff.mp (by decide +kernel)

end Uri
