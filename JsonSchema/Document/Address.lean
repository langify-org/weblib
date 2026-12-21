import Uri

/-! Core §8.2. A schema index uses absolute resource URIs and decoded
fragment names. URI resolution itself retains escaped fragments. -/
namespace JsonSchema.Draft202012

abbrev Address := String × String
abbrev Resolve := String → String → Option Address

/-- Both a missing fragment and an empty fragment select the resource root.
Only the fragment gets decoded here. The resource keeps its exact spelling. -/
def Identifies (base ref : String) (addr : Address) : Prop :=
  ∃ t, Uri.Resolves base ref t ∧ Uri.Absolute addr.1 ∧
    Uri.split addr.1 = {t with fragment := none} ∧
    ∃ bs, Uri.Percent.Decodes (t.fragment.getD "").toList bs ∧
      addr.2.toUTF8 = bs.toByteArray

/-- A rendered address must retain its components. In particular, a path
starting with two slashes must never silently acquire an authority. -/
def resolveAddress : Resolve := fun base ref => do
  let t ← Uri.resolve base ref
  let resource := {t with fragment := none}
  let uri := resource.render
  if Uri.isAbsolute uri && decide (Uri.split uri = resource) then
    let name ← Uri.Percent.decode (t.fragment.getD "")
    return (uri, name)
  else none

theorem resolveAddress_iff : resolveAddress base ref = some addr ↔ Identifies base ref addr := by
  unfold resolveAddress
  constructor
  · intro h
    obtain ⟨t, found, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · rename_i ok
      obtain ⟨abs, eq⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨_, matchName, out⟩ := Option.bind_eq_some_iff.mp h
      cases out
      exact ⟨t, Uri.resolve_iff.mp found, Uri.isAbsolute_iff.mp abs,
        of_decide_eq_true eq, Uri.Percent.decode_iff.mp matchName⟩
    · cases h
  · rintro ⟨t, found, abs, eq, p⟩
    refine Option.bind_eq_some_iff.mpr ⟨t, Uri.resolve_iff.mpr found, ?_⟩
    have render : ({t with fragment := none} : Uri.Components).render = addr.1 :=
      (congrArg Uri.Components.render eq.symm).trans (Uri.render_split _)
    simp [render, Uri.isAbsolute_iff.mpr abs, eq, Uri.Percent.decode_iff.mpr p]

theorem Identifies.unique (a : Identifies base ref u) (b : Identifies base ref v) : u = v :=
  Option.some.inj ((resolveAddress_iff.mpr a).symm.trans (resolveAddress_iff.mpr b))

end JsonSchema.Draft202012
