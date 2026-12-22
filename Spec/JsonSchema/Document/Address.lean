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

/-- Resource addressing through grammatical partitions alone. The resource
must still admit exactly the resolved components after dropping the fragment. -/
theorem Identifies.layout_iff {addr : Address} :
    Identifies base ref addr ↔
      ∃ b r t, Uri.Partition base b ∧ b.scheme.isSome ∧ b.fragment = none ∧
        Uri.Partition ref r ∧ Uri.Transform b r t ∧ t.scheme.isSome ∧
        Uri.Partition addr.1 t.withoutFragment ∧
        ∃ bs, Uri.Percent.Decodes (t.fragment.getD "").toList bs ∧ addr.2.toUTF8 = bs.toByteArray := by
  constructor
  · rintro ⟨t, resolved, abs, split, decoded⟩
    obtain ⟨b, r, hb, hs, hf, hr, ht⟩ := Uri.resolves_layout_iff.mp resolved
    have p : Uri.Partition addr.1 t.withoutFragment :=
      (Uri.split_iff abs.syntax.reference).mp split
    exact ⟨b, r, t, hb, hs, hf, hr, ht, (p.absolute_iff.mp abs).1, p, decoded⟩
  · rintro ⟨b, r, t, hb, hs, hf, hr, ht, scheme, p, decoded⟩
    exact ⟨t, Uri.resolves_layout_iff.mpr ⟨b, r, hb, hs, hf, hr, ht⟩,
      p.absolute_iff.mpr ⟨scheme, rfl⟩, p.split_eq, decoded⟩

end JsonSchema.Draft202012
