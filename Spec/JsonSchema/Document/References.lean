import JsonSchema.Document.Address
import JsonSchema.Document.Syntax
import JsonPointer.Fragment

namespace JsonSchema.Draft202012

structure Site where
  base : String
  doc : Document

def enter (resolve : Resolve) (base : String) (doc : Document) : Option Site := do
  match Entries.string doc.entries "$id" with
  | none => return ⟨base, doc⟩
  | some id =>
    let (uri, fragment) ← resolve base id
    guard fragment.isEmpty
    return ⟨uri, doc⟩

abbrev Index := List (Address × Site)

/-- A schema index uses the same escaped segments as generic JSON pointers. -/
abbrev pointer := JsonPointer.segment

private def descend (addresses : List Address) (suffix : String) : List Address :=
  addresses.map fun (uri, path) => (uri, path ++ suffix)

theorem snd_lt {α β : Type} [SizeOf α] [SizeOf β] (p : α × β) :
    sizeOf p.2 < sizeOf p := by cases p; simp; omega

/-- §8.2. Index schema positions under the retrieval URI and canonical IDs.
Crossing an embedded resource retains its enclosing pointer aliases. -/
def discover (resolve : Resolve) (base : String) (addresses : List Address)
    (doc : Document) : Option Index := do
  let site ← enter resolve base doc
  let paths := if (Entries.string doc.entries "$id").isSome then
      (site.base, "") :: addresses else addresses
  let anchors := ["$anchor", "$dynamicAnchor"].filterMap (Entries.string doc.entries)
  let here := (paths.eraseDups ++ anchors.map (site.base, ·)).map (·, site)
  match doc with
  | .boolean _ => return here
  | .object es =>
    let entries ← es.attach.mapM fun p => do
      let next := descend paths (pointer p.val.1)
      match _h : p.val.2 with
      | .child s => discover resolve site.base next s
      | .series ss =>
        let below ← ss.attach.zipIdx.mapM fun (q, i) =>
          discover resolve site.base (descend next (pointer (toString i))) q.val
        return below.flatten
      | .named fs =>
        let below ← fs.attach.mapM fun q =>
          discover resolve site.base (descend next (pointer q.val.1)) q.val.2
        return below.flatten
      | _ => return []
    return here ++ entries.flatten
termination_by sizeOf doc
decreasing_by
  all_goals
    have parent := List.sizeOf_lt_of_mem p.property
    have sub := snd_lt p.val
    rw [_h] at sub
    first
    | (simp at *; omega)
    | (have := List.sizeOf_lt_of_mem q.property; try have := snd_lt q.val
       simp at *; omega)

/-- No address may designate two different locations. -/
def Index.Unambiguous (index : Index) := (index.map Prod.fst).Nodup

def dynamic (index : Index) (name : String) (uri : String) : Option Site := do
  let site ← index.lookup (uri, name)
  guard (Entries.string site.doc.entries "$dynamicAnchor" == some name)
  return site

/-- §8.2.3.2. Rebinding requires a dynamic anchor at the static target.
Dynamic scope is ordered from the outermost resource to the innermost. -/
def target (resolve : Resolve) (index : Index) (scope : List String)
    (base ref : String) (isDynamic : Bool) : Option Site := do
  let (uri, name) ← resolve base ref
  let initial ← index.lookup (uri, name)
  if isDynamic && (dynamic index name uri).isSome then
    return (scope.findSome? (dynamic index name)).getD initial
  return initial

theorem static_target :
    target resolve index scope base ref false = (resolve base ref).bind (fun a => index.lookup a) := by
  unfold target
  cases resolve base ref with
  | none => rfl
  | some a => cases a; simp

/-- Static resolution with the RFC 3986 model and one decoding pass. -/
theorem static_target_iff :
    target resolveAddress index scope base ref false = some site ↔
      ∃ addr, Identifies base ref addr ∧ index.lookup addr = some site := by
  rw [static_target, Option.bind_eq_some_iff]
  simp only [resolveAddress_iff]

/-- A fragment spelling of a pointer identifies exactly its address.
No conditions on the characters in the keys are needed. -/
theorem Identifies.pointer (abs : Uri.Absolute base) (p : JsonPointer.Fragment payload path) :
    Identifies base ("#" ++ payload) (base, JsonPointer.encode path) := by
  refine ⟨_, Uri.Resolves.fragment abs p.1, abs, ?_, p.2⟩
  exact Uri.Components.ext rfl rfl rfl rfl (Uri.no_fragment abs.no_hash)

/-- A pointer address from a fragment-only reference agrees with decoding
the original payload, even for noncanonical percent escapes. -/
theorem resolveAddress_pointer_iff (abs : Uri.Absolute base) (frag : Uri.Fragment payload) :
    resolveAddress base ("#" ++ payload) = some (base, JsonPointer.encode path) ↔
      JsonPointer.decodeFragment payload = some path := by
  rw [resolveAddress_iff, JsonPointer.decodeFragment_iff]
  constructor
  · rintro ⟨t, resolved, _, _, decoded⟩
    have eq := resolved.unique (Uri.Resolves.fragment abs frag)
    subst t
    exact ⟨frag, decoded⟩
  · exact Identifies.pointer abs

/-- For every path and absolute base, a generated fragment and a direct
index lookup agree, including on missing entries, for any dynamic scope. -/
theorem static_pointer (abs : Uri.Absolute base) (path : List String) :
    target resolveAddress index scope base ("#" ++ JsonPointer.fragment path) false =
      index.lookup (base, JsonPointer.encode path) := by
  have p := JsonPointer.decodeFragment_iff.mp (JsonPointer.fragment_roundtrip path)
  rw [static_target, (resolveAddress_pointer_iff abs p.1).mpr (JsonPointer.fragment_roundtrip path)]
  rfl

theorem outermost (uriOk : resolve base ref = some (uri, name))
    (start : dynamic index name uri = some initial)
    (outer : dynamic index name first = some chosen) :
    target resolve index (first :: rest) base ref true = some chosen := by
  have found : index.lookup (uri, name) = some initial := by
    unfold dynamic at start
    cases h : index.lookup (uri, name) with
    | none => simp [h] at start
    | some s =>
      simp [h, guard] at start
      split at start
      · cases start; rfl
      · contradiction
  simp [target, uriOk, found, start, List.findSome?_cons, outer]

end JsonSchema.Draft202012
