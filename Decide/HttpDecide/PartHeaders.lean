import Http.PartHeaders
import HttpDecide.Part

/-!
# Reading the fields of a MIME body part
RFC 9110 §8.3.3 and RFC 2046 §5.1.1. Read physical lines backwards.
Each run of continuations attaches to the start immediately preceding
it. Fail on a stray continuation or malformed start. No HTTP trimming.
-/

namespace Http.Multipart
open Header

private def start (line : Octets) : Option (Octets × Octets) := do
  let k := line.takeWhile nameByte
  let 58 :: v := line.dropWhile nameByte | none
  guard (!k.isEmpty && v.all bodyByte)
  return (k, v)

private theorem start_iff :
    start line = some (k, v) ↔ Start k v ∧ line = k ++ 58 :: v := by
  constructor
  · unfold start
    split
    · rename_i value found
      simp [guard, Option.bind_eq_some_iff]
      intro ne ok
      rintro rfl rfl
      have eq := List.takeWhile_append_dropWhile (p := nameByte) (l := line)
      rw [found] at eq
      exact ⟨⟨ne, List.all_eq_true.mp List.all_takeWhile, ok⟩, eq.symm⟩
    · simp
  · rintro ⟨h, rfl⟩
    obtain ⟨left, right⟩ := (Stops.cons (p := nameByte) (b := 58)
      (bs := v) (by decide)).split h.2.1
    simp [start, left, right, h.1, guard, Option.bind_eq_some_iff]
    exact h.2.2

private abbrev State := Option (List Octets × List Header)

private def step (line : Octets) (state : State) : State := do
  let (pending, headers) ← state
  if indented line then
    guard (line.all bodyByte)
    return (line :: pending, headers)
  else
    let (name, first) ← start line
    return ([], ⟨name, first, pending⟩ :: headers)

private def collect (ls : List Octets) := ls.foldr step (some ([], []))

private theorem sound (h : collect ls = some (pending, hs)) :
    ls = pending ++ hs.flatMap Header.lines ∧
      (∀ l ∈ pending, Continues l) ∧ (∀ k ∈ hs, k.Valid) := by
  induction ls generalizing pending hs with
  | nil => cases h; simp
  | cons l ls ih =>
    change step l (collect ls) = _ at h
    cases e : collect ls with
    | none => simp [e, step] at h
    | some state =>
      obtain ⟨ps, ks⟩ := state
      obtain ⟨eq, ok, each⟩ := ih e
      by_cases ind : indented l
      · simp [step, e, ind, guard, Option.bind_eq_some_iff] at h
        obtain ⟨valid, rfl, rfl⟩ := h
        exact ⟨by simp [eq], List.forall_mem_cons.mpr ⟨⟨ind, valid⟩, ok⟩, each⟩
      · simp [step, e, ind, Option.bind_eq_some_iff, start_iff] at h
        obtain ⟨_, _, ⟨valid, rfl⟩, rfl, rfl⟩ := h
        exact ⟨by simp [eq, Header.lines], by simp, List.forall_mem_cons.mpr ⟨⟨valid, ok⟩, each⟩⟩

private theorem prepend (lines : ∀ l ∈ ps, Continues l) (tail : collect ls = some ([], hs)) :
    collect (ps ++ ls) = some (ps, hs) := by
  induction ps with
  | nil => exact tail
  | cons l ps ih =>
    obtain ⟨ok, more⟩ := List.forall_mem_cons.mp lines
    change step l (collect (ps ++ ls)) = _
    simp [step, ih more, ok.1, guard, Option.bind_eq_some_iff]
    exact ok.2

private theorem complete (h : Headers ls hs) : collect ls = some ([], hs) := by
  obtain ⟨rfl, ok⟩ := h
  induction hs with
  | nil => rfl
  | cons k ks ih =>
    obtain ⟨valid, tail⟩ := List.forall_mem_cons.mp ok
    change step (k.name ++ 58 :: k.first) (collect (k.continuation ++ ks.flatMap Header.lines)) = _
    have found : start (k.name ++ 58 :: k.first) = some (k.name, k.first) :=
      start_iff.mpr ⟨valid.1, rfl⟩
    simp [step, prepend valid.2 (ih tail), valid.1.not_indented, found]

def readPartHeaders (p : Part) : Option (List Header) := do
  let ([], hs) ← collect p.headerLines | none
  return hs

theorem readPartHeaders_iff : readPartHeaders p = some hs ↔ Headers p.headerLines hs := by
  constructor
  · simp [readPartHeaders, Option.bind_eq_some_iff]
    rintro (_ | ⟨l, ls⟩) heads h eq
    · cases eq
      obtain ⟨same, _, valid⟩ := sound h
      exact ⟨same, valid⟩
    · contradiction
  · intro h
    simp [readPartHeaders, complete h]

/-- Use after separating a MIME part. Returns none when Content-Type
is present (even if malformed) or when the field layout cannot be read. -/
def defaultType (outer : Media) (p : Part) : Option Essence := do
  guard (foldCase outer.type = bytes "multipart")
  let hs ← readPartHeaders p
  guard (hs.all fun h => foldCase h.name != foldCase ContentType.name)
  return if foldCase outer.subtype = bytes "digest" then ⟨bytes "message", bytes "rfc822"⟩
    else ⟨bytes "text", bytes "plain"⟩

theorem defaultType_iff : defaultType m p = some e ↔ DefaultType m p e := by
  simp [defaultType, guard, Option.bind_eq_some_iff, readPartHeaders_iff, DefaultType, SameName,
    eq_comm (a := e)]
  grind

end Http.Multipart
