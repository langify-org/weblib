import Http.Part
import HttpDecide.Multipart

/-!
# Separating part headers from binary payloads
RFC 9110 §8.3.3 and RFC 2046 §5.1.1. No Unicode decoding, header
unfolding or content transfer decoding. An empty header section is
legal. The header lines still require their own MIME interpretation.
-/

namespace Http.Multipart.Part

private def readPayload (rest : List Octets) : Option Octets :=
  if rest.isEmpty then none else some (List.intercalate crlf rest)

private theorem payload_correct (lines : Lines s (hs ++ [] :: rest)) :
    Payload (readPayload rest) rest := by
  unfold readPayload
  split
  · exact List.isEmpty_iff.mp (by assumption)
  · apply Lines.reassemble (by simpa using (by assumption : ¬ rest.isEmpty = true))
    intro l m
    exact lines.each l (by simp [m])

private def assemble (hs : List Octets) : List Octets → Option Part
  | [] :: rest =>
    if hs.all (fun l => l.all (· < 128)) then some ⟨hs, readPayload rest⟩ else none
  | _ => none

/-- Return physical header lines and an optional payload. The separator
is consumed exactly once. Subsequent empty lines belong to the data. -/
def parse (raw : Octets) : Option Part := do
  let ls := splitLines raw
  let hs := ls.takeWhile (fun l => !l.isEmpty)
  assemble hs (ls.dropWhile (fun l => !l.isEmpty))

theorem parse_iff : parse raw = some part ↔ Reads raw part := by
  rw [lines_iff]
  constructor
  · intro h
    let ls := splitLines raw
    let hs := ls.takeWhile (fun l => !l.isEmpty)
    let tail := ls.dropWhile (fun l => !l.isEmpty)
    have eq : hs ++ tail = ls := List.takeWhile_append_dropWhile
    have ne : ∀ l ∈ hs, l ≠ [] := by
      have ok : hs.all (fun l => !l.isEmpty) := List.all_takeWhile
      simpa using ok
    have lines : Lines raw (hs ++ tail) := by rw [eq]; exact splitLines_iff.mp rfl
    change assemble hs tail = some part at h
    generalize tail = suffix at h lines
    unfold assemble at h
    split at h
    · rename_i rest
      simp at h
      obtain ⟨ok, rfl⟩ := h
      exact ⟨fun _ m => ⟨ne _ m, ok _ m⟩, rest, lines, payload_correct lines⟩
    · contradiction
  · rintro ⟨ok, rest, lines, supplied⟩
    have same := (payload_correct lines).unique supplied
    have ascii : ∀ l ∈ part.headerLines, ∀ b ∈ l, b < 128 := fun l m => (ok l m).2
    obtain ⟨a, b⟩ := cut (rest := rest) fun _ m => (ok _ m).1
    simp [parse, splitLines_iff.mpr lines, a, b, assemble, same]
    exact ascii

theorem roundtrip {part : Part} (valid : part.Valid) : parse part.spell = some part :=
  parse_iff.mpr ⟨valid, rfl⟩

end Http.Multipart.Part

namespace Http.Multipart

/-- Require a complete envelope and successfully separate every part.
For access to the raw parts alone use `parse`. -/
def separate (mode : Mode) (m : Media) (body : Octets) : Option (List Part) := do
  let raw ← parse mode m body
  raw.mapM Part.parse

/-- Lift a lossless parser to a sequence. The outputs recover the
complete inputs, in order. Used for both raw parts and MIME fields. -/
theorem mapM_spell_iff {parse : α → Option β} {spell : β → α} {valid : β → Prop}
    (one : ∀ x p, parse x = some p ↔ valid p ∧ x = spell p) {xs ps} :
    List.mapM parse xs = some ps ↔ xs = ps.map spell ∧ ∀ p ∈ ps, valid p := by
  induction xs generalizing ps with
  | nil => cases ps <;> simp
  | cons x xs ih =>
    cases ps <;> simp [List.mapM_cons, Option.bind_eq_some_iff, one, ih]
    grind

theorem separate_iff : separate mode m body = some ps ↔ Separates mode m body ps := by
  have one (x p) : Part.parse x = some p ↔ p.Valid ∧ x = p.spell := Part.parse_iff
  simp [separate, Option.bind_eq_some_iff, parse_iff, mapM_spell_iff one, Separates]
  grind

/-- Read precisely the indicated slice from a buffer of coded octets,
then run the supplied decoder and the multipart parser. Even on a large
buffer never scan the remainder for a closing delimiter. -/
def readBody (size : Nat) (decode : Octets → Option Octets) (m : Media) (input : Octets) :
    Option (List Part × Octets) := do
  let coded := input.take size
  guard (coded.length == size)
  let data ← decode coded
  return (← separate .recipient m data, input.drop size)

theorem readBody_iff :
    readBody size decode m input = some (ps, rest) ↔
      Framed size (fun x y => decode x = some y) m input ps rest := by
  simp [readBody, guard, Option.bind_eq_some_iff, separate_iff]
  constructor
  · rintro ⟨enough, data, read, parts, ok, rfl, rfl⟩
    exact ⟨_, data, (List.take_append_drop ..).symm, by simpa using enough, read, ok⟩
  · rintro ⟨coded, data, rfl, rfl, read, ok⟩
    simp [read, ok]

end Http.Multipart
