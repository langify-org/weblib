import Http.Encapsulation
import HttpDecide.Boundary
import HttpDecide.CRLF

/-!
# Multipart envelopes
RFC 9110 §8.3.3. Use an already decoded media type. Work on opaque
bytes throughout, including the MIME headers of each part.
-/

namespace Http.Multipart

private def dataLine (b line : Octets) : Bool := !(dash b).isPrefixOf line

private theorem clear_iff : ls.all (dataLine b) ↔ Clear b ls := by
  simp only [List.all_eq_true, dataLine, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    List.isPrefixOf_iff_prefix, Clear]

private theorem clear_take (b : Octets) (ls : List Octets) : Clear b (ls.takeWhile (dataLine b)) := by
  apply clear_iff.mp
  induction ls with
  | nil => rfl
  | cons l ls ih => cases h : dataLine b l <;> simp [h, ih]

private def clean (b raw : Octets) : Bool := (splitLines raw).all (dataLine b)

private theorem clean_iff : clean b raw ↔ SafePart b raw := by
  rw [clean, clear_iff]
  simp [SafePart, ← splitLines_iff]

/-- No preamble or epilogue. Check all parts for prefix collisions
before emitting the specified CRLF separators. -/
def compose (m : Media) (ps : List Octets) : Option Octets := do
  let b ← boundary m
  if ps.isEmpty || !ps.all (clean b) then none else some (wrap b ps)

theorem compose_iff : compose m ps = some body ↔ Encodes m ps body := by
  simp [compose, Option.bind_eq_some_iff, boundary_iff, Encodes, clean_iff, eq_comm (a := body)]
  grind

theorem compose_failure : compose m ps = none ↔ ¬ CanSend m ps := by
  constructor
  · intro fail h
    obtain ⟨_, enc, _⟩ := h.roundtrip
    have success := compose_iff.mpr enc
    simp [fail] at success
  · intro h
    cases e : compose m ps with
    | none => rfl
    | some => exact (h (compose_iff.mp e).sends.canSend).elim

private def mark (mode : Mode) (key line : Octets) : Bool :=
  key.isPrefixOf line &&
    match mode with
    | .sender => (line.drop key.length).isEmpty
    | .recipient => (line.drop key.length).all wsp

private theorem mark_iff : mark mode key line ↔ Mark mode key line := by
  constructor
  · intro h
    obtain ⟨pref, pad⟩ := Bool.and_eq_true _ _ |>.mp h
    obtain ⟨suffix, rfl⟩ := List.isPrefixOf_iff_prefix.mp pref
    exact ⟨_, by cases mode <;> simpa [Padding, OWS] using pad, rfl⟩
  · rintro ⟨pad, ok, rfl⟩
    have pref := List.isPrefixOf_iff_prefix.mpr (List.prefix_append key pad)
    cases mode <;> simpa [mark, pref, Padding, OWS] using ok

private def discard : Mode → List Octets → Bool
  | .sender, ls => ls.all fun line => line.all (· < 128)
  | .recipient, _ => true

private theorem discard_iff : discard mode ls ↔ Discard mode ls := by
  cases mode <;> simp [discard, Discard]

/-- Scan from one delimiter line to the next. Each part causes two
linear passes over its lines, with prefix tests bounded by 72 bytes. -/
private def scan (mode : Mode) (b : Octets) (ls : List Octets) (rev : List Octets) :
    Option (List Octets) :=
  match ls with
  | [] => none
  | first :: more =>
    if mark mode (closing b) first then do
      guard (discard mode more)
      return rev.reverse
    else if mark mode (dash b) first then
      let piece := more.takeWhile (dataLine b)
      if piece.isEmpty then none else
        scan mode b (more.dropWhile (dataLine b)) (List.intercalate crlf piece :: rev)
    else none
termination_by ls.length
decreasing_by
  have len := (List.dropWhile_sublist (dataLine b) (l := more)).length_le
  simp
  omega

private theorem scan_complete (h : Frames mode b ls ps) (rev : List Octets) :
    scan mode b ls rev = some (rev.reverse ++ ps) := by
  induction h generalizing rev with
  | close last ok => rw [scan]; simp [mark_iff.mpr last, guard, discard_iff.mpr ok]
  | part first ne clear rest ih =>
    obtain ⟨a, d⟩ := rest.split clear
    rw [scan]
    have no := mt mark_iff.mp first.disjoint
    change List.takeWhile (dataLine b) _ = _ at a
    change List.dropWhile (dataLine b) _ = _ at d
    simp [mark_iff.mpr first, no, a, d, ne, ih]

private theorem scan_sound (h : scan mode b ls rev = some ps) :
    ∃ qs, Frames mode b ls qs ∧ ps = rev.reverse ++ qs := by
  fun_induction scan mode b ls rev with
  | case1 => contradiction
  | case2 =>
    rename_i last
    simp [guard, Option.bind_eq_some_iff, discard_iff] at h
    exact ⟨_, .close (mark_iff.mp last) h.1, by simpa using h.2.symm⟩
  | case3 => contradiction
  | case4 =>
    rename_i first piece ne ih
    obtain ⟨qs, frames, rfl⟩ := ih h
    have framed := Frames.part (mark_iff.mp first) (mt List.isEmpty_iff.mpr ne)
      (clear_take b _) frames
    rw [List.takeWhile_append_dropWhile] at framed
    exact ⟨_, framed, by simp⟩
  | case5 => contradiction

def parseLines (mode : Mode) (m : Media) (ls : List Octets) : Option (List Octets) := do
  let b ← boundary m
  guard (discard mode (ls.takeWhile (dataLine b)))
  let ps ← scan mode b (ls.dropWhile (dataLine b)) []
  if ps.isEmpty then none else some ps

/-- Supply exactly the HTTP-framed, content-decoded body. For
chunked input, `parseLines mode m` accepts the output of `Splitter.finish`. -/
def parse (mode : Mode) (m : Media) (body : Octets) : Option (List Octets) :=
  parseLines mode m (splitLines body)

theorem parse_iff : parse mode m body = some ps ↔ Reads mode m body ps := by
  constructor
  · intro h
    simp [parse, parseLines, guard, Option.bind_eq_some_iff, boundary_iff, discard_iff] at h
    obtain ⟨b, dec, pre, ok, ne⟩ := h
    obtain ⟨_, done, rfl⟩ := scan_sound ok
    refine ⟨ne, b, _, _, dec, ?_, clear_take b (splitLines body), pre, done⟩
    rw [List.takeWhile_append_dropWhile]
    exact splitLines_iff.mp rfl
  · rintro ⟨ne, b, pre, rest, dec, lines, clean, preamble, frames⟩
    have d : List.dropWhile (dataLine b) (pre ++ rest) = rest := (frames.split clean).2
    have t : List.takeWhile (dataLine b) (pre ++ rest) = pre := (frames.split clean).1
    simp [parse, parseLines, guard, boundary_iff.mpr dec, splitLines_iff.mpr lines, d, t,
      discard_iff.mpr preamble,
      scan_complete frames, ne]

theorem roundtrip (sent : compose m ps = some body) :
    parse .recipient m body = some ps := parse_iff.mpr (compose_iff.mp sent).sends.receive

theorem incremental (chunks : List Octets) (mode : Mode) (m : Media) :
    parseLines mode m (chunks.foldl Splitter.feed {}).finish = parse mode m chunks.flatten := by
  have feed (s : Splitter) : chunks.foldl Splitter.feed s = s.feed chunks.flatten := by
    induction chunks generalizing s with
    | nil => rfl
    | cons => simp [*, Splitter.feed_append]
  rw [feed]
  rfl

end Http.Multipart
