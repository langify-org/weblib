import Http.CRLF

/-!
# Incremental, binary-safe CRLF splitting
The pending line is kept across calls to `feed`, including when a
chunk ends just after a CR. The accumulated lines can be retained
for multipart parsing or drained between chunks.
-/

namespace Http.Multipart

structure Splitter where
  pendingRev : Octets := []
  linesRev : List Octets := []
  deriving Repr, DecidableEq

namespace Splitter

def push (s : Splitter) (b : UInt8) : Splitter :=
  if b = 10 ∧ s.pendingRev.head? = some 13 then
    ⟨[], s.pendingRev.tail.reverse :: s.linesRev⟩
  else ⟨b :: s.pendingRev, s.linesRev⟩

def feed (s : Splitter) (chunk : Octets) : Splitter := chunk.foldl push s

def finish (s : Splitter) : List Octets := (s.pendingRev.reverse :: s.linesRev).reverse

theorem feed_append (s : Splitter) (x y : Octets) :
    s.feed (x ++ y) = (s.feed x).feed y := List.foldl_append

private def attach (s : Splitter) (ls : List Octets) : List Octets :=
  s.linesRev.reverse ++ ls.modifyHead (s.pendingRev.reverse ++ ·)

private theorem run (h : Lines raw ls) (s : Splitter)
    (safe : raw.head? = some 10 → s.pendingRev.head? ≠ some 13) :
    (s.feed raw).finish = attach s ls := by
  induction h generalizing s with
  | empty => simp [finish, feed, attach]
  | @breakLine raw ls h ih =>
    have next : (s.push 13).push 10 = ⟨[], s.pendingRev.reverse :: s.linesRev⟩ := by
      simp [push]
    change (((s.push 13).push 10).feed raw).finish = _
    rw [next, ih _ (by simp)]
    cases ls <;> simp [attach]
  | @byte b raw l ls ok _ ih =>
    have next : s.push b = ⟨b :: s.pendingRev, s.linesRev⟩ := by
      simp [push]
      simpa using safe
    change ((s.push b).feed raw).finish = _
    rw [next, ih]
    · simp [attach]
    · simp
      exact fun lf cr => ok cr lf

theorem finish_iff : (({} : Splitter).feed raw).finish = ls ↔ Lines raw ls := by
  obtain ⟨l, more, h⟩ := Lines.total raw
  rw [run h _ (by simp)]
  simpa [attach] using (show l :: more = ls ↔ Lines raw ls from
    ⟨fun eq => eq ▸ h, h.unique⟩)

end Splitter

def splitLines (raw : Octets) : List Octets := (({} : Splitter).feed raw).finish

theorem splitLines_iff : splitLines raw = ls ↔ Lines raw ls := Splitter.finish_iff

end Http.Multipart
