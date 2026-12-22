import Http.Multipart

/-!
# Constructing multipart bodies
RFC 9110 §8.3.3. The minimum-overhead spelling has empty preamble,
no transport padding and no epilogue. Every inserted line break is
CRLF, including the one before the closing delimiter.
-/

namespace Http.Multipart

def SafePart (b raw : Octets) : Prop := ∃ ls, Lines raw ls ∧ Clear b ls

/-- Conditions on the outer envelope alone. -/
def CanSend (m : Media) (ps : List Octets) : Prop :=
  ps ≠ [] ∧ ∃ b, Declares m b ∧ ∀ p ∈ ps, SafePart b p

def wrap (b : Octets) (parts : List Octets) : Octets :=
  (parts.flatMap fun p => dash b ++ crlf ++ p ++ crlf) ++ closing b

def Encodes (m : Media) (ps : List Octets) (body : Octets) : Prop :=
  ps ≠ [] ∧ ∃ b, Declares m b ∧ (∀ p ∈ ps, SafePart b p) ∧ body = wrap b ps

theorem Boundary.no_cr (h : Boundary b) : 13 ∉ b := by
  intro mem
  exact (by decide : ¬(bchar 13 ∨ (13 : UInt8) = 32)) (h.2.2.1 13 mem)

theorem Lines.of_no_cr (h : 13 ∉ s) : Lines s [s] := by
  induction s with
  | nil => exact .empty
  | cons x xs ih =>
    simp at h
    exact .byte (fun e => (h.1 e.symm).elim) (ih h.2)

private theorem delineated (ok : Boundary b) (safe : ∀ p ∈ ps, SafePart b p) :
    ∃ ls, Lines (wrap b ps) ls ∧ Frames .sender b ls ps := by
  have mark (k) : Mark .sender k k := ⟨[], rfl, by simp⟩
  induction ps with
  | nil =>
    simp [wrap]
    exact ⟨_, Lines.of_no_cr (by simp [closing, dash, ok.no_cr]), .close (mark _) (by simp [Discard])⟩
  | cons p ps ih =>
    obtain ⟨⟨ls, lines, clean⟩, safe⟩ := List.forall_mem_cons.mp safe
    obtain ⟨_, tail, framed⟩ := ih safe
    have current : Lines (dash b) [dash b] := Lines.of_no_cr (by simp [dash, ok.no_cr])
    have parts := Frames.part (mark _) lines.nonempty clean framed
    rw [lines.lossless] at parts
    refine ⟨_, ?_, parts⟩
    simpa [wrap] using current.join (lines.join tail)

theorem Encodes.sends (h : Encodes m ps body) : Reads .sender m body ps := by
  obtain ⟨ne, b, dec, safe, rfl⟩ := h
  obtain ⟨ls, lines, frames⟩ := delineated dec.2.2 safe
  exact ⟨ne, b, [], ls, dec, lines, by simp [Clear], by simp [Discard], frames⟩

theorem Frames.safe (h : Frames mode b ls ps) (single : ∀ l ∈ ls, Lines l [l]) :
    ∀ p ∈ ps, SafePart b p := by
  induction h with
  | close => simp
  | part _ ne clean _ ih =>
    obtain ⟨piece, tail⟩ := List.forall_mem_append.mp (List.forall_mem_cons.mp single).2
    exact List.forall_mem_cons.mpr ⟨⟨_, Lines.reassemble ne piece, clean⟩, ih tail⟩

theorem Reads.canSend (h : Reads mode m body ps) : CanSend m ps := by
  obtain ⟨ne, b, _, _, dec, lines, _, _, frames⟩ := h
  exact ⟨ne, b, dec, frames.safe (List.forall_mem_append.mp lines.each).2⟩

theorem CanSend.roundtrip (h : CanSend m ps) :
    ∃ body, Encodes m ps body ∧ ∀ qs, Reads .recipient m body qs ↔ ps = qs := by
  obtain ⟨ne, b, dec, safe⟩ := h
  have enc : Encodes m ps (wrap b ps) := ⟨ne, b, dec, safe, rfl⟩
  exact ⟨_, enc, fun _ => ⟨enc.sends.receive.unique, fun e => e ▸ enc.sends.receive⟩⟩

/-- A padding-tolerant decomposition exists exactly for the payloads
a composer can send without padding and without changing boundaries. -/
theorem canSend_iff : CanSend m ps ↔ ∃ body, Reads .recipient m body ps := by
  refine ⟨fun h => ?_, fun ⟨_, h⟩ => h.canSend⟩
  obtain ⟨_, enc, _⟩ := h.roundtrip
  exact ⟨_, enc.sends.receive⟩

/-- Add any preamble without a competing delimiter. Neither the
number of parts nor the octets in them can change. -/
theorem Reads.preamble (h : Reads mode m body ps) (decl : Declares m b)
    (prefixes : Lines note extra) (allowed : Discard mode extra) (none : Clear b extra) :
    Reads mode m (note ++ crlf ++ body) ps := by
  obtain ⟨ne, key, pre, rest, d, lines, clear, ok, frames⟩ := h
  cases d.unique decl
  exact ⟨ne, b, extra ++ pre, rest, d, by rw [List.append_assoc extra]; exact prefixes.join lines,
    List.forall_mem_append.mpr ⟨none, clear⟩, allowed.append ok, frames⟩

theorem Frames.epilogue (h : Frames mode b ls ps) (ignored : Discard mode more) :
    Frames mode b (ls ++ more) ps := by
  induction h with
  | close last ok => exact .close last (ok.append ignored)
  | part first ne clean _ ih =>
    rw [List.cons_append, List.append_assoc]
    exact .part first ne clean ih

/-- The closing delimiter cannot determine the HTTP body's length.
A longer body can deliver exactly the same sequence of parts. -/
theorem Reads.epilogue (h : Reads mode m body ps) (extra : Octets)
    (text : mode = .sender → ∀ c ∈ extra, c < 128) :
    Reads mode m (body ++ crlf ++ extra) ps ∧
    body.length < (body ++ crlf ++ extra).length := by
  obtain ⟨ne, b, pre, rest, dec, lines, clear, allowed, frames⟩ := h
  obtain ⟨l, ls, more⟩ := Lines.total extra
  have ignored : Discard mode (l :: ls) := by
    intro sender line mem c h
    apply text sender
    exact more.flatten_sublist.subset (List.mem_flatten.mpr ⟨_, mem, h⟩)
  refine ⟨⟨ne, b, pre, _, dec, ?_, clear, allowed, frames.epilogue ignored⟩, ?_⟩
  · rw [← List.append_assoc]
    exact lines.join more
  · simp [crlf]

/-- Even seeing the entire byte stream starting at the first body
octet is insufficient to locate its end by multipart parsing. Fix the
media type (including its boundary) and even the interpreted parts.
A separate HTTP framing decision is necessary. -/
theorem Reads.no_length (h : Reads mode m body ps) :
    ¬ ∃ length : Octets → Nat, ∀ x tail, Reads mode m x ps → length (x ++ tail) = x.length := by
  rintro ⟨length, locate⟩
  obtain ⟨also, lt⟩ := h.epilogue [] (by simp)
  have a := locate _ crlf h
  have b := locate _ [] also
  simp only [List.append_nil] at b lt
  exact Nat.ne_of_lt lt (a.symm.trans b)

/-- A body containing no CR has no delimiter line breaks. This is
independent of the name, number of implicit LF lines and padding mode. -/
theorem Reads.contains_cr (h : Reads mode m body ps) : 13 ∈ body := by
  obtain ⟨ne, b, pre, rest, _, lines, _, _, frames⟩ := h
  by_cases no : 13 ∈ body
  · exact no
  have len := congrArg List.length (lines.unique (Lines.of_no_cr no))
  cases frames with
  | close => contradiction
  | part _ nonempty _ more =>
    have pos := List.length_pos_iff.mpr nonempty
    cases more <;> simp at len <;> omega

end Http.Multipart

/-- A one-character boundary and an empty MIME payload, using only
LF line breaks, cannot be generated under §8.3.3. A tolerant peer
might still recover the part. -/
theorem Http.Witness.lf_multipart (mode : Http.Multipart.Mode) :
    ¬ ∃ ps, Http.Multipart.Reads mode
      ⟨⟨Http.bytes "multipart", Http.bytes "mixed"⟩, [(Http.bytes "boundary", Http.bytes "a")]⟩
      (Http.bytes "--a\n\n\n--a--") ps :=
  fun ⟨_, h⟩ => (by decide +kernel : 13 ∉ Http.bytes "--a\n\n\n--a--") h.contains_cr
