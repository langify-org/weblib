import Http.Encapsulation

/-!
# The header and payload boundary within a MIME body part
RFC 9110 §8.3.3, RFC 2046 §5.1.1 and RFC 2045 §3. A physical header
line is retained byte for byte, including any continuation whitespace.
The first empty line separates the payload, which can contain arbitrary
octets. This layer checks the 7-bit envelope only. Supply a MIME grammar
for field syntax and semantics, independently of HTTP field syntax.
-/

namespace Http.Multipart

structure Part where
  headerLines : List Octets
  payload : Option Octets
  deriving DecidableEq, Repr

namespace Part

/-- Physical lines, not unfolded header fields. -/
def Valid (p : Part) : Prop :=
  ∀ line ∈ p.headerLines, line ≠ [] ∧ Lines line [line] ∧ ∀ b ∈ line, b < 128

/-- Omission of the optional CRLF and payload differs from transmitting
the separator followed by a zero-octet payload. -/
def spell (p : Part) : Octets :=
  p.headerLines.flatMap (· ++ crlf) ++ p.payload.toList.flatMap (crlf ++ ·)

def Reads (raw : Octets) (p : Part) : Prop := p.Valid ∧ raw = p.spell

def Payload : Option Octets → List Octets → Prop
  | none, ls => ls = []
  | some body, ls => Lines body ls

theorem Payload.unique (h : Payload x ls) (k : Payload y ls) : x = y := by
  cases x <;> cases y <;> simp only [Payload] at *
  · exact (k.nonempty h).elim
  · exact (h.nonempty k).elim
  · rw [← h.lossless, ← k.lossless]

theorem lines_iff {p : Part} : Reads raw p ↔
    (∀ l ∈ p.headerLines, l ≠ [] ∧ ∀ b ∈ l, b < 128) ∧
      ∃ rest, Lines raw (p.headerLines ++ [] :: rest) ∧ Payload p.payload rest := by
  rcases p with ⟨hs, body⟩
  simp only [Reads, Valid, spell]
  constructor
  · rintro ⟨ok, rfl⟩
    refine ⟨fun l m => ⟨(ok l m).1, (ok l m).2.2⟩, ?_⟩
    induction hs with
    | nil =>
      cases body with
      | none => exact ⟨[], .empty, rfl⟩
      | some data =>
        obtain ⟨l, ls, h⟩ := Lines.total data
        exact ⟨_, by simpa [crlf] using h.breakLine, h⟩
    | cons l hs ih =>
      obtain ⟨line, tail⟩ := List.forall_mem_cons.mp ok
      obtain ⟨rest, raw, payload⟩ := ih tail
      exact ⟨rest, by simpa using line.2.1.join raw, payload⟩
  · rintro ⟨ok, rest, lines, payload⟩
    refine ⟨fun l m => ⟨(ok _ m).1, lines.each l (List.mem_append_left _ m), (ok _ m).2⟩, ?_⟩
    rw [← lines.lossless]
    clear ok lines
    induction hs with
    | nil =>
      cases body with
      | none => cases (show rest = [] from payload); rfl
      | some data =>
        have h : Lines data rest := payload
        simp [List.intercalate_cons_of_ne_nil h.nonempty, h.lossless]
    | cons l hs ih =>
      rw [List.cons_append, List.intercalate_cons_of_ne_nil (by simp), ih]
      simp

/-- Recognized headers end exactly at the first empty physical line. -/
theorem cut {hs rest : List Octets} (valid : ∀ l ∈ hs, l ≠ []) :
    (hs ++ [] :: rest).takeWhile (fun l => !l.isEmpty) = hs ∧
    (hs ++ [] :: rest).dropWhile (fun l => !l.isEmpty) = [] :: rest := by
  exact (Stops.cons (by simp)).split (by simpa using valid)

theorem Reads.unique (h : Reads raw p) (k : Reads raw q) : p = q := by
  obtain ⟨a, xs, u, left⟩ := lines_iff.mp h
  obtain ⟨b, ys, v, right⟩ := lines_iff.mp k
  obtain ⟨ph, pt⟩ := cut (rest := xs) fun _ m => (a _ m).1
  obtain ⟨qh, qt⟩ := cut (rest := ys) fun _ m => (b _ m).1
  rw [u.unique v, qh] at ph
  rw [u.unique v, qt] at pt
  cases (List.cons.inj pt).2
  cases p; cases q
  exact (Part.mk.injEq ..).mpr ⟨ph.symm, left.unique right⟩

end Part

/-- The full ordered decomposition at these two boundaries. The caller
can now require a MIME header reading for each part. -/
def Separates (mode : Mode) (m : Media) (body : Octets) (ps : List Part) : Prop :=
  Reads mode m body (ps.map Part.spell) ∧ ∀ p ∈ ps, p.Valid

theorem Separates.unique (a : Separates mode m body ps) (b : Separates mode m body qs) :
    ps = qs := by
  have eq := a.1.unique b.1
  apply List.ext_getElem (by simpa using congrArg List.length eq)
  intro i hi hj
  have same : ps[i].spell = qs[i].spell := by
    simpa [List.getElem?_map, hi, hj] using (List.map_eq_iff.mp eq i).symm
  exact Part.Reads.unique ⟨a.2 _ (List.getElem_mem hi), rfl⟩ ⟨b.2 _ (List.getElem_mem hj), same⟩

/-- RFC 2046 §5.1. A nested multipart cannot use an enclosing
boundary even as the *prefix* of its own. This follows from the
outer part line condition and the existence of an inner delimiter.
It is insufficient merely to choose two unequal byte strings. -/
theorem Separates.nested (outer : Separates mode m body ps)
    (decl : Declares m b) (mem : p ∈ ps) (payload : p.payload = some raw)
    (inner : Reads mode' n raw parts) (nested : Declares n c) : ¬ b <+: c := by
  obtain ⟨_, key, hd, all⟩ := outer.1.canSend
  cases hd.unique decl
  obtain ⟨ls, split, clear⟩ := all _ (List.mem_map_of_mem mem)
  obtain ⟨_, rest, lines, data⟩ :=
    Part.lines_iff.mp (show Part.Reads p.spell p from ⟨outer.2 p mem, rfl⟩)
  cases split.unique lines
  rw [payload] at data
  change Lines raw rest at data
  obtain ⟨_, key, pre, remaining, hd, lines, _, _, frames⟩ := inner
  cases hd.unique nested
  cases data.unique lines
  obtain ⟨first, tail, rfl, mark⟩ := frames.starts
  intro shorter
  have pref : dash b <+: dash c := by
    obtain ⟨more, rfl⟩ := shorter
    exact ⟨more, rfl⟩
  exact clear first (by simp) (pref.trans mark)

/-- §8.3.3. A transport has independently determined the extent of a
coded body in a buffer (after transfer decoding). This size need not
be a Content-Length. Only *that* slice goes to content decoding and
then multipart processing. -/
def Framed (size : Nat) (decode : Octets → Octets → Prop) (m : Media)
    (input : Octets) (parts : List Part) (rest : Octets) : Prop :=
  ∃ coded data, input = coded ++ rest ∧ coded.length = size ∧ decode coded data ∧
    Separates .recipient m data parts

/-- Once the extent and decoding are fixed, changing the declaration
to any equivalent spelling preserves both the parts and the remainder. -/
theorem Framed.transfer (h : Framed size decode m input ps rest) (eq : Media.Equivalent r m n) :
    Framed size decode n input ps rest := by
  obtain ⟨slice, data, split, len, read, parts, ok⟩ := h
  exact ⟨slice, data, split, len, read, parts.transfer eq, ok⟩

/-- No change to following bytes can complete a truncated envelope, and
no early closing delimiter can move the remainder into the epilogue. -/
theorem framed_iff (coded more : Octets) :
    Framed coded.length decode m (coded ++ more) ps rest ↔
      rest = more ∧ ∃ data, decode coded data ∧ Separates .recipient m data ps := by
  constructor
  · rintro ⟨slice, data, split, len, read, ok⟩
    obtain ⟨rfl, rfl⟩ := List.append_inj split len.symm
    exact ⟨rfl, data, read, ok⟩
  · rintro ⟨rfl, data, read, ok⟩
    exact ⟨coded, data, rfl, rfl, read, ok⟩

theorem Framed.remainder (h : Framed size decode m input ps rest) :
    rest = input.drop size := by
  obtain ⟨coded, _, rfl, rfl, _⟩ := h
  simp

end Http.Multipart
