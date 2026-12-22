import Http.Boundary
import Http.CRLF

/-!
# Outer encapsulation of multipart representation data
RFC 9110 §8.3.3 with RFC 2046 §5.1.1. Apply after HTTP framing and
content decoding. Parts are opaque, including their MIME headers.
Preamble and epilogue are discarded. This layer neither validates
MIME headers nor assigns semantics to individual subtypes.
-/

namespace Http.Multipart

/-- A composer may not generate transport padding. A recipient must
accept the horizontal padding that a transport may have added. -/
inductive Mode where
  | sender
  | recipient
  deriving DecidableEq, Repr

def Padding : Mode → Octets → Prop
  | .sender => fun p => p = []
  | .recipient => OWS

def Mark (mode : Mode) (key line : Octets) : Prop :=
  ∃ pad, Padding mode pad ∧ line = key ++ pad

def closing (b : Octets) := dash b ++ [45, 45]

/-- A prefix collision also matters when additional octets follow
the boundary. Here the delimiter has to start a CRLF-delimited line. -/
def Clear (b : Octets) (ls : List Octets) : Prop := ∀ l ∈ ls, ¬dash b <+: l

/-- RFC 2046 §5.1.1, verified erratum 508 and RFC 822 §3.3.
In the unextended BNF, discard-text consists of ASCII lines. The
recipient ignores even additional transport octets outside the parts.
A line break between two lines is already accounted for by `Lines`. -/
def Discard (mode : Mode) (ls : List Octets) : Prop :=
  mode = .sender → ∀ l ∈ ls, ∀ c ∈ l, c < 128

theorem Discard.append (a : Discard mode xs) (b : Discard mode ys) :
    Discard mode (xs ++ ys) := fun h => List.forall_mem_append.mpr ⟨a h, b h⟩

theorem Discard.receive (ls : List Octets) : Discard .recipient ls := by simp [Discard]

/-- One opening delimiter per part and one final closing delimiter.
Even a zero-byte part has one (empty) line between the two CRLFs. -/
inductive Frames (mode : Mode) (b : Octets) : List Octets → List Octets → Prop where
  | close : Mark mode (closing b) last → Discard mode epilogue → Frames mode b (last :: epilogue) []
  | part : Mark mode (dash b) first → piece ≠ [] → Clear b piece →
      Frames mode b rest ps →
      Frames mode b (first :: (piece ++ rest)) (List.intercalate crlf piece :: ps)

/-- A valid declaration and a full outer decomposition. The initial
delimiter can be at offset zero. After the closing delimiter an
epilogue is irrelevant to the parts, but remains in the HTTP body. -/
def Reads (mode : Mode) (m : Media) (body : Octets) (parts : List Octets) : Prop :=
  parts ≠ [] ∧ ∃ b pre rest,
    Declares m b ∧ Lines body (pre ++ rest) ∧ Clear b pre ∧ Discard mode pre ∧ Frames mode b rest parts

theorem Mark.receive (h : Mark .sender key l) : Mark .recipient key l := by
  obtain ⟨p, pad, e⟩ := h
  change p = [] at pad
  subst p
  exact ⟨_, show OWS [] by simp [OWS], e⟩

theorem Frames.receive (h : Frames .sender b ls ps) : Frames .recipient b ls ps := by
  induction h with
  | close last => exact .close last.receive (.receive _)
  | part first ne clean _ ih => exact .part first.receive ne clean ih

theorem Reads.receive (h : Reads .sender m body ps) : Reads .recipient m body ps := by
  obtain ⟨ne, b, pre, rest, dec, ls, clear, ignored, delineated⟩ := h
  exact ⟨ne, b, pre, rest, dec, ls, clear, .receive _, delineated.receive⟩

theorem Reads.transfer (h : Reads mode m body ps) (eq : Media.Equivalent r m n) :
    Reads mode n body ps := by
  obtain ⟨ne, b, pre, rest, dec, ls, clear, ignored, delineated⟩ := h
  exact ⟨ne, b, pre, rest, dec.transfer eq, ls, clear, ignored, delineated⟩

theorem Mark.disjoint (h : Mark mode (dash b) l) : ¬Mark mode (closing b) l := by
  obtain ⟨p, pad, rfl⟩ := h
  rintro ⟨q, _, eq⟩
  simp [closing] at eq
  subst p
  cases mode with
  | sender => cases pad
  | recipient => exact (by decide : ¬wsp 45) (pad 45 List.mem_cons_self)

theorem Frames.starts (h : Frames mode b ls ps) :
    ∃ first rest, ls = first :: rest ∧ dash b <+: first := by
  cases h with
  | close last =>
    obtain ⟨p, _, rfl⟩ := last
    exact ⟨_, _, rfl, (List.prefix_append _ _).trans (List.prefix_append _ _)⟩
  | part first =>
    obtain ⟨p, _, rfl⟩ := first
    exact ⟨_, _, rfl, List.prefix_append _ _⟩

/-- A part cannot include a second candidate for the next delimiter. -/
theorem Frames.split (h : Frames mode b rest ps) (clean : Clear b pre) :
    let data := fun l => !(dash b).isPrefixOf l
    (pre ++ rest).takeWhile data = pre ∧ (pre ++ rest).dropWhile data = rest := by
  obtain ⟨first, tail, rfl, pref⟩ := h.starts
  dsimp
  refine (Stops.cons ?_).split ?_
  · simp [List.isPrefixOf_iff_prefix.mpr pref]
  · intro l m
    simp only [Bool.not_eq_true', Bool.eq_false_iff]
    exact mt List.isPrefixOf_iff_prefix.mp (clean l m)

private theorem separate (ha : Frames mode b xs ps) (hb : Frames mode b ys qs)
    (a : Clear b pre) (c : Clear b post) (eq : pre ++ xs = post ++ ys) :
    pre = post ∧ xs = ys := by
  have split := ha.split a
  rw [eq] at split
  exact ⟨split.1.symm.trans (hb.split c).1, split.2.symm.trans (hb.split c).2⟩

theorem Frames.unique (h : Frames mode b ls ps) (k : Frames mode b ls qs) : ps = qs := by
  induction h generalizing qs with
  | close last =>
    cases k with
    | close => rfl
    | part first => exact (first.disjoint last).elim
  | @part f piece remain _ first _ clear rest ih =>
    generalize eq : piece ++ remain = tail at k
    cases k with
    | close last => exact (first.disjoint last).elim
    | part _ _ clean next =>
      obtain ⟨rfl, rfl⟩ := separate rest next clear clean eq
      rw [ih next]

theorem Reads.unique (h : Reads mode m body ps) (k : Reads mode m body qs) : ps = qs := by
  obtain ⟨_, _, _, _, a, x, clear, _, left⟩ := h
  obtain ⟨_, _, _, _, b, y, clean, _, right⟩ := k
  cases a.unique b
  cases (separate left right clear clean (x.unique y)).2
  exact left.unique right

end Http.Multipart
