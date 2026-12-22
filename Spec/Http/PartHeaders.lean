import Http.ContentType
import Http.Part

/-!
# Physical and logical fields within one part
RFC 9110 §8.3.3, RFC 2046 §5.1.1, RFC 2045 §3 and RFC 822 §§3.1–3.2.
The common framing of MIME fields differs from HTTP. The next layer
must still check the grammar of each structured body, including which
positions permit folding. Keep the original continuation lines.
-/

namespace Http.Multipart

structure Header where
  name : Octets
  first : Octets
  continuation : List Octets
  deriving DecidableEq, Repr

namespace Header

/-- Printable US-ASCII except the colon. For example, an at-sign
is allowed here but is not an HTTP field-name octet. -/
def nameByte (b : UInt8) : Bool := 33 ≤ b && b ≤ 126 && b != 58

def bodyByte (b : UInt8) : Bool := b < 128 && b != 13 && b != 10

def indented (line : Octets) : Bool := line.head?.any wsp

def Start (name first : Octets) : Prop :=
  name ≠ [] ∧ (∀ b ∈ name, nameByte b) ∧ ∀ b ∈ first, bodyByte b

def Continues (line : Octets) : Prop := indented line ∧ ∀ b ∈ line, bodyByte b

def Valid (h : Header) : Prop := Start h.name h.first ∧ ∀ l ∈ h.continuation, Continues l

def lines (h : Header) : List Octets := (h.name ++ 58 :: h.first) :: h.continuation

/-- Unfold only the CRLF between lines. Preserve even the first
whitespace character and every byte of indentation. -/
def body (h : Header) : Octets := h.first ++ h.continuation.flatten

theorem Start.not_indented (h : Start k v) : indented (k ++ 58 :: v) = false := by
  have disjoint : ∀ b, nameByte b → wsp b = false := by decide +kernel
  obtain ⟨b, _, rfl⟩ := List.exists_cons_of_ne_nil h.1
  exact disjoint _ (h.2.1 b List.mem_cons_self)

theorem Start.unique (a : Start k v) (b : Start n w)
    (eq : k ++ 58 :: v = n ++ 58 :: w) : k = n ∧ v = w := by
  have stop (xs) : Stops nameByte (58 :: xs) := .cons (by decide)
  obtain ⟨same, tail⟩ := (stop _).unique (stop _) a.2.1 b.2.1 eq
  exact ⟨same, (List.cons.inj tail).2⟩

theorem Valid.unfolded (h : Valid field) : ∀ b ∈ field.body, bodyByte b := by
  refine List.forall_mem_append.mpr ⟨h.1.2.2, ?_⟩
  intro b mem
  obtain ⟨line, m, inLine⟩ := List.mem_flatten.mp mem
  exact (h.2 _ m).2 b inLine

end Header

/-- Ordered, folded MIME fields from a part. Repetition remains visible. -/
def Headers (ls : List Octets) (hs : List Header) : Prop :=
  ls = hs.flatMap Header.lines ∧ ∀ h ∈ hs, h.Valid

theorem Headers.stops (h : Headers ls hs) : Stops Header.indented ls := by
  obtain ⟨rfl, ok⟩ := h
  cases hs with
  | nil => exact .nil
  | cons => exact .cons (ok _ List.mem_cons_self).1.not_indented

theorem Headers.unique (a : Headers ls hs) (b : Headers ls ks) : hs = ks := by
  obtain ⟨rfl, left⟩ := a
  obtain ⟨eq, right⟩ := b
  induction hs generalizing ks with
  | nil => cases ks <;> simp_all [Header.lines]
  | cons h hs ih =>
    obtain ⟨first, rest⟩ := List.forall_mem_cons.mp left
    cases ks with
    | nil => simp [Header.lines] at eq
    | cons k ks =>
      obtain ⟨next, others⟩ := List.forall_mem_cons.mp right
      simp only [List.flatMap_cons, Header.lines, List.cons_append, List.cons.injEq] at eq
      obtain ⟨names, values⟩ := first.1.unique next.1 eq.1
      have p : Headers _ hs := ⟨rfl, rest⟩
      have q : Headers _ ks := ⟨rfl, others⟩
      obtain ⟨same, tail⟩ :=
        p.stops.unique q.stops (fun l m => (first.2 l m).1) (fun l m => (next.2 l m).1) eq.2
      rw [ih rest tail others]
      have head : h = k := by
        cases h
        cases k
        exact (Header.mk.injEq ..).mpr ⟨names, values, same⟩
      rw [head]

/-- The default *essence* of a MIME part without Content-Type,
RFC 2046 §5.1.1. This does not supply a charset, repair a broken
declaration or use HTTP's absent-field fallback for this inner field. -/
def DefaultType (outer : Media) (part : Part) (e : Essence) : Prop :=
  foldCase outer.type = bytes "multipart" ∧
  (∃ hs, Headers part.headerLines hs ∧ ∀ h ∈ hs, ¬ SameName h.name ContentType.name) ∧
  e = if foldCase outer.subtype = bytes "digest" then ⟨bytes "message", bytes "rfc822"⟩
      else ⟨bytes "text", bytes "plain"⟩

/-- Varying capitalization or the boundary cannot change a part's
default. The subtype remains significant even for identical part bytes. -/
theorem DefaultType.transfer (h : DefaultType m p e) (same : m.toEssence.fold = n.toEssence.fold) :
    DefaultType n p e := by
  obtain ⟨ty, sub⟩ := Essence.mk.inj same
  exact ⟨ty.symm.trans h.1, h.2.1, by simpa only [sub] using h.2.2⟩

end Http.Multipart
