import Http.PartHeaders

/-!
# MIME fields inside a multipart envelope
RFC 9110 (June 2022), §8.3.3, RFC 2045 §3 and RFC 2046 §5.1.1.
An entity here retains the original header folds and payload octets.
Validate the generic header structure. Additional checks on the
contents of structured fields and transfer encodings belong above it.
-/

namespace Http.Multipart

/-- A view of a part in terms of its fields. Even a field with an empty
first line is distinguishable from an absent field. -/
structure Entity where
  headers : List Header
  payload : Option Octets
  deriving DecidableEq, Repr

namespace Entity

def Valid (e : Entity) : Prop := ∀ h ∈ e.headers, h.Valid

def part (e : Entity) : Part := ⟨e.headers.flatMap Header.lines, e.payload⟩

theorem Valid.headers (h : Valid e) : Headers e.part.headerLines e.headers := ⟨rfl, h⟩

/-- A name cannot inject a colon. Neither a name nor a field line can
inject a separator or the blank line starting a payload. -/
theorem Valid.part (ok : Valid e) : e.part.Valid := by
  intro l mem
  obtain ⟨h, member, atLine⟩ := List.mem_flatMap.mp mem
  obtain ⟨⟨_, k, v⟩, rest⟩ := ok h member
  have bytes : l ≠ [] ∧ ∀ b ∈ l, Header.bodyByte b := by
    rcases List.mem_cons.mp atLine with rfl | next
    · have allowed : ∀ b, Header.nameByte b → Header.bodyByte b := by decide +kernel
      exact ⟨by simp, List.forall_mem_append.mpr
        ⟨fun b m => allowed b (k b m), List.forall_mem_cons.mpr ⟨by decide, v⟩⟩⟩
    · obtain ⟨indent, complete⟩ := rest _ next
      exact ⟨fun eq => by simp [eq, Header.indented] at indent, complete⟩
  have ascii : ∀ b ∈ l, b < 128 := by
    intro b m
    have hb := bytes.2 b m
    simp only [Header.bodyByte, Bool.and_eq_true, decide_eq_true_eq] at hb
    exact hb.1.1
  have no : 13 ∉ l := fun m => (by decide : ¬Header.bodyByte 13) (bytes.2 _ m)
  exact ⟨bytes.1, Lines.of_no_cr no, ascii⟩

theorem Valid.injective (a : Valid x) (b : Valid y) (eq : x.part = y.part) : x = y := by
  have first := a.headers
  rw [eq] at first
  have same := first.unique b.headers
  have data : x.payload = y.payload := congrArg Part.payload eq
  cases x; cases y
  exact (Entity.mk.injEq ..).mpr ⟨same, data⟩

end Entity

/-- Joint reading of the multipart envelope, the header/payload
separator of each part, and every field and continuation line. -/
def Entities (mode : Mode) (m : Media) (body : Octets) (es : List Entity) : Prop :=
  Separates mode m body (es.map Entity.part) ∧ ∀ e ∈ es, e.Valid

theorem Entities.unique (a : Entities mode m body es) (b : Entities mode m body fs) :
    es = fs := by
  have eq := a.1.unique b.1
  apply List.ext_getElem (by simpa using congrArg List.length eq)
  intro i hi hj
  apply (a.2 _ (List.getElem_mem hi)).injective (b.2 _ (List.getElem_mem hj))
  simpa [List.getElem?_map, hi, hj] using (List.map_eq_iff.mp eq i).symm

/-- The compact envelope for validated parts. The clear-prefix check
in `Encodes` includes every header and payload line. -/
def Writes (m : Media) (es : List Entity) (body : Octets) : Prop :=
  (∀ e ∈ es, e.Valid) ∧ Encodes m ((es.map Entity.part).map Part.spell) body

theorem Writes.delivers (h : Writes m es body) : Entities .recipient m body es := by
  refine ⟨⟨h.2.sends.receive, ?_⟩, h.1⟩
  intro p mem
  obtain ⟨e, member, rfl⟩ := List.mem_map.mp mem
  exact (h.1 _ member).part

end Http.Multipart
