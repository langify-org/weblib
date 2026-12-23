import Http.Entity
import HttpDecide.PartHeaders

/-!
# Reading and writing multipart entities
RFC 9110 (June 2022), §8.3.3. These operations validate field starts
and continuations together with the outer framing. A caller can still
read the physical lines via `separate` or raw parts via `parse`.
-/

namespace Http.Multipart

private def unpack (p : Part) : Option Entity := do
  return ⟨← readPartHeaders p, p.payload⟩

private theorem unpack_iff (p e) :
    unpack p = some e ↔ e.Valid ∧ p = e.part := by
  cases p
  cases e
  simp [unpack, readPartHeaders_iff, Headers, Entity.Valid, Entity.part, Option.bind_eq_some_iff]
  grind

/-- A malformed continuation on the last part invalidates the batch. -/
def readEntities (mode : Mode) (m : Media) (body : Octets) : Option (List Entity) := do
  let ps ← separate mode m body
  ps.mapM unpack

theorem readEntities_iff : readEntities mode m body = some es ↔ Entities mode m body es := by
  simp [readEntities, Option.bind_eq_some_iff, separate_iff, mapM_spell_iff unpack_iff, Entities]
  grind

private def check (e : Entity) : Bool :=
  e.headers.all fun h =>
    !h.name.isEmpty && h.name.all Header.nameByte && h.first.all Header.bodyByte &&
      h.continuation.all (fun l => Header.indented l && l.all Header.bodyByte)

private theorem check_iff : check e ↔ e.Valid := by
  simp [check, Entity.Valid, Header.Valid, Header.Start, Header.Continues, and_assoc]

/-- Validate the logical fields before emitting bytes. Also rejects an
empty collection or a delimiter prefix on any header or payload line. -/
def writeEntities (m : Media) (es : List Entity) : Option Octets := do
  guard (es.all check)
  compose m (es.map fun e => e.part.spell)

theorem writeEntities_iff : writeEntities m es = some body ↔ Writes m es body := by
  simp [writeEntities, guard, Option.bind_eq_some_iff, check_iff, compose_iff, Writes, Function.comp_def]

/-- Successful transmission preserves even the original header folds. -/
theorem read_written (h : writeEntities m es = some body) :
    readEntities .recipient m body = some es :=
  readEntities_iff.mpr (writeEntities_iff.mp h).delivers

end Http.Multipart
