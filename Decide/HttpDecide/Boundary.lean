import Http.Boundary
import HttpDecide.Media

/-!
# Multipart declaration checks
RFC 9110 §§8.3.1–8.3.3. A usable multipart declaration has exactly
one legal boundary. Generic parsing still returns all occurrences.
-/

namespace Http.Multipart

def isBoundary (s : Octets) : Bool :=
  !s.isEmpty && s.length ≤ 70 && s.all (fun b => bchar b || b == 32) && s.getLast? != some 32

theorem isBoundary_iff : isBoundary s ↔ Boundary s := by
  simp [isBoundary, Boundary, and_assoc, Nat.succ_le_iff, List.length_pos_iff]

def boundary (m : Media) : Option Octets :=
  if foldCase m.type = bytes "multipart" then
    match m.valuesFor (bytes "boundary") with
    | [b] => if isBoundary b then some b else none
    | _ => none
  else none

theorem boundary_iff : boundary m = some b ↔ Declares m b := by
  simp only [boundary, Declares]
  split
  · split <;> simp_all [isBoundary_iff]
    grind
  · simp_all

end Http.Multipart

namespace Http.Media

/-- Check uniqueness before interpreting a multipart boundary. -/
def commonParameters (m : Media) : Bool :=
  m.uniqueNames && (foldCase m.type != bytes "multipart" || (Multipart.boundary m).isSome)

theorem commonParameters_iff {m : Media} : m.commonParameters ↔ m.CommonParameters := by
  by_cases ty : foldCase m.type = bytes "multipart" <;>
    simp [commonParameters, CommonParameters, uniqueNames_iff, ty, Option.isSome_iff_exists,
      Multipart.boundary_iff]

end Http.Media
