import Http.ContentType
import Http.Recovery

/-!
# Media syntax before and after field extraction
RFC 9110 §§5.5, 5.6.6 and 8.3. One case lets a bare media-type end
in whitespace, namely OWS after a final semicolon without a parameter.
Exclude that whitespace without losing even the empty slot.
-/

namespace Http

theorem Parameter.Valid.fieldValue {p : Parameter} (h : p.Valid) : FieldValue p.spell := by
  have equals : FieldValue [61] := by simp [FieldValue]; decide
  exact h.1.fieldValue.append (equals.append h.2.fieldValue)

private theorem trimSlots {ps : Parameters} (ok : ps.Valid) (base : FieldValue start)
    (ne : start ≠ []) :
    ∃ qs : Parameters, ∃ pad, qs.Valid ∧ qs.map Slot.item = ps.map Slot.item ∧
      OWS pad ∧ ps.spell = qs.spell ++ pad ∧ FieldValue (start ++ qs.spell) := by
  rw [← List.reverse_reverse ps] at ok ⊢
  generalize ps.reverse = rev at ok ⊢
  induction rev with
  | nil => exact ⟨[], [], by simp [Parameters.Valid, Parameters.spell, OWS, base]⟩
  | cons slot rest ih =>
    rw [List.reverse_cons] at ok ⊢
    obtain ⟨hs, last⟩ := List.forall_mem_append.mp ok
    obtain ⟨before, after, valid⟩ := last slot List.mem_cons_self
    obtain ⟨qs, pad, _, _, ws, eq, prefixOk⟩ := ih hs
    have semi : FieldValue [59] := by simp [FieldValue]; decide
    have value := prefixOk.between (by simp [ne]) (ws.append before) semi (by simp)
    have split : Parameters.spell (rest.reverse ++ [slot]) =
        qs.spell ++ pad ++ slot.spell := by
      change List.flatMap Slot.spell _ = _
      simp [Parameters.spell] at eq ⊢
      rw [eq]
      simp
    cases item : slot.item with
    | none =>
      refine ⟨rest.reverse ++ [{slot with after := []}], slot.after, ?_, ?_, after, ?_, ?_⟩
      · exact List.forall_mem_append.mpr ⟨hs,
          by simp [Slot.Valid, OWS, item]; exact before⟩
      · simp
      · simp [Parameters.spell, Slot.spell, item]
      · simp [Parameters.spell, Slot.spell, item] at eq value ⊢
        rw [eq]
        simpa using value
    | some param =>
      have paramOk := valid _ item
      have present : param.spell ≠ [] := by simp [Parameter.spell]
      have extended := value.between (by simp) after paramOk.fieldValue present
      refine ⟨_, [], ok, rfl, by simp [OWS], by simp, ?_⟩
      rw [split]
      simpa [Slot.spell, item] using extended

/-- Recover the same ordered entries, including the positions of all
vacant slots, after excluding surrounding whitespace. -/
theorem MediaType.Reads.trimmed (source : MediaType.Reads s m) (trim : Trimmed s t) :
    FieldValue t ∧ ∃ n, MediaType.Reads t n ∧ n.toEssence = m.toEssence ∧
      n.parameters.map Slot.item = m.parameters.map Slot.item := by
  obtain ⟨⟨⟨ty, sub⟩, params⟩, rfl⟩ := source
  have slash : FieldValue [47] := by simp [FieldValue]; decide
  have base := ty.fieldValue.append (slash.append sub.fieldValue)
  obtain ⟨qs, pad, good, items, ws, eq, value⟩ := trimSlots params base (by simp)
  let n : MediaType := ⟨m.toEssence, qs⟩
  have raw : m.spell = n.spell ++ pad := by simp [spell, eq, n]
  have clean : Trimmed m.spell n.spell := by
    rw [raw]
    have ok : FieldValue n.spell := by simpa [n, spell] using value
    simpa using ok.surround (l := []) (by simp [OWS]) ws
  rw [trim.unique clean]
  exact ⟨by simpa [n, spell] using value, n, ⟨⟨⟨ty, sub⟩, good⟩, rfl⟩, rfl, items⟩

/-- Use a complete media-type derivation to justify the extracted
Content-Type value, even if the final slot contributes only whitespace. -/
theorem Media.Represents.extracted (source : Media.Represents s m) (trim : Trimmed s t) :
    ContentType.Value t m := by
  obtain ⟨tree, read, rfl⟩ := source
  obtain ⟨ok, n, parsed, essence, items⟩ := read.trimmed trim
  have entries : n.parameters.entries = tree.parameters.entries := by
    simpa [Parameters.entries] using congrArg (List.filterMap id) items
  exact ⟨ok, n, parsed, by simp [MediaType.decode, entries, essence]⟩

/-- Standalone ABNF acceptance is insufficient for an extracted field. -/
theorem Witness.trailing_ows :
    let raw := bytes "a/b; "
    let m : Media := ⟨⟨bytes "a", bytes "b"⟩, []⟩
    Media.Represents raw m ∧ ¬ FieldValue raw ∧ ContentType.Value (bytes "a/b;") m := by
  have h : Media.Represents (bytes "a/b; ") ⟨⟨[97], [98]⟩, []⟩ := by
    refine ⟨⟨⟨[97], [98]⟩, [{after := [32]}]⟩, ⟨?_, rfl⟩, rfl⟩
    simp [MediaType.Valid, Essence.Valid, Token, Parameters.Valid, Slot.Valid, OWS]
    decide
  have ok : FieldValue [97,47,98,59] := by simp [FieldValue]; decide
  refine ⟨h, ?_, h.extracted (ok.surround (l := []) (r := [32]) (by simp [OWS])
    (by simp [OWS]; decide))⟩
  intro fail
  exact (by decide : ¬fieldVChar 32) (fail.2.2 32 rfl)

end Http
