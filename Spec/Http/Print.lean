import Http.MediaType

/-!
# Transmitting a media type
RFC 9110 §§5.5, 5.6.4, 5.6.6 and 8.3.1. Use a token when possible,
otherwise quote the octets. This style omits optional padding and empty
slots, without imposing that choice on other senders.
-/

namespace Http

theorem ParameterValue.Valid.octets {v : ParameterValue} (h : v.Valid) :
    ∀ b ∈ v.decode, fieldOctet b := by
  cases v with
  | token => exact Token.fieldOctets h
  | quoted => exact Quoted.Valid.octets h

theorem MediaType.Valid.encodable {m : MediaType} (h : m.Valid) : m.decode.Encodable := by
  refine ⟨h.1, ?_⟩
  intro a mem
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mem
  have ok := h.2.entries hp
  exact ⟨ok.1, ok.2.octets⟩

namespace ParameterValue

/-- A style choice for printing. Check the alphabet of the input separately. -/
def encode (s : Octets) : ParameterValue :=
  if s.isEmpty || !(s.all tchar) then .quoted (Quoted.encode s) else .token s

@[simp] theorem decode_encode (s) : (encode s).decode = s := by
  unfold encode
  split <;> simp [decode]

theorem valid_encode (h : ∀ b ∈ s, fieldOctet b) : (encode s).Valid := by
  rw [encode]
  split
  · exact (Quoted.preferred_encode h).valid
  · simpa [Valid, Token] using (by assumption : ¬(s.isEmpty || !(s.all tchar)) = true)

theorem Valid.fieldValue {v : ParameterValue} (h : v.Valid) : FieldValue v.spell := by
  cases v with
  | token => exact Token.fieldValue h
  | quoted => exact Quoted.Valid.fieldValue h

end ParameterValue

namespace Media

private def slot (a : Octets × Octets) : Slot :=
  { item := some ⟨a.1, .encode a.2⟩ }

/-- Style for an already decoded media type. The printer retains case
and the original parameter order, even for repeated names. -/
def encode (m : Media) : MediaType := ⟨m.toEssence, m.parameters.map slot⟩

@[simp] theorem decode_encode (m : Media) : m.encode.decode = m := by
  have body (ps : List (Octets × Octets)) :
      (Parameters.entries (ps.map slot)).map (fun p => (p.name, p.value.decode)) = ps := by
    induction ps with
    | nil => rfl
    | cons a as ih =>
      rw [List.map_cons]
      change (a.1, (ParameterValue.encode a.2).decode) :: _ = _
      rw [ParameterValue.decode_encode]
      exact congrArg (List.cons a) ih
  exact (Media.mk.injEq ..).mpr ⟨rfl, body _⟩

theorem Encodable.valid (h : Encodable m) : m.encode.Valid := by
  refine ⟨h.1, ?_⟩
  intro _ ha
  obtain ⟨a, mem, rfl⟩ := List.mem_map.mp ha
  obtain ⟨key, ok⟩ := h.2 _ mem
  simp [slot, Slot.Valid, OWS, Parameter.Valid, key, ParameterValue.valid_encode ok]

theorem Encodable.reads (h : Encodable m) : MediaType.Reads m.encode.spell m.encode :=
  ⟨h.valid, rfl⟩

theorem Encodable.represents (h : Encodable m) : Represents m.encode.spell m :=
  ⟨_, h.reads, decode_encode _⟩

theorem encodable_iff : Encodable m ↔ ∃ s, Represents s m := by
  constructor
  · exact fun h => ⟨_, h.represents⟩
  · rintro ⟨_, _, h, rfl⟩
    exact h.1.encodable

/-- A generated media type fits the field envelope as well as its own
grammar. A raw media-type derivation by itself need not have this property. -/
theorem Encodable.fieldValue (h : Encodable m) : FieldValue m.encode.spell := by
  have punct (b : UInt8) (vis : fieldVChar b) : FieldValue [b] := by
    simp [FieldValue, fieldOctet, vis]
  have suffix (ps : List (Octets × Octets))
      (ok : ∀ a ∈ ps, Token a.1 ∧ ∀ b ∈ a.2, fieldOctet b) :
      FieldValue (Parameters.spell (ps.map slot)) := by
    induction ps with
    | nil => simp [Parameters.spell, FieldValue]
    | cons a as ih =>
      obtain ⟨⟨key, value⟩, rest⟩ := List.forall_mem_cons.mp ok
      have v := (ParameterValue.valid_encode value).fieldValue
      have p := (punct 59 (by decide)).append
        (key.fieldValue.append ((punct 61 (by decide)).append v))
      simpa [slot, Slot.spell, Parameter.spell] using p.append (ih rest)
  exact h.1.1.fieldValue.append ((punct 47 (by decide)).append
    (h.1.2.fieldValue.append (suffix _ h.2)))

end Media
end Http
