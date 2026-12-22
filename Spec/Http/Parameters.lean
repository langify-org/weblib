import Http.Quoted

/-!
# Parameter spellings
RFC 9110 §§5.5 and 5.6.6. Keep the optional entry in every semicolon
slot, both whitespace spans and each quote and escape. The grammar
permits different allocations of the whitespace in `; ;`.
-/

namespace Http
open Matches

inductive ParameterValue where
  | token (s : Octets)
  | quoted (q : Quoted)
  deriving Repr, DecidableEq

namespace ParameterValue

def Valid : ParameterValue → Prop
  | .token t => Token t
  | .quoted q => q.Valid

def spell : ParameterValue → Octets
  | .token t => t
  | .quoted q => q.spell

/-- Compare values only after unquoting. Case matching is a separate,
parameter-specific operation. -/
def decode : ParameterValue → Octets
  | .token t => t
  | .quoted q => q.decode

theorem matches_iff : Matches (.ref "parameter-value") s ↔
    ∃ v : ParameterValue, v.Valid ∧ s = v.spell := by
  rw [rule "parameter-value" (.alt (.ref "token") (.ref "quoted-string")),
    alt_iff, matches_token, Quoted.matches_iff]
  constructor
  · rintro (h | ⟨q, ok, eq⟩)
    · exact ⟨.token s, h, rfl⟩
    · exact ⟨.quoted q, ok, eq⟩
  · rintro ⟨(_ | q), h, rfl⟩
    · exact .inl h
    · exact .inr ⟨q, h, rfl⟩

/-- Both forms can convey a token, including tokens with percent signs.
This does not perform any additional application decoding. -/
theorem quoted_token (h : Token t) :
    Valid (.quoted (Quoted.encode t)) ∧ decode (.quoted (Quoted.encode t)) = decode (.token t) :=
  ⟨(Quoted.preferred_encode h.fieldOctets).valid, Quoted.decode_encode _⟩

end ParameterValue

structure Parameter where
  name : Octets
  value : ParameterValue
  deriving Repr, DecidableEq

namespace Parameter

def Valid (p : Parameter) : Prop := Token p.name ∧ p.value.Valid

/-- No whitespace, including BWS, on either side of the equals sign. -/
def spell (p : Parameter) : Octets := p.name ++ 61 :: p.value.spell

theorem matches_iff : Matches (.ref "parameter") s ↔ ∃ p : Parameter, p.Valid ∧ s = p.spell := by
  have eq (w) : Matches (.range 61 61) w ↔ w = [61] := literal 61
  rw [rule "parameter" (.seq (.ref "parameter-name")
    (.seq (.range 61 61) (.ref "parameter-value")))]
  simp only [seq_iff, rule "parameter-name" (.ref "token"), matches_token, eq,
    ParameterValue.matches_iff]
  constructor
  · rintro ⟨k, _, hk, ⟨_, _, rfl, ⟨v, hv, rfl⟩, rfl⟩, rfl⟩
    exact ⟨⟨k, v⟩, ⟨hk, hv⟩, rfl⟩
  · rintro ⟨p, ⟨hk, hv⟩, rfl⟩
    exact ⟨_, _, hk, ⟨_, _, rfl, ⟨_, hv, rfl⟩, rfl⟩, rfl⟩

end Parameter

/-- One occurrence of the repeated block, even when no parameter follows. -/
structure Slot where
  before : Octets := []
  after : Octets := []
  item : Option Parameter := none
  deriving Repr, DecidableEq

namespace Slot

def Valid (a : Slot) : Prop :=
  OWS a.before ∧ OWS a.after ∧ ∀ p, a.item = some p → p.Valid

def spell (a : Slot) : Octets :=
  a.before ++ 59 :: (a.after ++ (a.item.toList.flatMap Parameter.spell))

theorem matches_iff (s) :
    Matches (.ref "parameter-slot") s ↔ ∃ a : Slot, a.Valid ∧ s = a.spell := by
  have semi (w) : Matches (.range 59 59) w ↔ w = [59] := literal 59
  rw [rule "parameter-slot" (.seq (.ref "ows") (.seq (.range 59 59)
    (.seq (.ref "ows") (.rep 0 (some 1) (.ref "parameter")))))]
  simp only [seq_iff, matches_ows, semi, opt_iff, Parameter.matches_iff]
  constructor
  · rintro ⟨x, _, hx, ⟨_, _, rfl, ⟨y, _, hy, h, rfl⟩, rfl⟩, rfl⟩
    rcases h with rfl | ⟨p, hp, rfl⟩
    · exact ⟨⟨x, y, none⟩, ⟨hx, hy, by simp⟩, rfl⟩
    · exact ⟨⟨x, y, some p⟩, ⟨hx, hy, by simpa⟩, by simp [spell]⟩
  · rintro ⟨⟨x, y, _ | p⟩, ⟨hx, hy, h⟩, rfl⟩
    · exact ⟨_, _, hx, ⟨_, _, rfl, ⟨_, _, hy, .inl rfl, rfl⟩, rfl⟩, rfl⟩
    · exact ⟨_, _, hx, ⟨_, _, rfl, ⟨_, _, hy, .inr ⟨p, h p rfl, rfl⟩, rfl⟩, rfl⟩,
        by simp [spell]⟩

end Slot

abbrev Parameters := List Slot

namespace Parameters

def Valid (slots : Parameters) : Prop := ∀ a ∈ slots, a.Valid

def spell (slots : Parameters) : Octets := slots.flatMap Slot.spell

def entries (slots : Parameters) : List Parameter := slots.filterMap Slot.item

def Reads (s : Octets) (slots : Parameters) : Prop := slots.Valid ∧ s = slots.spell

theorem matches_iff : Matches (.ref "parameters") s ↔ ∃ ps, Reads s ps := by
  rw [rule "parameters" (.rep 0 none (.ref "parameter-slot")), repeats_iff Slot.matches_iff]
  simp only [Abnf.Repeats.spells, Reads, Valid, spell]

theorem syntax_iff : Syntax "parameters" s ↔ ∃ ps, Reads s ps := matches_iff

theorem Valid.entries (h : Valid slots) (hp : p ∈ slots.entries) : p.Valid := by
  obtain ⟨a, ha, item⟩ := List.mem_filterMap.mp hp
  exact (h a ha).2.2 p item

end Parameters
end Http
