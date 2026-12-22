import Http.Layout

/-!
# From media type syntax to data
RFC 9110 §§5.6.6, 8.3–8.3.2. Case, optional parameter slots and quotes
belong to syntax. Decoding leaves every name and value in encounter
order. The registry supplies additional constraints separately.
-/

namespace Http
open Matches

structure Essence where
  type : Octets
  subtype : Octets
  deriving Repr, DecidableEq

def Essence.Valid (e : Essence) : Prop := Token e.type ∧ Token e.subtype

def Essence.fold (e : Essence) : Essence := ⟨foldCase e.type, foldCase e.subtype⟩

@[simp] theorem Essence.fold_fold (e : Essence) : e.fold.fold = e.fold := by simp [fold]

/-- §8.3.1. Surface syntax including both sides of every semicolon. -/
structure MediaType extends Essence where
  parameters : Parameters := []
  deriving Repr, DecidableEq

/-- The ordered parameter values after unquoting. This is still before
case normalization, deduplication or application-specific treatment. -/
structure Media extends Essence where
  parameters : List (Octets × Octets) := []
  deriving Repr, DecidableEq

namespace MediaType

def Valid (m : MediaType) : Prop := m.toEssence.Valid ∧ m.parameters.Valid

def spell (m : MediaType) : Octets := m.type ++ 47 :: (m.subtype ++ m.parameters.spell)

def Reads (s : Octets) (m : MediaType) : Prop := m.Valid ∧ s = m.spell

/-- One layout per word. The grammar itself admits other derivations. -/
def Parsed (s : Octets) (m : MediaType) : Prop := Reads s m ∧ m.parameters.Packed

def pack (m : MediaType) := {m with parameters := m.parameters.pack}

def decode (m : MediaType) : Media :=
  ⟨m.toEssence, m.parameters.entries.map fun p => (p.name, p.value.decode)⟩

/-- This bridge checks the *whole* production, including the slash and
any trailing unpopulated slots. -/
theorem matches_iff : Matches (.ref "media-type") s ↔ ∃ m, Reads s m := by
  have slash (x) : Matches (.range 47 47) x ↔ x = [47] := literal 47
  rw [rule "media-type" (.seq (.ref "type") (.seq (.range 47 47)
    (.seq (.ref "subtype") (.ref "parameters"))))]
  simp only [seq_iff, rule "type" (.ref "token"), rule "subtype" (.ref "token"),
    matches_token, slash, Parameters.matches_iff]
  constructor
  · rintro ⟨t, _, ht, ⟨_, _, rfl, ⟨u, _, hu, ⟨ps, ok, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    exact ⟨⟨⟨t, u⟩, ps⟩, ⟨⟨ht, hu⟩, ok⟩, rfl⟩
  · rintro ⟨m, ⟨⟨ht, hu⟩, ok⟩, rfl⟩
    exact ⟨_, _, ht, ⟨_, _, rfl, ⟨_, _, hu, ⟨_, ok, rfl⟩, rfl⟩, rfl⟩, rfl⟩

theorem syntax_iff : Syntax "media-type" s ↔ ∃ m, Reads s m := matches_iff

theorem contentType_iff : Syntax "Content-Type" s ↔ ∃ m, Reads s m :=
  (rule "content-type" (.ref "media-type")).trans matches_iff

theorem Reads.packed (h : Reads s m) : Parsed s m.pack :=
  ⟨⟨⟨h.1.1, h.1.2.pack⟩, by simp [pack, spell, h.2]⟩, Parameters.packed_pack _⟩

theorem Reads.split (a : Reads s m) (b : Reads s n) :
    m.toEssence = n.toEssence ∧ m.parameters.spell = n.parameters.spell := by
  have slash (x) : Stops tchar (47 :: x) := .cons (by decide)
  obtain ⟨type, rest⟩ := (slash _).unique (slash _) a.1.1.1.2 b.1.1.1.2
    (show m.type ++ _ = n.type ++ _ from a.2.symm.trans b.2)
  obtain ⟨subtype, slots⟩ := a.1.2.stops.unique b.1.2.stops a.1.1.2.2 b.1.1.2.2
    (List.cons.inj rest).2
  exact ⟨(Essence.mk.injEq ..).mpr ⟨type, subtype⟩, slots⟩

theorem Parsed.unique (a : Parsed s m) (b : Parsed s n) : m = n := by
  obtain ⟨e, rest⟩ := a.1.split b.1
  have pars := a.2.unique b.2 a.1.1.2 b.1.1.2 rest
  cases m; cases n
  exact MediaType.mk.injEq .. |>.mpr ⟨e, pars⟩

/-- All readings agree on the ordered data, even before choosing a layout. -/
theorem Reads.decode_eq (a : Reads s m) (b : Reads s n) : m.decode = n.decode := by
  obtain ⟨e, rest⟩ := a.split b
  have pars := Parameters.Reads.entries (ps := m.parameters) (qs := n.parameters)
    ⟨a.1.2, rfl⟩ ⟨b.1.2, rest⟩
  rw [decode, decode, e, pars]

end MediaType

namespace Media

def Represents (s : Octets) (d : Media) : Prop := ∃ m, MediaType.Reads s m ∧ m.decode = d

theorem Represents.unique (a : Represents s x) (b : Represents s y) : x = y := by
  obtain ⟨_, hx, rfl⟩ := a
  obtain ⟨_, hy, rfl⟩ := b
  exact hx.decode_eq hy

/-- Necessary and sufficient for the common syntax. In particular a
quoted value may be empty, but its name may not. -/
def Encodable (m : Media) : Prop :=
  m.toEssence.Valid ∧ ∀ a ∈ m.parameters, Token a.1 ∧ ∀ b ∈ a.2, fieldOctet b

/-- RFC 6838 §4.3 disallows repeating a parameter. Check that constraint
separately, before dropping any ignored parameters. -/
def UniqueNames (m : Media) : Prop := (m.parameters.map (foldCase ∘ Prod.fst)).Nodup

end Media
end Http
