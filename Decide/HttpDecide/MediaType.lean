import Http.MediaSyntax
import HttpDecide.Parameters

/-!
# Media type parsing
RFC 9110 §§5.6.6 and 8.3–8.3.1. Fail on any malformed suffix. This
parser covers the raw production. Field value extraction happens first
when a caller supplies the whole Content-Type header.
-/

namespace Http

def parseMediaType (s : Octets) : Option MediaType := do
  let (t, afterSlash) ← tokenBefore 47 s
  let (u, rest) ← scanToken afterSlash
  let ps ← Parameters.parse rest
  return ⟨⟨t, u⟩, ps⟩

theorem parseMediaType_iff : parseMediaType s = some m ↔ MediaType.Parsed s m := by
  simp [parseMediaType, Option.bind_eq_some_iff, tokenBefore_iff (d := 47) (by decide),
    scanToken_iff, Parameters.parse_iff]
  constructor
  · rintro ⟨t, _, ⟨ht, rfl⟩, u, _, ⟨hu, _, rfl⟩, ps, ⟨⟨ok, rfl⟩, aligned⟩, rfl⟩
    exact ⟨⟨⟨⟨ht, hu⟩, ok⟩, rfl⟩, aligned⟩
  · rintro ⟨⟨⟨⟨ht, hu⟩, ok⟩, rfl⟩, aligned⟩
    exact ⟨_, _, ⟨ht, rfl⟩, _, _, ⟨hu, ok.stops, rfl⟩, _, ⟨⟨ok, rfl⟩, aligned⟩, rfl⟩

theorem parseMediaType_accepted : (parseMediaType s).isSome ↔ Syntax "media-type" s := by
  rw [MediaType.syntax_iff, Option.isSome_iff_exists]
  exact ⟨fun ⟨m, h⟩ => ⟨m, (parseMediaType_iff.mp h).1⟩,
    fun ⟨_, h⟩ => ⟨_, parseMediaType_iff.mpr h.packed⟩⟩

theorem parseMediaType_rejected : parseMediaType s = none ↔ ¬ Syntax "Content-Type" s := by
  rw [MediaType.contentType_iff, ← MediaType.syntax_iff, ← parseMediaType_accepted]
  cases parseMediaType s <;> simp

open MediaType in
/-- The linear scanner agrees on every input with the grammar-derived
parser, including rejection. Packing is only needed to assign OWS
between consecutive semicolons. No unquoting happens in this step. -/
theorem parseMediaType_eq_derived (s : Octets) :
    parseMediaType s = (syntaxTree.parse (s.map UInt8.toNat)).map (pack ∘ fromTree) := by
  cases h : syntaxTree.parse (s.map UInt8.toNat) with
  | none =>
    apply parseMediaType_rejected.mpr
    rw [contentType_iff, ← syntax_iff, Syntax, Abnf.Accepts, ← syntaxTree.parse_iff, h]
    decide
  | some v =>
    apply parseMediaType_iff.mpr
    rw [renderOctets_parse h]
    exact (fromTree_reads v).packed

/-- Preserve the complete spelling, including redundant escapes. -/
theorem parseMediaType_lossless (h : parseMediaType s = some m) : m.spell = s :=
  (parseMediaType_iff.mp h).1.2.symm

/-- Ordered unquoted values. Leave all duplicates available for checking. -/
def parseMedia (s : Octets) : Option Media := (parseMediaType s).map MediaType.decode

theorem parseMedia_iff : parseMedia s = some d ↔ Media.Represents s d := by
  rw [parseMedia, Option.map_eq_some_iff]
  constructor
  · rintro ⟨m, h, rfl⟩
    exact ⟨m, (parseMediaType_iff.mp h).1, rfl⟩
  · rintro ⟨m, h, rfl⟩
    exact ⟨_, parseMediaType_iff.mpr h.packed, h.packed.1.decode_eq h⟩

end Http
