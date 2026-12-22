import Abnf.Notation
import Abnf.Codec

/-!
# HTTP field syntax on octets
RFC 9110 (June 2022), §§5.1, 5.5–5.6.7 and 8.3–8.3.1.
The common grammar starts at extracted field values. Versions can have
different framing and rules on the surrounding whitespace. The list extension
has its own semantics in `Http.Lists`.
-/

namespace Http

/-- Wire data, including octets that are invalid in UTF-8. -/
abbrev Octets := List UInt8

/-- For writing examples and ASCII constants. No decoding assumption is
made about a field containing the resulting bytes. -/
def bytes (s : String) : Octets := s.toUTF8.data.toList

/-- ASCII only. The caller determines whether the field, parameter or
particular parameter value is case-insensitive. -/
def foldCase (xs : Octets) : Octets := xs.map UInt8.toAsciiLower

/- Derived from IETF RFC 9110. Factor the shared alphabets, expose
the repeated blocks, and group adjacent terminals into ranges.
Copyright (c) 2022 IETF Trust and the persons identified as authors of the code.
All rights reserved.

Redistribution and use in source and binary forms, with or without modification,
is permitted pursuant to, and subject to the license terms contained in, the
Revised BSD License set forth in Section 4.c of the IETF Trust’s Legal Provisions
Relating to IETF Documents (https://trustee.ietf.org/license-info). -/
def grammar : Abnf.Grammar := abnf% r##"
  field-name    = token
  field-value   = *field-content
  field-content = field-vchar [ 1*field-octet field-vchar ]
  field-vchar   = VCHAR / obs-text
  field-octet   = WSP / field-vchar
  obs-text      = %x80-FF
  token         = 1*tchar
  tchar         = %x21 / %x23-27 / %x2A-2B / %x2D-2E / DIGIT
                / ALPHA / %x5E-60 / %x7C / %x7E
  OWS           = *WSP
  RWS           = 1*WSP
  BWS           = OWS

  quoted-string = DQUOTE *quoted-unit DQUOTE
  quoted-unit   = qdtext / quoted-pair
  qdtext        = WSP / %x21 / %x23-5B / %x5D-7E / obs-text
  quoted-pair   = %x5C field-octet
  comment       = %x28 *comment-unit %x29
  comment-unit  = ctext / quoted-pair / comment
  ctext         = WSP / %x21-27 / %x2A-5B / %x5D-7E / obs-text

  parameters      = *parameter-slot
  parameter-slot  = OWS %x3B OWS [ parameter ]
  parameter       = parameter-name %x3D parameter-value
  parameter-name  = token
  parameter-value = token / quoted-string
  type            = token
  subtype         = token
  media-type      = type %x2F subtype parameters
  Content-Type    = media-type

  HTTP-date     = IMF-fixdate / obs-date
  IMF-fixdate   = day-name %x2C SP date1 SP time-of-day SP GMT
  day-name      = %s"Mon" / %s"Tue" / %s"Wed" / %s"Thu"
                / %s"Fri" / %s"Sat" / %s"Sun"
  day-name-l    = %s"Monday" / %s"Tuesday" / %s"Wednesday" / %s"Thursday"
                / %s"Friday" / %s"Saturday" / %s"Sunday"
  date1         = day SP month SP year
  day           = 2DIGIT
  month         = %s"Jan" / %s"Feb" / %s"Mar" / %s"Apr" / %s"May" / %s"Jun"
                / %s"Jul" / %s"Aug" / %s"Sep" / %s"Oct" / %s"Nov" / %s"Dec"
  year          = 4DIGIT
  GMT           = %s"GMT"
  time-of-day   = hour %x3A minute %x3A second
  hour          = 2DIGIT
  minute        = 2DIGIT
  second        = 2DIGIT
  obs-date      = rfc850-date / asctime-date
  rfc850-date   = day-name-l %x2C SP date2 SP time-of-day SP GMT
  date2         = day %x2D month %x2D 2DIGIT
  asctime-date  = day-name SP date3 SP time-of-day SP year
  date3         = month SP ( 2DIGIT / ( SP 1DIGIT ))
"##

/-- §2.1. A complete derivation, without imposing an order on alternatives. -/
def Matches (e : Abnf.Expr) (xs : Octets) : Prop :=
  Abnf.Derives grammar e (xs.map UInt8.toNat)

/-- The raw ABNF language. Even an HTTP-date or Content-Type derivation
can still fail a calendar or media type requirement. -/
def Syntax (name : String) (xs : Octets) : Prop :=
  Abnf.Accepts grammar name (xs.map UInt8.toNat)

open Abnf

/-- A local check on terminals. Check the entire grammar once, so a
recursive reference needs no bound on the depth of its derivation. -/
private def byteRanges : Expr → Bool
  | .empty | .ref _ => true
  | .range _ hi => hi < 256
  | .alt a b | .seq a b => byteRanges a && byteRanges b
  | .rep _ _ e => byteRanges e

private theorem bounded (all : g.all (fun r => byteRanges r.2))
    (h : Derives g e w) (safe : byteRanges e) : ∀ b ∈ w, b < 256 := by
  induction h with
  | empty => simp
  | range _ hi =>
    simp [byteRanges] at safe
    simpa using Nat.lt_of_le_of_lt hi safe
  | @ref name e xs found _ ih =>
    have mem : (name, e) ∈ g := by
      obtain ⟨_, _, rfl, _⟩ := List.lookup_eq_some_iff.mp found
      simp
    exact ih (List.all_eq_true.mp all _ mem)
  | left _ ih => exact ih (Bool.and_eq_true_iff.mp safe).1
  | right _ ih => exact ih (Bool.and_eq_true_iff.mp safe).2
  | seq _ _ left right =>
    have ⟨a, b⟩ := Bool.and_eq_true_iff.mp safe
    exact List.forall_mem_append.mpr ⟨left a, right b⟩
  | rep parts _ _ _ ih =>
    intro b mem
    obtain ⟨xs, m, inside⟩ := List.mem_flatten.mp mem
    exact ih _ m safe b inside

/-- §2.1. Every derivable word of every named HTTP rule fits exactly
in octets. This includes recursive comments and ambiguous productions. -/
theorem grammar_octets (h : Derives grammar (.ref name) w) :
    (w.map UInt8.ofNat).map UInt8.toNat = w := by
  have small := bounded (g := grammar) (by decide +kernel) h rfl
  rw [List.map_map, List.map_congr_left (f := UInt8.toNat ∘ UInt8.ofNat) (g := id)
    (fun b mem => show (UInt8.ofNat b).toNat = b by
      simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (small b mem)])]
  exact List.map_id _

/-- Use the printer derived by `Abnf.codec` directly on the wire. -/
def renderOctets (c : Codec grammar (.ref k)) (v : c.Value) : Octets :=
  (c.render v).map UInt8.ofNat

@[simp] theorem renderOctets_word (c : Codec grammar (.ref k)) (v : c.Value) :
    (renderOctets c v).map UInt8.toNat = c.render v := grammar_octets (c.valid v)

theorem renderOctets_parse {c : Codec grammar (.ref k)} {v : c.Value}
    (h : c.parse (xs.map UInt8.toNat) = some v) : xs = renderOctets c v := by
  simp [renderOctets, c.render_parse h, Function.comp_def]

theorem syntax_render_iff (c : Codec grammar (.ref (canonical name))) :
    Syntax name s ↔ ∃ v, s = renderOctets c v := by
  rw [Syntax, Accepts, ← c.render_iff]
  constructor
  · rintro ⟨v, eq⟩
    exact ⟨v, by simp [renderOctets, eq, Function.comp_def]⟩
  · rintro ⟨v, rfl⟩
    exact ⟨v, (renderOctets_word c v).symm⟩

end Http
