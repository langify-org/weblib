import HttpDecide.Agreement
import HttpDecide.Date

/-!
# From an intended type to a recipient
RFC 9110 §§5.6.6–7 and 8.3. Generate and deliver a media declaration,
then use a fixed profile for comparison keys. The clock in the date example
is explicit. No default locale, system clock or decoding is assumed.
-/

namespace Representation
open Http

theorem deliver (added : ContentType.insert m fs = some gs)
    (decode : Section → Octets → Option Octets) (decoded : decode gs.headers coded = some data)
    (fallback : ContentType.Fallback) (inspect : Octets → Option Media) :
    ContentType.present fallback decode inspect gs.headers (.enclosed coded) =
      some ⟨.declared m, some data⟩ := by
  have sent := (ContentType.insert_iff.mp added).1
  rw [ContentType.present_iff, sent.delivery_iff]
  exact ⟨⟨_, decoded, rfl⟩, trivial⟩

/-- Suppose a library exposes a comma-SP projection. When the first
occurrence is already valid, parsing that projection will reject every
repetition. One must retain the lines to distinguish *why* it failed. -/
theorem rejects_join (many : lookupAll ContentType.name s = a :: b :: more)
    (first : ContentType.parseValue a = some m)
    (join : commaSP (a :: b :: more) = some joined) :
    ContentType.parseValue joined = none := by
  have sel := lookupAll_iff.mp many
  have combined : Combined ContentType.name s joined := ⟨_, sel, (commaSP_iff.mp join).joined⟩
  cases result : ContentType.parseValue joined with
  | none => rfl
  | some n =>
    have indicated := (ContentType.combined_iff sel (ContentType.parseValue_iff.mp first).commas
      combined).mp (ContentType.parseValue_iff.mp result)
    exact (ContentType.repeated_not_indicated sel indicated).elim

private def value (s : String) := ContentType.parseValue (bytes s)
private def key (s : String) := (value s).map (Media.key .standard)

-- Same comparison key despite different syntax, case and order.
#guard (key "text/html;a=x;charset=utf-8").isSome
#guard key "Text/HTML ; Charset=\"UTF-8\"; A=x" == key "text/html;a=x;charset=utf-8"
#guard key "text/html;a=X" != key "text/html;a=x"
#guard key "multipart/mixed;Boundary=Ab" != key "multipart/mixed;boundary=ab"

-- A missing parameter, a quoted empty value and duplicates are distinct.
#guard key "a/b" != key "a/b;x=\"\""
#guard key "a/b;x=u" != key "a/b;x=u;X=u"
#guard (value "a/b;charset=z;CHARSET=z").isSome
#guard ((value "a/b;charset=z;CHARSET=z").bind Media.charset).isNone
#guard (ContentType.rewrite .standard (bytes "a/b;x=u;X=u")).isNone

-- Closing OWS of an empty slot must be excluded before field evaluation.
#guard (parseMedia (bytes "a/b; ")).isSome && (value "a/b; ").isNone
#guard (value "a/b;").isSome
#guard (value "a/b;x= u").isNone

private def declarations (xs : List String) : Section :=
  xs.map fun s => ⟨ContentType.name, bytes s⟩

-- A comma inside closed quotes is data. An *inserted* comma can
-- become data if the first line ends in an unterminated quoted-string.
#guard (value "a/b;x=\",\\\"\"").isSome
#guard (value "a/b;x=\",\\\"\", a/c").isNone
#guard (value "a/b;x=\"").isNone && (value "\"").isNone && (value "a/b;x=\", \"").isSome

-- Whole-line agreement is a diagnostic. Strict delivery still declines.
private def repeated := declarations ["bad", "A/B;z=1;y=a", "a/b;Y=\"a\";Z=1"]
#guard ContentType.agree .standard repeated == value "A/B;z=1;y=a"
#guard (ContentType.generated {headers := repeated}).isNone

-- First and last agree with each other. The middle line differs.
#guard (ContentType.agree .standard (declarations ["a/b", "a/c", "a/b"])).isNone
#guard (ContentType.agree .standard (declarations ["a/b;x=\"", "\""])).isNone
#guard (ContentType.agree .standard (declarations [])).isNone

private def late : Fields := {trailers := [⟨ContentType.name, bytes "text/plain"⟩]}
#guard Fields.repetition (fun _ => []) .standard late
#guard (ContentType.generated late).isNone
#guard (ContentType.insert ContentType.octetStream late).isNone

-- Exactly fifty years is admissible. One second later uses the latest
-- matching past year. This check precedes verification of the weekday.
private def clock : Timestamp := ⟨2026, 1, 2, 3, 4, 5⟩
private def short (sec : Nat) : Date.Parts := ⟨.rfc850, 1, ⟨76, 1, 2, 3, 4, sec⟩⟩

#guard Date.year Date.upcoming clock (short 5) == some 2076
#guard Date.year Date.upcoming clock (short 6) == some 1976

private def ordinary : Timestamp.LeapTable := fun _ _ _ => .ordinary
private def read (v : String) := Date.parse ordinary Date.upcoming clock (bytes v)

#guard read "Sunday, 06-Nov-94 08:49:37 GMT" == some ⟨1994,11,6,8,49,37⟩
#guard (read "Sun Nov  6 08:49:37 1994").bind (Date.render ordinary) ==
  some (bytes "Sun, 06 Nov 1994 08:49:37 GMT")
#guard (read "Sun, 06 Nov 1994 08:49:37 gmt").isNone
#guard (read "Thu, 29 Feb 2024 00:00:00 GMT").isSome
#guard (read "Fri, 29 Feb 2025 00:00:00 GMT").isNone

-- Suppose an upstream adapter recognizes a spelling with a numeric
-- UTC offset. The recovered instant must still fit the UTC calendar.
private def fallback (raw : Octets) : Option Timestamp :=
  if raw == bytes "6 Nov 1994 08:49:37 +0000" then some ⟨1994,11,6,8,49,37⟩
  else if raw == bytes "29 Feb 2025 00:00:00 +0000" then some ⟨2025,2,29,0,0,0⟩
  else none

private def recover := Date.robust ordinary Date.upcoming clock fallback

#guard (recover (bytes "6 Nov 1994 08:49:37 +0000")).bind (Date.render ordinary) ==
  some (bytes "Sun, 06 Nov 1994 08:49:37 GMT")
#guard (recover (bytes "29 Feb 2025 00:00:00 +0000")).isNone
#guard Date.robust ordinary Date.upcoming clock (fun _ => some clock)
  (bytes "Sun Nov  6 08:49:37 1994") == some ⟨1994,11,6,8,49,37⟩

end Representation
