import Abnf.Notation
import Utf8

/-! WHATWG HTML §9.2.5. The grammar is over Unicode scalar values.
The consumer's line rules in §9.2.6 resolve the CRLF ambiguity. -/
namespace Sse

/-- The MIME essence, after separating any parameters. -/
def MediaType (essence : String) : Prop := essence.toLower = "text/event-stream"

/- Adapted from WHATWG HTML §9.2.5, © WHATWG (Apple, Google, Mozilla,
Microsoft). The numeric classes are factored and core line rules reused.
See THIRD_PARTY_NOTICES.md, WHATWG HTML and Encoding. -/
def grammar : Abnf.Grammar := abnf% r#"
  stream     = [ %xFEFF ] *event
  event      = *(comment / field) ending
  comment    = ":" *content ending
  field      = 1*name [ ":" [ SP ] *content ] ending
  ending     = CRLF / CR / LF
  name       = %x0-9 / %xB-C / %xE-39 / %x3B-10FFFF
  content    = name / ":"
"#

def Syntax (s : String) : Prop := Abnf.Accepts grammar "stream" (s.toList.map Char.toNat)

/-- Producer conformance is stricter than error-tolerant consumption. -/
def Wire (bytes : ByteArray) : Prop :=
  ∃ s : String, s.toUTF8 = bytes ∧ Syntax s

theorem Wire.valid (h : Wire bytes) : Utf8.Valid bytes := by
  obtain ⟨s,enc,_⟩ := h
  exact (Utf8.valid_iff_encodes _).mpr ⟨_,enc⟩

end Sse
