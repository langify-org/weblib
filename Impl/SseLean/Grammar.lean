import Sse.Grammar
import Abnf.Decision

namespace Sse

def mediaType (essence : String) := essence.toLower == "text/event-stream"

theorem mediaType_iff : mediaType s ↔ MediaType s := by simp [mediaType,MediaType]

def isStream (s : String) : Bool :=
  Abnf.check grammar "stream" 64 (by decide +kernel) (s.toList.map Char.toNat)

theorem isStream_iff : isStream s ↔ Syntax s := Abnf.check_iff

def validWire (bytes : ByteArray) := (String.fromUTF8? bytes).any isStream

theorem validWire_iff : validWire bytes ↔ Wire bytes := by
  simp only [validWire, Option.any_eq_true, Utf8.decode_iff, isStream_iff, Wire]

end Sse
