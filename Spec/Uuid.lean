import Abnf.Notation
import Abnf.Decision

/-! RFC 4122 §3, as cited by JSON Schema 2020-12. RFC 9562 §4 keeps
this textual layout. The variant and version fields are opaque here. -/
namespace Uuid
open Abnf

def grammar : Grammar := abnf% r#"
uuid = 4hexOctet "-" 2hexOctet "-" 2hexOctet "-" 2hexOctet "-" 6hexOctet
hexOctet = HEXDIG HEXDIG
"#

def Syntax (s : String) : Prop := Accepts grammar "uuid" (s.toList.map Char.toNat)

def isUuid (s : String) : Bool :=
  check grammar "uuid" 32 (by decide +kernel) (s.toList.map Char.toNat)

theorem isUuid_iff : isUuid s = true ↔ Syntax s := check_iff

end Uuid
