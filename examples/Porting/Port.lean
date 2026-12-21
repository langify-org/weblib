import Abnf.Notation
import Abnf.Witness
import Std.Http.Data.URI

/-! RFC 3986 §3.2.3 has no digit bound in its generic port rule.
A socket port has a different domain. Pin the observed Std boundary. -/
namespace Port

def grammar : Abnf.Grammar := abnf% "port = *DIGIT"

example : Abnf.Accepts grammar "port" ("65536".toList.map Char.toNat) := by
  apply Abnf.witness 10
  decide +kernel

example : ∀ port : UInt16, port.toNat ≠ 65536 := by
  intro port
  have := port.toNat_lt
  omega

-- Observations of the actual URI parser on this pinned Lean toolchain.
#guard (Std.Http.URIReference.parse? "x://example.com:65535/").isSome
#guard (Std.Http.URIReference.parse? "x://example.com:65536/").isNone

end Port
