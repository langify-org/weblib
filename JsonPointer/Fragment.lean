import JsonPointer.Token
import Uri.Percent

/-! RFC 6901 §6. A fragment is a pointer only for media types that
specify this interpretation. The payload here excludes its leading '#'. -/
namespace JsonPointer

def fragment (path : List String) : String := Uri.Percent.fragment (encode path)

def decodeFragment (payload : String) : Option (List String) :=
  if Uri.isFragment payload then (Uri.Percent.decode payload).bind decode else none

/-- The payload matches §3.5 of RFC 3986. Percent decoding yields the
UTF-8 representation of the escaped pointer, prior to token unescaping. -/
def Fragment (payload : String) (path : List String) : Prop :=
  Uri.Fragment payload ∧ ∃ bs, Uri.Percent.Decodes payload.toList bs ∧
    (encode path).toUTF8 = bs.toByteArray

theorem decodeFragment_iff : decodeFragment payload = some path ↔ Fragment payload path := by
  unfold decodeFragment Fragment
  rw [← Uri.Percent.decode_iff, ← Uri.isFragment_iff]
  split <;> simp_all [Option.bind_eq_some_iff, decode_iff]

theorem fragment_roundtrip (path : List String) : decodeFragment (fragment path) = some path :=
  decodeFragment_iff.mpr ⟨Uri.Percent.valid_fragment _,
    Uri.Percent.decode_iff.mp (Uri.Percent.roundtrip _)⟩

theorem fragment_injective (eq : fragment p = fragment q) : p = q :=
  Option.some.inj ((fragment_roundtrip p).symm.trans
    ((congrArg decodeFragment eq).trans (fragment_roundtrip q)))

end JsonPointer
