import JsonPointer.Grammar
import Abnf.Decision

/-! draft-handrews-relative-json-pointer-01 §3. The leading count has
exactly the spelling of an RFC 6901 array index. A location and its
ancestors are needed for evaluation, but not for syntax. -/
namespace JsonPointer.Relative
open Abnf

def grammar : Grammar :=
  ("relative-json-pointer", .seq (.ref "array-index")
    (.alt (.ref "json-pointer") (.range '#'.toNat '#'.toNat))) :: JsonPointer.grammar

def Syntax (s : String) : Prop :=
  Accepts grammar "relative-json-pointer" (s.toList.map Char.toNat)

def isPointer (s : String) : Bool :=
  check grammar "relative-json-pointer" 16 (by decide +kernel) (s.toList.map Char.toNat)

theorem isPointer_iff : isPointer s = true ↔ Syntax s := check_iff

end JsonPointer.Relative
