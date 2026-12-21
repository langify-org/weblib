import JsonSchema.Document.Vocabulary
import FullDate
import JsonPointer.Relative
import Uuid
import Uri.Grammar

/-! Validation §7.3. Checks whose agreement with their respective
definitions has been proved. This is a partial collection. An assertion
dialect still needs a complete provider for all standard names. -/
namespace JsonSchema.Draft202012

structure StringFormat where
  name : String
  meaning : String → Prop
  test : String → Bool
  correct : ∀ s, test s = true ↔ meaning s

/-- Evidence about the provider follows from a single lookup equality. -/
theorem StringFormat.implements (f : StringFormat) {provider : Formats}
    (h : provider.lookup f.name = some f.test) : provider.Implements f.name f.meaning :=
  ⟨_, h, f.correct⟩

def provedFormats : List StringFormat :=
  [⟨"date", FullDate.Valid, FullDate.isValid, fun _ => FullDate.isValid_iff⟩,
   ⟨"uuid", Uuid.Syntax, Uuid.isUuid, fun _ => Uuid.isUuid_iff⟩,
   ⟨"uri", Uri.Syntax, Uri.isUri, fun _ => Uri.isUri_iff⟩,
   ⟨"uri-reference", Uri.Reference, Uri.isReference, fun _ => Uri.isReference_iff⟩,
   ⟨"json-pointer", JsonPointer.Syntax, JsonPointer.isPointer, fun _ => JsonPointer.isPointer_iff⟩,
   ⟨"relative-json-pointer", JsonPointer.Relative.Syntax, JsonPointer.Relative.isPointer,
     fun _ => JsonPointer.Relative.isPointer_iff⟩]

end JsonSchema.Draft202012
