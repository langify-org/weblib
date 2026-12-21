import JsonSchema.Document.Vocabulary
import JsonPointer.Grammar
import Uri.Grammar

/-! Validation §7.3. Checks whose agreement with their respective
grammars has been proved. This is a partial collection. An assertion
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
  [⟨"uri", Uri.Syntax, Uri.isUri, fun _ => Uri.isUri_iff⟩,
   ⟨"uri-reference", Uri.Reference, Uri.isReference, fun _ => Uri.isReference_iff⟩,
   ⟨"json-pointer", JsonPointer.Syntax, JsonPointer.isPointer, fun _ => JsonPointer.isPointer_iff⟩]

end JsonSchema.Draft202012
