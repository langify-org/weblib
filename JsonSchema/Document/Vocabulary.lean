import JsonSchema.Document.Keywords

namespace JsonSchema.Draft202012

/-- Core §8.1. Vocabularies in the 2020-12 family supported by the model. -/
inductive Vocabulary where
  | core | applicator | unevaluated | validation | metadata | formatAnnotation
  | formatAssertion | content
  deriving DecidableEq, BEq

namespace Vocabulary

def standard : List Vocabulary :=
  [.core, .applicator, .unevaluated, .validation, .metadata, .formatAnnotation, .content]

def uri (v : Vocabulary) : String :=
  "https://json-schema.org/draft/2020-12/vocab/" ++ match v with
  | .core => "core"
  | .applicator => "applicator"
  | .unevaluated => "unevaluated"
  | .validation => "validation"
  | .metadata => "meta-data"
  | .formatAnnotation => "format-annotation"
  | .formatAssertion => "format-assertion"
  | .content => "content"

/-- Unsupported required vocabularies prevent processing. Unknown optional
ones are ignored. Core is implicit when omitted and may not be optional. -/
def select (fs : Fields) : Result (List Vocabulary) := do
  let known := .formatAssertion :: standard
  let selected ← fs.mapM fun (id, v) => do
    let .boolean required := v | throw (.invalid "expected vocabulary flag")
    if id == uri .core && !required then throw (.invalid "core must be required")
    let vocab := known.find? fun item => item.uri == id
    if required && vocab.isNone then throw (.unsupported id)
    return vocab
  return (.core :: selected.filterMap id).eraseDups

def enabled (active : List Vocabulary) : String → Bool
  | "$schema" | "$id" | "$ref" | "$dynamicRef" | "$anchor" | "$dynamicAnchor"
  | "$defs" | "$comment" | "$vocabulary" => true
  | "unevaluatedProperties" | "unevaluatedItems" => active.contains .unevaluated
  | "title" | "description" | "default" | "deprecated" | "readOnly" | "writeOnly"
  | "examples" => active.contains .metadata
  | "contentSchema" | "contentMediaType" | "contentEncoding" => active.contains .content
  | "format" => active.contains .formatAnnotation || active.contains .formatAssertion
  | "allOf" | "anyOf" | "oneOf" | "not" | "if" | "then" | "else" | "properties"
  | "prefixItems" | "items" | "contains" | "dependentSchemas" | "patternProperties"
  | "additionalProperties" | "propertyNames" => active.contains .applicator
  | _ => active.contains .validation

end Vocabulary
end JsonSchema.Draft202012
