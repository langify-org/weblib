import JsonSchema.Document.Keywords

namespace JsonSchema.Draft202012

/-- Validation §§7.2.2–7.3. All standard formats apply to strings. -/
def standardFormats : List String :=
  ["date-time", "date", "time", "duration", "email", "idn-email", "hostname",
   "idn-hostname", "ipv4", "ipv6", "uri", "uri-reference", "iri", "iri-reference",
   "uuid", "uri-template", "json-pointer", "relative-json-pointer", "regex"]

/-- A provider must cover every standard name and reject some string for
each recognized format. Agreement with the individual RFCs is external. -/
structure Formats where
  lookup : String → Option (String → Bool)
  complete : ∀ name ∈ standardFormats, (lookup name).isSome
  rejects : ∀ name check, lookup name = some check → ∃ s, check s = false

/-- A separate proof obligation for each formalized format. The provider's
coverage and nontriviality requirements alone cannot imply this property. -/
def Formats.Implements (provider : Formats) (name : String) (meaning : String → Prop) : Prop :=
  ∃ check, provider.lookup name = some check ∧ ∀ s, check s = true ↔ meaning s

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
def select (formats : Option Formats) (fs : Fields) : Result (List Vocabulary) := do
  let known := if formats.isSome then .formatAssertion :: standard else standard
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
