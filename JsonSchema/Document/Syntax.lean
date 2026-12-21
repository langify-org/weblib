import Uri.Grammar
import JsonSchema.Document.Vocabulary
import JsonSchema.FromText

namespace JsonSchema.Draft202012

/-- The URI checks default to the generic RFC 3986 productions. -/
structure Syntax where
  uri : String → Bool := Uri.isUri
  uriReference : String → Bool := Uri.isReference
  regex : String → Bool
  /-- Preloaded meta-schemas, keyed by dialect URI. No network lookup. -/
  metaSchemas : Fields := []
  formats : Option Formats := none

private def vocabularies (rules : Syntax) (inherited : List Vocabulary)
    (fields : Fields) (root : Bool) : Result (List Vocabulary) := do
  let some name := fields.lookup "$schema" | return inherited
  if !root && (fields.lookup "$id").isNone then throw (.invalid "$schema outside resource root")
  let .str uri := name | throw (.invalid "expected dialect URI")
  if uri == dialect then return Vocabulary.standard
  unless rules.uri uri do throw (.invalid "invalid dialect URI")
  let some (.obj metaFields) := rules.metaSchemas.lookup uri | throw (.unsupported uri)
  let some (.obj declarations) := metaFields.lookup "$vocabulary" | throw (.unsupported uri)
  Vocabulary.select rules.formats declarations

/-- An annotation records its original value. A checked assertion uses the
existing language of constraints. Schema positions are distinct from ordinary keyword data. -/
inductive Entry (S : Type) where
  | check (s : Schema)
  | format (name : String) (check : String → Bool)
  | annotation (value : Value)
  | data (value : Value)
  | child (s : S)
  | series (ss : List S)
  | named (fields : List (String × S))

inductive Document where
  | boolean (b : Bool)
  | object (entries : List (String × Entry Document))

abbrev Entries := List (String × Entry Document)

def Entries.data (es : Entries) (name : String) : Option Value :=
  match es.lookup name with
  | some (.data v) => some v
  | _ => none

def Entries.string (es : Entries) (name : String) : Option String :=
  match Entries.data es name with
  | some (.str s) => some s
  | _ => none

def Entries.child (es : Entries) (name : String) : Option Document :=
  match es.lookup name with
  | some (.child s) => some s
  | _ => none

def Entries.named (es : Entries) (name : String) : List (String × Document) :=
  match es.lookup name with
  | some (.named fs) => fs
  | _ => []

def Entries.series (es : Entries) (name : String) : List Document :=
  match es.lookup name with
  | some (.series ss) => ss
  | _ => []

def Document.entries : Document → Entries
  | .boolean _ => []
  | .object es => es

/-- Core §8.2.2. A named fragment starts with a letter or underscore. -/
def anchor (s : String) : Bool :=
  let first := fun c : Char => c.isAlpha || c == '_'
  match s.toList with
  | [] => false
  | c :: cs => first c && cs.all fun d => first d || d.isDigit || d == '-' || d == '.'

inductive Position where
  | single | array | object | data

def position : String → Position
  | "not" | "if" | "then" | "else" | "propertyNames" | "items" | "contains"
  | "additionalProperties" | "unevaluatedProperties" | "unevaluatedItems"
  | "contentSchema" => .single
  | "allOf" | "anyOf" | "oneOf" | "prefixItems" => .array
  | "properties" | "dependentSchemas" | "patternProperties" | "$defs" => .object
  | _ => .data

private def requireShape (ok : Bool) (v : Value) : Result (Entry Document) :=
  if ok then .ok (.data v) else .error (.invalid "invalid keyword value")

/-- Unknown keywords are annotations in the fixed dialect. Their values are opaque.
The optional compiler has a narrower, explicit support boundary. -/
def atomic (syntaxRules : Syntax) (key : String) (v : Value) : Result (Entry Document) := do
  match key with
  | "$id" | "$ref" | "$dynamicRef" | "$anchor" | "$dynamicAnchor" | "pattern" =>
    let .str s := v | throw (.invalid "expected string")
    requireShape (match key with
      | "$id" => syntaxRules.uriReference s && (!s.contains '#' || s.endsWith "#")
      | "$anchor" | "$dynamicAnchor" => anchor s
      | "pattern" => syntaxRules.regex s
      | _ => syntaxRules.uriReference s) v
  | "$vocabulary" =>
    let .obj fs := v | throw (.invalid "expected vocabulary declarations")
    requireShape (fs.all fun (uri, flag) =>
      syntaxRules.uri uri && (match flag with | .boolean _ => true | _ => false)) v
  | "$schema" => return .data v
  | "minContains" | "maxContains" | "title" | "description" | "default"
  | "examples" | "deprecated" | "readOnly" | "writeOnly" | "$comment" | "format"
  | "contentEncoding" | "contentMediaType" =>
    let _ ← leaf key v
    return .data v
  | _ =>
    match leaf key v with
    | .ok s => return .check s
    | .error (.unsupported _) => return .data v
    | .error e => throw e

/-- Visit all schema positions, even unselected branches and unreferenced
definitions. References are strings here and are followed only during evaluation. -/
private def readAt (rules : Syntax) (active : List Vocabulary) (root : Bool) : Value → Result Document
  | .boolean b => .ok (.boolean b)
  | .obj fields => do
    let current ← vocabularies rules active fields root
    let es ← fields.mapM fun p => do
      let entry : Result (Entry Document) := match _eq : p with
        | (key, x) => do
          unless Vocabulary.enabled current key do return .annotation x
          if key == "format" && current.contains .formatAssertion then
            let .str name := x | throw (.invalid "expected format name")
            let some check := rules.formats.bind (·.lookup name)
              | throw (.unsupported name)
            return .format name check
          match position key with
          | .single => return .child (← readAt rules current false x)
          | .array =>
            match _shape : x with
            | .arr vs => do
              if vs.isEmpty then throw (.invalid "expected a nonempty schema array")
              return .series (← vs.mapM fun v => readAt rules current false v)
            | _ => throw (.invalid "expected an array of schemas")
          | .object =>
            match _shape : x with
            | .obj fs => do
              let subs ← fs.mapM fun q => do
                if key == "patternProperties" && !rules.regex q.1 then
                  throw (.invalid "invalid property pattern")
                return (q.1, ← (readAt rules current false q.2).mapError (.member q.1))
              return .named subs
            | _ => throw (.invalid "expected an object of schemas")
          | .data => atomic rules key x
      return (p.1, ← entry.mapError (.member p.1))
    return .object es
  | _ => .error (.invalid "expected an object or boolean schema")
termination_by v => sizeOf v
decreasing_by
  all_goals
    have parent := field_smaller (show p ∈ fields by assumption)
    subst p
    try subst x
    first
    | exact parent
    | exact Nat.lt_trans (item_smaller (by assumption)) parent
    | exact Nat.lt_trans (field_smaller (by assumption)) parent

def read (rules : Syntax) : Value → Result Document :=
  readAt rules Vocabulary.standard true

def Describes (rules : Syntax) (text : String) (d : Document) : Prop :=
  ∃ v, InstanceOf text v ∧ read rules v = .ok d

theorem Describes.unique (a : Describes rules text d) (b : Describes rules text e) : d = e := by
  obtain ⟨_, h, p⟩ := a
  obtain ⟨_, k, q⟩ := b
  obtain rfl := h.unique k
  cases p.symm.trans q
  rfl

end JsonSchema.Draft202012
