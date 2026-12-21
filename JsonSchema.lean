import JsonSchema.Conformance
import JsonSchema.Object

/-!
# JSON Schema Draft 2020-12

A reference-free fragment. Start with `JsonSchema.Schema.Satisfies` for the
predicate on instances and `JsonSchema.Value.equivalent_iff` for the observations
it permits. `JsonSchema.Conforms` specifies a total Boolean validator over
normalized schemas. The optional implementation is in `JsonSchemaLean`.
-/
