import JsonSchema.Output
import JsonSchema.Formats
import JsonSchema.Conformance
import JsonSchema.Object

/-!
# JSON Schema Draft 2020-12

* `Draft202012.Judgment` relates schema and instance texts to a verdict.
* `Draft202012.Flag` describes a minimal JSON output for that verdict.
* `Schema.Satisfies` is the normalized predicate on instances.
* `Value.equivalent_iff` characterizes its observations.
* `Conforms` specifies a total Boolean validator over normalized schemas.

Executable decision procedures (`↔`) are in `JsonSchemaDecide`.
-/
