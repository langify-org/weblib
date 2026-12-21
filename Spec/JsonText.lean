import JsonText.Conformance
import JsonText.Representation
import JsonText.Interoperability
import JsonText.Model
import JsonText.Wire

/-!
# JSON (RFC 8259)

* `JsonText.Text s v` relates a complete text to its tree. `Text.unique` shows
  that this fixes the tree, including repeated names and unpaired escapes.
* `Value.UniqueNames` and `Value.ScalarStrings` are independent restrictions.
* `Wire` specifies UTF-8 interchange. `AcceptsWithin` and `Generates` describe
  acceptance and output obligations. `ExactParser` asks for more.

* `Model` interprets trees for both `JsonSchema.FromText` and `JsonRpc.FromText`.
* `representable` gives a text witness for every tree.
-/
