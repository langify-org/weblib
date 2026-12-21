import JsonRpc
import JsonSchema
import JsonSchema.FromText
import JsonText

/-!
# Weblib

Formal specifications and theorems for Web standards in Lean 4.

* `JsonText.Text` relates a complete JSON text to its tree.
* `JsonRpc.Protocol.Exchange` describes the replies a server may send.
* `JsonSchema.Schema.Satisfies` describes the instances a schema accepts.
* `JsonSchema.InstanceOf` links JSON text and JSON Schema under an explicit policy.

This module imports only the theories. Each can also be imported separately.
-/
