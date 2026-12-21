import Abnf
import JsonPointer
import JsonRpc
import JsonSchema
import JsonText
import Uri
import Utf8

/-!
# Weblib

Formal specifications and theorems for Web standards in Lean 4.

* `Abnf.Derives` gives finite derivations for grammar rules.
* `Uri.Resolves` relates an absolute base and a reference to their target.
* `Utf8.Valid` states the RFC 3629 byte grammar. `validate_iff` connects Lean.
* `JsonText.Text` relates a complete JSON text to its tree.
* `JsonText.Model` interprets trees for both consumers.
* `JsonPointer.Selects` relates a tree, a pointer string and its target.
* `JsonRpc.Protocol.TextExchange` describes the replies a server may send.
* `JsonSchema.Draft202012.Judgment` relates schema and instance texts.
* `JsonSchema.Schema.Satisfies` describes the instances a schema accepts.

This module imports only the theories. Each can also be imported separately.
-/
