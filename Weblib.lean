import Abnf
import Abnf.Source
import FullDate
import Uuid
import JsonPointer.Relative
import JsonPointer
import JsonPointer.Derived
import JsonRpc
import JsonSchema
import JsonText
import Uri
import Http
import Sse
import Utf8

/-!
# Weblib

Formal specifications and theorems for Web standards in Lean 4.

* `Abnf.Derives` gives finite derivations for grammar rules.
* `Abnf.Source.Reads` relates strict ABNF source to its definitions.
* `Abnf.Codec.parse_iff` relates typed parsing to those derivations.
* `JsonPointer.Derived.agree` connects generated syntax to decoded keys.
* `FullDate.Represents` relates a date string to a calendar day.
* `Uuid.Syntax` describes the plain UUID spelling.
* `JsonPointer.Relative.Syntax` adds a level count to JSON Pointer syntax.
* `Uri.Resolves` relates an absolute base and a reference to their target.
* `Http.Combines` selects field lines in order, including the Set-Cookie exception.
* `Sse.Interprets` relates stream bytes to event tasks and retry settings.
* `Utf8.Valid` states the RFC 3629 byte grammar. `validate_iff` connects Lean.
* `JsonText.Text` relates a complete JSON text to its tree.
* `JsonText.Model` interprets trees for both consumers.
* `JsonPointer.Selects` relates a tree, a pointer string and its target.
* `JsonRpc.Protocol.TextExchange` describes the replies a server may send.
* `JsonSchema.Draft202012.Judgment` relates schema and instance texts.
* `JsonSchema.Schema.Satisfies` describes the instances a schema accepts.

This module imports only the theories. Each can also be imported separately.
-/
