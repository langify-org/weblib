# jsonrpc

**English** · [日本語](README.ja.md)

A [JSON-RPC 2.0](https://www.jsonrpc.org/specification) codec and server in Lean 4. The library processes one JSON document at a time. You supply the methods and the transport. No external Lean packages are required.

## Two calls, one reply

With Lean 4.35.0 (see [lean-toolchain](lean-toolchain)), run the [example](Examples.lean) from this checkout.

```sh
lake build
lake exe store <<'JSON'
[
  {"jsonrpc":"2.0","method":"put","params":["hello"]},
  {"jsonrpc":"2.0","method":"get","id":7}
]
JSON
```

```json
[{"id":7,"jsonrpc":"2.0","result":"hello"}]
```

The first call has no ID. It writes to the cell and sends no reply. The second reads the new value. The cell lives for one document.

This distinction runs through the proofs. [`Batch.calls` and `Batch.ids`](JsonRpc/Server/Laws.lean) describe two different lists. Here the calls are `[put, get]` and the response IDs are `[7]`. Both equalities preserve order and multiplicity, even when IDs repeat.

## Use it in a project

Add the dependency to `lakefile.toml`, then run `lake update jsonrpc` and `lake build`.

```toml
[[require]]
name = "jsonrpc"
git = "https://github.com/langify-org/jsonrpc.git"
rev = "fa4dbc0bb30417d9536f81bdf80910f7dbd350fe"
```

```lean
import JsonRpc
open JsonRpc

def ping : Handler Id := fun call =>
  match call.method, call.params with
  | "ping", none => .ok (.str "pong")
  | "ping", _ => .error .invalidParams
  | _, _ => .error .methodNotFound

#eval serve ping r#"{"jsonrpc":"2.0","id":null,"method":"ping"}"#
#eval serve ping r#"{"jsonrpc":"2.0","method":"ping"}"#
```

The first evaluation returns a response with ID `null`. The second returns `none`. Send **no bytes** for `none`. A JSON `null` result is a value and still needs a response.

| Entry point | Input and output |
| --- | --- |
| [`Message.decode`, `Response.decode`](JsonRpc/Codec.lean) | One `Lean.Json` value to a typed message or response. Both types have `encode`. |
| [`dispatch`](JsonRpc/Server/Protocol.lean) | Parsed JSON to an optional JSON reply in the handler's monad. |
| [`serve`](JsonRpc/Server/Protocol.lean) | Complete text to optional text. Effects follow the handler's monad. |
| [`serveIO`](JsonRpc/Server/IO.lean) | An `IO` handler and complete text to `BaseIO (Option String)`. Catches `IO.Error` per call so the batch can continue. |

## What Lean proves

Start with [`serveIO_correct`](JsonRpc/Server/IO.lean). Here is its statement.

```lean
theorem serveIO_correct (invoke : Handler IO) (wire : String) (s : Void IO.RealWorld) :
    let out := serveIO invoke wire s
    ∃ t, Spec.IOTrace invoke s t out.state ∧ Spec.exchange wire t out.val
```

One trace `t` must explain **both** the handler's state transitions and the server's output. Each entry pairs a call with its result. The proof uses this trace without keeping a runtime log. If a method throws an `IO.Error`, the next call starts from the state reached at the throw. There is no rollback.

Read the [exchange specification](JsonRpc/Server/Specification.lean) from the inside out.

1. `Evaluation` says which calls reach the handler and how results become protocol outcomes.
2. `Item` relates each input to its calls and at most one response, including its ID.
3. `Batch` concatenates these traces and responses in input order.
4. `document` distinguishes a single object, an empty batch and a nonempty batch. `exchange` connects this to parsed input and printed output.

| Review question | Specification | Implementation and proof |
| --- | --- | --- |
| Which objects are accepted? | [Types](JsonRpc/Basic.lean) · [Field predicates](JsonRpc/Specification.lean) | [Codec](JsonRpc/Codec.lean) · [Both directions of decoding](JsonRpc/Correctness.lean) · [Round trips](JsonRpc/Laws.lean) |
| Which methods run? | [Method errors](JsonRpc/Server/Method.lean) · [Execution rules](JsonRpc/Server/Runs.lean) | [Server](JsonRpc/Server/Protocol.lean) · [`dispatch_correct`, `serve_correct`](JsonRpc/Server/Correctness.lean) |
| What leaves the server? | [`Printed`](JsonRpc/Specification.lean) · [`exchange`](JsonRpc/Server/Specification.lean) | [Renderer](JsonRpc/Wire.lean) · [IO theorem](JsonRpc/Server/IO.lean) · [Pure server, ID and silence laws](JsonRpc/Server/Laws.lean) |

## Protocol choices

The reference is [JSON-RPC 2.0 §§4–6 and §8](https://www.jsonrpc.org/specification).

- Names are case-sensitive. Extra members are ignored. Parameters may be omitted, positional or named. A scalar or explicit `null` in `params` makes the request invalid.
- String, numeric and null IDs are preserved as JSON values. The standard discourages null and fractional IDs. Numeric spelling may change. Error codes must be integral, so `1.0` is accepted and `1.5` is rejected.
- A response contains exactly one of `result` and `error`. Absent `error.data` and explicit `null` are distinct.
- An empty batch yields one error object. In a nonempty batch each malformed element, including a nested array, gets its own error. Only a valid notification or a nonempty batch of valid notifications produces silence.

| Code | Who selects it |
| --- | --- |
| `-32700` | Lean's parser rejects the document. The server replies with a null ID. |
| `-32600` | The server rejects a malformed request or empty batch, with a null ID. |
| `-32601` | The method is unavailable. The server reserves `rpc.*` and implements no extensions. Other names reach the handler. |
| `-32602` | The handler rejects the arguments for a known method. |
| `-32603` | The handler reports an internal failure, or `serveIO` catches a method exception. |
| Custom | `Fault.server` requires a code from −32099 through −32000. `Fault.application` requires a code outside −32768 through −32000. |

## Trust and verification

Review the correspondence between the standard and the Lean predicates. The theorems use Lean's model of IO, `Json.parse`, object lookup, string escaping and integer formatting. [`Wire.render_correct`](JsonRpc/Wire.lean) proves the output follows the recursive printing rules. Parser conformance and a text-level parse/print round trip remain outside the proof.

The application owns method semantics and parameter validation. The generic server follows the effects of its monad. The IO theorem covers returned values and `IO.Error` in Lean's model. Native execution, termination of external methods, resource limits, transport framing and delivery remain outside the guarantee.

```sh
lake build
lake env lean --stdin <<'LEAN'
import JsonRpc
#print axioms JsonRpc.serveIO_correct
#print axioms JsonRpc.serveIO_silent
#print axioms JsonRpc.Spec.Batch.calls
#print axioms JsonRpc.Spec.Batch.ids
LEAN
```

These theorems use only `propext`, `Classical.choice` and `Quot.sound`. For a separate [interoperability check](tests/interop.py), run `lake build store` and `python3 tests/interop.py`. Python reads native output containing exact decimals, Unicode and control characters, including the `0e-100` case that Lean 4.35's default printer renders as invalid JSON.
