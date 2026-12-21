# JSON-RPC reference implementation

[Specification](README.md) · [日本語](implementation.ja.md)

The [theory](README.md) permits any batch response order. The reference server processes calls and emits replies in input order. Compare the permutation in [`Protocol.Batch.ids`](../../JsonRpc/Batch/Permutation.lean) with the equality in [`Semantics.Batch.ids`](../../implementations/JsonRpcLean/Server/Laws.lean).

## A notification changes the next reply

Run the [example](../../examples/JsonRpc/Store.lean) from the repository root.

```sh
lake build JsonRpcLean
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

The `put` notification sends no reply. The next call reads its effect. The cell lives for one document.

## Use in another project

Follow the [Weblib installation instructions](../../README.md#installation). Projects using the previous `jsonrpc` package can keep their imports.

Replace `Message.request` with `Request.withId` and `Message.notification` with `Request.notification`. Update patterns from `.request` to `.withId`. The namespace stays `JsonRpc`.

| Purpose | Import |
| --- | --- |
| Protocol and theorems | `JsonRpc` |
| Codecs and round trips | `JsonRpcLean.Codec.Laws` |
| Reference server and conformance proof | `JsonRpcLean` |

```lean
import JsonRpcLean
open JsonRpc

def ping : Handler Id := fun call =>
  match call.method, call.params with
  | "ping", none => .ok (.str "pong")
  | "ping", _ => .error .invalidParams
  | _, _ => .error .methodNotFound

#eval serve ping r#"{"jsonrpc":"2.0","id":null,"method":"ping"}"#
#eval serve ping r#"{"jsonrpc":"2.0","method":"ping"}"#
```

The first request has ID `null`. The notification has no ID and returns `none`. Send no bytes in that case.

## Proof boundaries

- The [codec proofs](../../implementations/JsonRpcLean/Codec/Correctness.lean) show that decoding requests and responses is equivalent to the field predicates.
- [`Server.compliant`](../../implementations/JsonRpcLean/Conformance.lean) proves conformance for a pure handler. The handler determines ordinary outcomes. This implementation provides no `rpc.` extensions and returns −32601 for reserved requests.
- [`serveIO_correct`](../../implementations/JsonRpcLean/Server/IO.lean) accounts for state transitions and output with one trace. Each call catches `IO.Error` and continues from the state reached at the throw.
- [`serveIO_conforms`](../../implementations/JsonRpcLean/Conformance.lean) derives a permitted reply from that execution and relates it to the output string through [`Printed`](../../implementations/JsonRpcLean/Wire/Printed.lean). The general extension theorem concerns permitted replies only. Effects may differ.

Review the correspondence between the standard and the predicates. The proofs rely on Lean's IO model, JSON parser, field lookup, string escaping and integer formatting. The [printing proof](../../implementations/JsonRpcLean/Wire/Render.lean) leaves text round trips open. Method semantics, external termination, native execution, transport and delivery remain outside the guarantee.

## Verification

```sh
lake build JsonRpcLean
lake env lean --stdin <<'LEAN'
import JsonRpcLean
#print axioms JsonRpc.Protocol.Batch.ids
#print axioms JsonRpc.Server.compliant
#print axioms JsonRpc.serveIO_conforms
#print axioms JsonRpc.serveIO_correct
LEAN
bash tests/check.sh
```

The [interop check](../../tests/jsonrpc/interop.py) reads native output in Python, covering decimals, Unicode and control characters.

The [check script](../../tests/check.sh) checks the Ping proof and audits the axioms of the main theorems. On a mismatch with the Python model it reports a seed and a reduced batch. Replay with a seed such as `bash tests/check.sh 42`.

On Linux, use `nix develop` for the shell and `nix flake check` for the example and interoperability check. When upgrading Lean, update [lean-toolchain](../../lean-toolchain) and the `lean-nixpkgs` revision in [flake.nix](../../flake.nix), run `nix flake lock`, then run `lake clean` once in the new shell.
