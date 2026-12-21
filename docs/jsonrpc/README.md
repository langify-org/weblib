# JSON-RPC 2.0

[Documentation](../README.md) · [日本語](README.ja.md) · [Design decisions](design.md) · [Reference implementation](implementation.md)

JSON-RPC sends a method name and arguments as JSON. Both entries below ask for the same operation. Only the first requires a reply.

```json
[
  {"jsonrpc":"2.0","method":"ping","id":1},
  {"jsonrpc":"2.0","method":"ping"}
]
```

The second entry omits `id`, making it a notification. The server may perform the work but must stay silent about its result.

**When does a server send no response at all?** Together, [§4.1](https://www.jsonrpc.org/specification#notification) and [§6](https://www.jsonrpc.org/specification#batch) give an exact answer. The input must be a single notification or a nonempty batch consisting entirely of notifications.

```lean
import JsonRpc
open JsonRpc

example {api : Methods} {server : Option Lean.Json → Option Lean.Json}
    (h : Compliant api server) (input : Option Lean.Json) :
    server input = none ↔ Protocol.notificationsOnly input :=
  h.silent input
```

[`Protocol.Exchange`](../../Spec/JsonRpc/Server/Defs.lean) relates inputs and permitted outputs under a method contract `api`. A server is `Compliant` if this relation holds for every input. The [theorem](../../Spec/JsonRpc/Server/Laws.lean) above applies without inspecting how the server runs.

| Input | Permitted output |
| --- | --- |
| `{"jsonrpc":"2.0","method":"ping"}` | Silence, since this is a notification |
| `{"jsonrpc":"2.0","method":"ping","id":null}` | A response with `id` equal to `null` |
| `{}` or `[]` | Error `-32600`. A missing ID alone does not make a notification |
| Parse failure | Error `-32700` |

## Read by clause

| [Specification](https://www.jsonrpc.org/specification) | Definition | Consequence |
| --- | --- | --- |
| §4 Request, §4.1 Notification | [`Spec.request`](../../Spec/JsonRpc/Request.lean) | `request_unique` gives at most one interpretation of a request |
| §5 Response, §5.1 Error | [`Spec.response`](../../Spec/JsonRpc/Response.lean) | Result and error are exclusive. `response_unique` gives at most one interpretation |
| §6 Batch | [`Protocol.Batch`](../../Spec/JsonRpc/Batch/Defs.lean) | [`Batch.permute` and `Batch.ids`](../../Spec/JsonRpc/Batch/Permutation.lean) allow reordering while preserving ID multiplicities |
| §8 Extensions | [`Methods.permits`](../../Spec/JsonRpc/Extensions.lean) | [Conditions for replacing extensions](../../Spec/JsonRpc/Server/Extensions.lean) |

[`Compliant.correlated`](../../Spec/JsonRpc/Server/Laws.lean) guarantees that a single request with an ID receives a reply with that same ID and a permitted outcome. Each method needs its own contract. [Ping](../../examples/JsonRpc/Ping.lean) starts with the requirement that ping without parameters return pong.

## Reasoning about texts

[`Protocol.TextExchange api s reply`](../../Spec/JsonRpc/FromText.lean) relates a request text to an optional response text. `TextExchange.silent` characterizes silence. For a single request carrying an ID, `TextExchange.correlated` guarantees the same ID and a permitted outcome in the response.

Under the shared [JSON receiver policy](../json/README.md), `readInput_iff` relates an exact parser to three possible cases.

| Text | `readInput` | Meaning |
| --- | --- | --- |
| `{` | `some none` | Malformed JSON. `TextExchange.parse_error` gives `-32700` |
| `{"id":1,"id":2}` | `none` | Grammatical, outside this receiver policy. No error code assigned |
| `null` | `some (some .null)` | A JSON value with invalid request shape, yielding `-32600` |

`RequestId.Recommended` separates the [§4](https://www.jsonrpc.org/specification#request_object) recommendations from admissible IDs, which include null and fractional numbers. Weblib additionally preserves the `JsonNumber` representation, distinguishing `1` and `1.0`. This stronger choice still allows changes in spelling. `decimal_exact` proves numerical preservation and `number_denotes` gives a text for every `JsonNumber`.

## Scope of the proof

In `Exchange`, input `none` represents a parse failure and output `none` represents silence. JSON `null` is a value on either side. [`Compliant.textExchange`](../../Spec/JsonRpc/FromText.lean) lifts a server proof given an exact parser, a recognized input and a rendering that denotes the output. The existing server uses `Lean.Json.parse` and a separate `Printed` relation. Its proof does not establish these additional premises or network delivery.

A silent server can still update state. `Exchange` constrains the input and reply. Execution order and state transitions need separate claims. The [reference implementation](implementation.md) shows a notification changing the next reply and explains the assumptions behind the proofs.
