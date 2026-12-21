# Weblib

**English** · [日本語](README.ja.md) · [Design principles](docs/principles.md)

Web standards in Lean 4. Each standard has a specification you can read, code you can run, and theorems relating the two.

## Greet someone

Run from the repository root with Lean 4.37.1.

```sh
lake exe greet <<'JSON'
[
  {"jsonrpc":"2.0","id":1,"method":"greet","params":{"name":"Shin"}},
  {"jsonrpc":"2.0","id":2,"method":"greet","params":{"name":""}},
  {"jsonrpc":"2.0","method":"greet","params":{}}
]
JSON
```

```json
[
  {"id":1,"jsonrpc":"2.0","result":"Hello, Shin"},
  {"error":{"code":-32602,"message":"Invalid params"},"id":2,"jsonrpc":"2.0"}
]
```

**Why two replies and only one greeting?** JSON-RPC keeps notifications silent. JSON Schema rejects the empty name. The [greeting function](examples/Greeting.lean) accepts a value with evidence that a name exists and has at least one character.

```lean
def greet (v : input.Valid) : String := "Hello, " ++ (name v).val
```

This example defines the input schema directly in Lean. To try a JSON Schema document, run [`lake exe validate`](docs/jsonschema/README.md).

## Where to start

| Standard | Specification | Implementation and proof |
| --- | --- | --- |
| [JSON-RPC 2.0](docs/jsonrpc/README.md) | [`Protocol.Exchange`](JsonRpc/Server/Defs.lean) relates an input to allowed replies | [`Server.compliant` and `serveIO_conforms`](JsonRpcLean/Conformance.lean) |
| [A fragment of JSON Schema Draft 2020-12](docs/jsonschema/README.md) | [`Schema.Satisfies`](JsonSchema/Schema.lean) describes which values meet a schema | [`validate_iff` and `check_iff`](JsonSchemaLean/Correctness.lean) |

`import Weblib` loads both specifications. Import either `JsonRpc` or `JsonSchema` independently, or use `JsonRpcLean` or `JsonSchemaLean` for the corresponding implementation and proofs. There are no external Lean package dependencies.

Weblib continues the history of [langify-org/jsonrpc](https://github.com/langify-org/jsonrpc). The Lake package is now `weblib`. JSON-RPC imports are unchanged. See [installation and migration](docs/jsonrpc/implementation.md).

## Installation

Add Weblib to the `lakefile.toml` of a Lean 4.37.1 project. Run `lake update weblib`, then `lake build` in a project that imports the library.

```toml
[[require]]
name = "weblib"
git = "https://github.com/langify-org/weblib.git"
rev = "0b30c6c27e25c2cd87b32cbf663adc734099a94c"
```

If the project already depends on `jsonrpc`, replace that package entry. Both packages supply the same JSON-RPC modules.

## Verify

```sh
lake build
bash tests/check.sh
```

The [checks](tests/check.sh) use Python 3.10 or later and download a [pinned upstream corpus](tests/jsonschema/upstream.json) on the first run. On Linux, `nix flake check` runs the checks as well.

Proofs establish statements about the Lean specifications. Reading the source standards, parsing JSON, compiling schemas, and running native code each require separate scrutiny. [Design principles and trust assumptions](docs/principles.md) explain what to review and how to check the boundaries.
