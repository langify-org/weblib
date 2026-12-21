# Weblib

**English** · [日本語](README.ja.md) · [Documentation](docs/README.md) · [Design principles](docs/principles.md)

**Weblib is a Lean 4 library of rules from Web standards including JSON, JSON Schema and JSON-RPC.** Try a concrete example alongside the original text, or use the definitions to prove a property of your own implementation.

## An example with dates

Both `2024-02-29` and `2025-02-29` have the right number of digits for a year, month and day. Only 2024 was a leap year.

```lean
import FullDate

#eval FullDate.isValid "2024-02-29"  -- true
#eval FullDate.isValid "2025-02-29"  -- false
```

Weblib calls the spelling rule `Shape` and the calendar condition `Valid`. [Leap days](docs/standards/date.md) explains how to read these results and prove that every valid date has the required shape.

## Explore the standards

- **[JSON](docs/json/README.md)** · What does the parser preserve when two keys have the same name?
- **[JSON Schema](docs/jsonschema/README.md)** · Why can an object pass validation when a field listed in `properties` is missing?
- **[JSON-RPC](docs/jsonrpc/README.md)** · How many replies does a batch containing notifications require?

The [subject index](docs/README.md) links each topic to the clauses covered, the Lean definitions and proofs, and any reference implementations. Each chapter describes the assumptions and limits of the results.

## Get started

In a Lean 4.37.1 project, add this dependency to `lakefile.toml` and run `lake update weblib`.

```toml
[[require]]
name = "weblib"
git = "https://github.com/langify-org/weblib.git"
rev = "2d6223ec7c2b074bba227d643db3ff4f4e435371"
```

Save the example above as `DateExample.lean` and run `lake lean DateExample.lean`. Use `import Weblib` for all specifications or import an individual subject such as `FullDate`. There are no external Lean package dependencies.

From a checkout, run `lake test -- spec` to check the specifications and proofs. See [porting a standard](docs/standards/porting.md) and [running external comparisons](Interop/README.md).
