# Trace citations between standards

[Documentation](../README.md) · [Map](README.md) · [日本語](references.ja.md) · [Snapshot](references.json) · [Generator and search](../../tools/References.lean)

Trace citations from JSON Schema Core to UTF-8 in the local snapshot. Run the following at the repository root. All three commands work offline.

```sh
bash tools/run-lean.sh tools/References.lean check
bash tools/run-lean.sh tools/References.lean core rfc3629
bash tools/run-lean.sh tools/References.lean rfc6901
```

The first command checks the snapshot. The second prints a shortest path.

```text
core JSON Schema Core 2020-12 §15
norm → rfc6901 JavaScript Object Notation (JSON) Pointer
norm → rfc3629 UTF-8, a transformation format of ISO 10646
```

Each `norm` denotes a normative reference. The last command lists references and version metadata for the intermediate document, RFC 6901. Other IDs include `rpc`, `validation` and `rfc8259`.

## Scope

Retrieved 2026-12-21. The roots are [RFC 8259 §14](https://www.rfc-editor.org/rfc/rfc8259.html#section-14), [Core §15](https://json-schema.org/draft/2020-12/json-schema-core#section-15), [Validation §11](https://json-schema.org/draft/2020-12/json-schema-validation#section-11) and [JSON-RPC 2.0 §§1–2](https://www.jsonrpc.org/specification). [Relative JSON Pointer](https://datatracker.ietf.org/doc/html/draft-handrews-relative-json-pointer-01#section-11) uses the cited draft -01.

| Relation | Collection and traversal |
| --- | --- |
| `norm` | 654 normative references. We transcribed both Schema bibliographies and the draft. For RFCs, recursively follow [Datatracker](https://datatracker.ietf.org/api/v1/doc/relateddocument/?source__name=rfc8259) `refnorm` records. Add RFC 8259's ECMA-404, IEEE 754 and Unicode manually |
| `cites` | 2 explicit RPC references to RFCs 4627 and 2119. RPC has no split bibliography |
| `series` | 51 STD/BCP memberships at retrieval time from the [RFC Index](https://www.rfc-editor.org/rfc-index.xml). This does not imply a historical citation of every constituent |
| `info`, `updated-by`, `obsoleted-by` | Record these for review without following them |

Traversal of the first three relations to a fixed point gives **222 nodes (185 RFCs) and 707 edges**. This includes aliases and cycles. For instance RFCs 6530 and 6531 refer to one another. A literal translation to Lean imports would introduce a cycle.

Other standards stop at the manually reviewed boundary above. Older bibliographies may be indexed as `refinfo` even for definitions needed in a clause. RFC 3339 §5.6 uses ABNF, for instance. Conversely a path to publication procedures adds no obligations to the definition of a date.

## Refresh

Refreshing uses curl and XMLStarlet from `nix develop`. Queries and checks require only Lean.

Only `bash tools/run-lean.sh tools/References.lean update` uses the network. Review [`roots.json`](../../tools/roots.json) against the originals when editions or bibliographies change. Inspect the diff, update the counts and record the retrieval date. Refreshing bibliographic metadata does not change any specification adopted in Lean.
