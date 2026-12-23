# From bytes to a schema location

[Documentation](../README.md) · [日本語](addresses.ja.md) · [Map](README.md) · [Port ABNF](porting.md)

A slash in a JSON key must be distinguished from a path separator. Putting the key in a URI adds another encoding. This chapter recovers the key `京/a` one step at a time.

```json
{
  "$defs": { "京/a": { "type": "integer" } },
  "$ref": "#/$defs/%E4%BA%AC%7E1a"
}
```

It names a single key `京/a` inside `$defs`. The [working example](../../examples/JsonSchema/References.lean) accepts the integer `1` and rejects the Boolean `false`.

| Step | Observation | Standard |
| --- | --- | --- |
| Read a JSON string | `#/$defs/%E4%BA%AC%7E1a` | [RFC 8259 §7](https://www.rfc-editor.org/rfc/rfc8259.html#section-7) |
| Separate the URI components | Same resource, fragment `/$defs/%E4%BA%AC%7E1a` | [RFC 3986 §§3, 5](https://www.rfc-editor.org/rfc/rfc3986.html#section-5) |
| Decode percent escapes into bytes | `2F 24 64 65 66 73 2F E4 BA AC 7E 31 61` | [RFC 3986 §2.1](https://www.rfc-editor.org/rfc/rfc3986.html#section-2.1) |
| Read UTF-8 | `/$defs/京~1a` | [RFC 3629 §§3–4](https://www.rfc-editor.org/rfc/rfc3629.html#section-4) |
| Interpret a pointer as keys | `["$defs", "京/a"]` | [RFC 6901 §§4, 6](https://www.rfc-editor.org/rfc/rfc6901.html#section-6) |

The last row explains what the pointer denotes. The [schema index](../../Spec/JsonSchema/Document/References.lean) stores escaped paths ahead of time, so lookup need not walk the tree on each reference.

Order matters. Decoding `%7E1` first produces `~1`. Pointer decoding then places `/` inside one key. Replacing it directly with a slash before splitting would select two levels, `京` and `a`.

## UTF-8 grammar and Lean’s encoder

[The grammar](../../Spec/Utf8/Grammar.lean) groups bytes into sequences of one to four octets. The first byte alone is insufficient. After `ED`, the second cannot exceed `9F` without entering the surrogate range. After `F4`, a second byte above `8F` would exceed U+10FFFF. Other restrictions exclude overlong spellings.

```lean
import Weblib

example (b : ByteArray) :
    b.validateUTF8 = true ↔ Utf8.Valid b :=
  Utf8.validate_iff b

example (b : ByteArray) :
    Utf8.Valid b ↔ ∃ s : String, s.toUTF8 = b :=
  Utf8.valid_iff_encodes b
```

[`character`](../../Spec/Utf8.lean) identifies the language of a single character with the image of Lean's `Char` encoder. [`star_map_iff`](../../Spec/Abnf.lean) lifts that correspondence to arbitrary sequences. JSON Pointer uses the same lemma with character terminals.

[`Wire.valid`](../../Spec/JsonText/Wire.lean) gives the byte constraint on JSON interchange. [`parseBytes_invalid`](../../Decide/JsonTextDecide.lean) proves rejection of invalid UTF-8 by the reference parser. A JSON source spelling such as `"\uD800"` can still travel as ASCII. Whether that escape yields a scalar is a [later question](../json/README.md). A leading BOM also constitutes valid UTF-8. JSON's sender rule forbids it.

## URI syntax and relative resolution

The [generic grammar](../../Spec/Uri/Grammar.lean) has three related predicates.

`Reference` includes relative references. `Syntax` requires a scheme. Section 4.3 also excludes fragments from `Absolute`.

| Text | `Reference` | `Syntax` | `Absolute` |
| --- | --- | --- | --- |
| `../a` | yes | no | no |
| `x:#` | yes | yes | no |
| `x://a:65536/` | yes | yes | yes |
| `a b` | no | no | no |

[`resolve_iff`](../../Spec/Uri/Resolution.lean) characterizes resolution by the input grammars and five component equations in `Transform`. We choose strict resolution under §5.2.2. In particular, `http:g` specifies its own scheme even if the base uses `http`. Given a base query `?q`, an empty reference inherits it while `?` replaces it with an empty query.

[Decomposition](../../Spec/Uri/Components.lean) and [path processing](../../Spec/Uri/Path.lean) both use the escaped spelling. The first segment of `a%2Fb/../g` is the whole string `a%2Fb`. Even `%2e%2e` and `..` are distinct at this stage. `Path.normal` and `Path.idempotent` prove that no dot segments survive removal and that repeating it has no effect.

## Fragments and index entries

[Percent decoding](../../Spec/Uri/Percent.lean) runs once. `%252F` becomes `%2F`. The spelling `%FF` is a valid percent escape but its single octet is invalid UTF-8. It yields no [schema address](../../Spec/JsonSchema/Document/Address.lean). This does not establish that the instance is invalid.

[`Identifies.layout_iff`](../../Spec/JsonSchema/Document/Address.lean) describes the address using the grammar alone for component boundaries. Resolving `/.//new-host` against `x:/a` gives an authority-free path `//new-host`. Rendering it as `x://new-host` would introduce an authority, so `resolveAddress` returns `none`. For a fragment-only reference with an absolute base and valid fragment syntax, [`resolveAddress_pointer_iff`](../../Spec/JsonSchema/Document/References.lean) gives both directions. The address contains the encoded path exactly when `JsonPointer.decodeFragment` returns that path. This covers spellings such as `#/a%7E1b` as well as generated fragments.

[`fragment_roundtrip`](../../Spec/JsonPointer/Fragment.lean) recovers any path from its generated fragment. [`static_pointer`](../../Spec/JsonSchema/Document/References.lean) then shows that static resolution of that fragment agrees with direct lookup. Empty keys, `/`, `~`, `%` and non-ASCII characters require no extra assumptions.

```lean
import Weblib
open JsonSchema.Draft202012

example (abs : Uri.Absolute base) (path : List String)
    (index : Index) (scope : List String) :
    target resolveAddress index scope base ("#" ++ JsonPointer.fragment path) false =
      index.lookup (base, JsonPointer.encode path) :=
  static_pointer abs path
```

Here `false` selects static resolution. The result covers missing entries too. It leaves separate questions about the correspondence of indexing to generic tree traversal and the rebinding of dynamic anchors. The fragment interpretation also depends on the media type.

## Examples and proof scope

```sh
lake build Weblib JsonTextDecide JsonSchemaDecide
lake env lean examples/Utf8.lean
lake env lean examples/Uri.lean
lake env lean examples/JsonPointer.lean
lake env lean examples/JsonSchema/References.lean
```

- The [42 cases in RFC 3986 §5.4](../../examples/Uri.lean) check resolution results with `#guard`.
- The [published JSON Schema cases](../../Interop/JsonSchema/suite.mjs) exercise syntax for 47 URIs, 25 URI references and 34 JSON Pointers. Run these separately with `nix run .#jsonschema`.
- [Generated URI cases](../../Interop/Uri/Generate.lean) exercise the operations below. Run `nix develop .#uri -c lake test -- Uri`. See [peers and limits](../../Interop/README.md).

## Working with a URI

Import `UriDecide` and open `Uri`. For example, `parse "x://h:?"` keeps the colon in the authority and returns `some ""` for the query. Applying `parseAuthority` to `"h:"` gives a present empty port. RFC 3986 permits ports of any digit length.

[`port_iff`](../../Spec/Uri/Authority.lean) separates the empty case from a [nonempty ASCII decimal](../../Spec/Abnf/Decimal.lean). `build` preserves spelling. Under a scheme profile, `normalize` may drop `:` or `:00080` if 80 is the default. [A valid `:65536`](../../examples/Uri.lean) cannot pass `Contact` under any TCP policy.

| Operation | Guarantee |
| --- | --- |
| [`parse`, `build`](../../Decide/UriDecide/Parse.lean) | [`split_iff`](../../Spec/Uri/Partition.lean) identifies the unique layout derived from ABNF. Both successful operations round-trip. Construction rejects ambiguous layouts. |
| [`establish`](../../Decide/UriDecide/Base.lean) | Check the embedded base, enclosing base, last retrieval and fallback in order. A relative base needs an outer context. The result is absolute and fragment-free. |
| [`resolve`](../../Spec/Uri/Resolution.lean), [`resolveCompat`](../../Decide/UriDecide/Base.lean) | Strict or case-insensitive repeated-scheme handling. A resolved path can start with `//` without an authority. Pass components to `build` to check lossless serialization. |
| [`normalize`](../../Decide/UriDecide/Normalization.lean) | `generic` folds scheme and host case, canonicalizes escapes and removes dot segments. `%2F` stays escaped. A scheme profile may omit default ports, choose a default host and rewrite paths. |
| [`compareRefs`, `retrieval`](../../Decide/UriDecide/Comparison.lean) | Resolve each side against its own base. Exclude the fragment for retrieval. Protocol aliases require both access evidence and scheme authorization. A mismatch leaves resource identity open. A same-document action has no retrieval target. |

[Name handling](../../Spec/Uri/Names.lean) takes registration, IDNA mapping and media-type interpretation as inputs. An unknown literal format produces `unsupported`. [Application policies](../../Spec/Uri/Access.lean) separate display, publication, TCP filtering and backend decoding. Give them the actual numeric addresses, protocol delimiters, binary-data rules and storage restrictions. A display contains host and port only. The proofs cover those decisions for the supplied parameters. They do not establish the correctness of a registry, resolver, IDNA implementation or backend. No network operations are performed.

The default schema index uses string equality for resources. It does not cover all [RFC 3986 §6](https://www.rfc-editor.org/rfc/rfc3986.html#section-6) comparison strategies, scheme-specific rules, DNS, retrieval or IRIs. The index declines a rendering that would change the components. For example `x:/a` with `/.//new-host` would turn the path `//new-host` into an authority on reparsing.
