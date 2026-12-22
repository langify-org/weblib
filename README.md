# Weblib

[日本語](README.ja.md) · [Documentation](docs/README.md) · [Apache-2.0](LICENSE)

**A Mathlib for the Web.** *From bytes to browsers.*

Weblib is a Lean 4 library of definitions and theorems for Web standards. Our long-term goal is to formalize every standard that makes the Web work, so developers can reuse those proofs when verifying their applications.

## Motivation

Suppose you've proved in Lean that a booking system never accepts a date in the past. How did you get the date in that proof from the bytes your client sent?

Say you decode the request body as [UTF-8 (RFC 3629)](Spec/Utf8.lean) and read a date in [RFC 3339’s `full-date` format](docs/standards/date.md). The string `2025-02-29` has the right shape, but there was no such day. Extending the guarantee back to the wire takes specifications and proofs for decoding and calendar validation too.

Very little of that work depends on what your application does. Mathematicians can prove a theorem without first defining the natural numbers. We'd like to verify a Web application without first formalizing the same RFCs all over again.

## How far does Weblib aim to go?

When a browser loads `<img src="../logo.svg">`, which URL does it request, and when can it reuse a cached response? A proof would have to combine rules from HTML, URL, Fetch and HTTP caching. We want to make it possible to answer questions like this across standards in Lean.

Our [authentication, authorization and session targets](docs/progress/targets.md#identity) follow the same idea. A booking site decides who can cancel a reservation. Other sites can reuse the rule for checking whether an ID Token lists their client ID among its intended audiences (`aud`).

You can already use [ABNF grammars](docs/standards/abnf.md), [URI reference resolution](docs/standards/addresses.md), [UTF-8 validation](Spec/Utf8.lean), [server-sent event parsing](docs/standards/sse.md) and the [JSON grammar](docs/json/README.md) in Lean. The table lists selected [long-term targets](docs/progress/targets.md) by standards body or project.

| Organization or project | Selected specifications |
| --- | --- |
| IETF · Internet Standards | [IPv6 RFC 8200](https://www.rfc-editor.org/rfc/rfc8200.html) · [TCP RFC 9293](https://www.rfc-editor.org/rfc/rfc9293.html) · [DNS RFC 1034](https://www.rfc-editor.org/rfc/rfc1034.html) / [RFC 1035](https://www.rfc-editor.org/rfc/rfc1035.html) |
| IETF · HTTP | [HTTP Semantics RFC 9110](https://www.rfc-editor.org/rfc/rfc9110.html) · [Caching RFC 9111](https://www.rfc-editor.org/rfc/rfc9111.html) · [HTTP/1.1 RFC 9112](https://www.rfc-editor.org/rfc/rfc9112.html) · [HTTP/2 RFC 9113](https://www.rfc-editor.org/rfc/rfc9113.html) |
| IETF · QUIC | [QUIC RFC 9000](https://www.rfc-editor.org/rfc/rfc9000.html) · [HTTP/3 RFC 9114](https://www.rfc-editor.org/rfc/rfc9114.html) |
| IETF · OAuth and JOSE | [OAuth 2.0 RFC 6749](https://www.rfc-editor.org/rfc/rfc6749.html) · [PKCE RFC 7636](https://www.rfc-editor.org/rfc/rfc7636.html) · [OAuth security RFC 9700](https://www.rfc-editor.org/rfc/rfc9700.html) · [JWT RFC 7519](https://www.rfc-editor.org/rfc/rfc7519.html) |
| OpenID Foundation | [OpenID Connect Core 1.0](https://openid.net/specs/openid-connect-core-1_0.html) · [FAPI 2.0 Security Profile](https://openid.net/specs/fapi-security-profile-2_0-final.html) |
| FIDO Alliance | [CTAP 2.2](https://fidoalliance.org/specs/fido-v2.2-ps-20250714/fido-client-to-authenticator-protocol-v2.2-ps-20250714.html) |
| WHATWG | [URL](https://url.spec.whatwg.org/) · [Fetch](https://fetch.spec.whatwg.org/) · [HTML](https://html.spec.whatwg.org/multipage/) · [DOM](https://dom.spec.whatwg.org/) |
| W3C | [WebAuthn Level 3](https://www.w3.org/TR/2026/REC-webauthn-3-20260825/) · [CSS Syntax Level 3](https://www.w3.org/TR/css-syntax-3/) · [CSS Cascade Level 4](https://www.w3.org/TR/css-cascade-4/) · [WebAssembly Core 2](https://www.w3.org/TR/wasm-core-2/) |
| Ecma International · TC39 | [ECMAScript 2025 (ECMA-262)](https://tc39.es/ecma262/2025/) · [Intl (ECMA-402)](https://tc39.es/ecma402/2025/) |
| Unicode Consortium | [Unicode 17.0](https://www.unicode.org/versions/Unicode17.0.0/) |
| OpenAPI Initiative | [OpenAPI 3.1.1](https://spec.openapis.org/oas/v3.1.1.html) |
| GraphQL Specification Project | [GraphQL September 2025](https://spec.graphql.org/September2025/) |

See [how we select targets](policy/scope.md) and [which parts are already formalized](#milestones).

## Example · Combining JSON-RPC 2.0 and JSON Schema

The [greeting server](examples/README.md) illustrates how to use two standards in one application. [JSON-RPC 2.0](https://www.jsonrpc.org/specification) specifies the structure of calls and replies. The application uses [JSON Schema 2020-12](docs/jsonschema/README.md) to constrain the arguments.

The `greet` method takes an object with exactly one field, `name`, whose value is a nonempty string.

```lean
def greet (v : input.Valid) : String := "Hello, " ++ (name v).val
```

When `input.check` succeeds, it returns a value paired with a proof that the value satisfies the schema. That pair has type `input.Valid`. [Greeting.hasName](examples/Greeting.lean) proves that every such value contains a `name` string of length at least one. There's no missing-key case to handle in `greet`.

This theorem starts with a validated value. A separate theorem about the [JSON-RPC reference server](docs/jsonrpc/implementation.md) shows that its replies are allowed by the protocol. That theorem still relies on `Lean.Json.parse` to interpret the incoming text.

## How do we know we formalized the right thing?

Lean can check a proof that an implementation satisfies a formal specification. Whether that specification captures the prose of an RFC still takes human judgment.

For selected operations we prove that a reference implementation satisfies the formal specification, then compare its behavior with other implementations on the same inputs. For example, which key does `/~01` refer to under JSON Pointer (RFC 6901)?

```mermaid
flowchart TD
    RFC["RFC 6901 §4"] -->|Formalize| Spec["Decoding rules in Lean"]
    RFC -->|Independent reading| JS["JS decoder"]
    RFC -->|Independent reading| CPP["nlohmann/json"]
    Spec -->|Prove agreement for every string| Parser["Weblib parser"]
    Parser -.-> Test["Differential property tests<br/>Generated inputs only"]
    JS -.-> Test
    CPP -.-> Test
    Test -->|Mismatch| Review["Check the counterexample<br/>against the RFC"]
```

1. **Read the standard.** [RFC 6901 §4](https://www.rfc-editor.org/rfc/rfc6901.html#section-4) says to replace `~1` with `/` before replacing `~0` with `~`. The key is `~1`. Reversing the order gives `/`, a different key.
2. **Prove agreement with the definition.** For every Lean `String`, Weblib proves that the [parser derived from the grammar](Spec/JsonPointer/Derived.lean) and the [direct token decoder](Spec/JsonPointer/Token.lean) return the same keys or both reject the input.
3. **Compare implementations.** Our [differential property tests](Interop/README.md) feed generated strings to Weblib, an [independent JavaScript decoder](Interop/JsonPointer/keys.mjs) and [nlohmann/json in C++](Interop/JsonPointer/keys.cpp). We compare acceptance, rejection and decoded keys. Whether the path exists in a document falls outside this test.

All three implementations could share a misreading. A disagreement fails the test. We can then take the counterexample back to the text and ask whether the formalization is wrong, an implementation has a bug, or the standard allows both outcomes.

The [comparison report](docs/progress/comparisons.md) separates generated inputs from published cases and lists unsupported cases. Follow a hit count in the [JSON Pointer requirements](docs/progress/rfc6901.md#requirements) to see whether the comparison used an existing implementation, an independent model or both.

[Reproduce the comparisons](Interop/README.md) · [Dependency and axiom audits](policy/trust.md) · [Normative policies](policy/README.md)

<!-- progress:start -->
## Milestones

**14 of 302 documents have an inventory** · 904 requirements · 525 operations identified so far

<picture>
  <source media="(max-width: 540px)" srcset="docs/progress/dashboard.compact.svg">
  <img src="docs/progress/dashboard.svg" width="800" alt="Documents started and coverage by document. Expand the tables below for values and links.">
</picture>

Showing the first 12 documents by Spec coverage.

<details>
<summary>Counts and reports by document</summary>

| Document | Spec | Impl | Interop |
| --- | ---: | ---: | ---: |
| [ABNF · RFC 5234](docs/progress/rfc5234.md) | 18/18 (100.0%) | 6/6 (100.0%) | 17/17 (100.0%) |
| [ABNF string literals · RFC 7405](docs/progress/rfc7405.md) | 3/3 (100.0%) | 1/1 (100.0%) | 3/3 (100.0%) |
| [HTML](docs/progress/whatwg-html.md) · Unclassified sections 1,238 | ? | ? | ? |
| ↳ [SSE · HTML §§9.2.5–9.2.6](docs/progress/whatwg-html.md#scopes) | 25/25 (100.0%) | 16/16 (100.0%) | 25/25 (100.0%) |
| [HTTP Semantics · RFC 9110](docs/progress/rfc9110.md) · Unclassified sections 139 | ? | ? | ? |
| ↳ [Fields and media types · §§5–5.6.6, 8.3–8.3.3](docs/progress/rfc9110.md#scopes) | 54/54 (100.0%) | 50/50 (100.0%) | 54/54 (100.0%) |
| ↳ [Identifiers, targets and authoritative access · §§4, 7.1–2, 7.4](docs/progress/rfc9110.md#scopes) | 44/44 (100.0%) | 34/34 (100.0%) | 44/44 (100.0%) |
| ↳ [Versions, actors, messages and dates · §§2.5, 3.3–9, 5.6.7, 6, 7.5, 10.2.3](docs/progress/rfc9110.md#scopes) | 57/57 (100.0%) | 54/54 (100.0%) | 57/57 (100.0%) |
| ↳ [Selection, coding, language, length and location · §§3.2, 8.1–2, 8.4–7](docs/progress/rfc9110.md#scopes) | 35/35 (100.0%) | 33/33 (100.0%) | 35/35 (100.0%) |
| ↳ [Method semantics, retries and diagnostics · §§3.1, 7.6.2, 9, 10.2.1](docs/progress/rfc9110.md#scopes) | 64/64 (100.0%) | 56/56 (100.0%) | 64/64 (100.0%) |
| ↳ [Routing, forwarding, transformations and upgrades · §§7, 7.3, 7.6–8](docs/progress/rfc9110.md#scopes) | 46/46 (100.0%) | 40/40 (100.0%) | 46/46 (100.0%) |
| ↳ [Request and response context, transfer weights · §§10, 12.4.2](docs/progress/rfc9110.md#scopes) | 49/49 (100.0%) | 55/55 (100.0%) | 49/49 (100.0%) |
| ↳ [Status classes, success and redirection · §§15–15.4.9 except 15.3.7.1–3](docs/progress/rfc9110.md#scopes) | 65/65 (100.0%) | 52/52 (100.0%) | 65/65 (100.0%) |
| ↳ [Client and server errors · §§15.5–15.6.6](docs/progress/rfc9110.md#scopes) | 59/59 (100.0%) | 28/28 (100.0%) | 59/59 (100.0%) |
| [JSON · RFC 8259](docs/progress/rfc8259.md) | 16/19 (84.2%) | 2/3 (66.7%) | 0/18 (0.0%) |
| [JSON Pointer · RFC 6901](docs/progress/rfc6901.md) | 9/12 (75.0%) | 5/7 (71.4%) | 3/12 (25.0%) |
| [JSON Schema Core](docs/progress/core.md) | 57/131 (43.5%) | 4/12 (33.3%) | 0/123 (0.0%) |
| [JSON Schema Validation](docs/progress/validation.md) | 45/88 (51.1%) | 8/24 (33.3%) | 0/87 (0.0%) |
| [JSON-RPC](docs/progress/rpc.md) | 18/25 (72.0%) | 9/10 (90.0%) | 9/24 (37.5%) |
| [Relative JSON Pointer](docs/progress/relative.md) | 2/11 (18.2%) | 1/3 (33.3%) | 0/11 (0.0%) |
| [Timestamps · FullDate · RFC 3339](docs/progress/rfc3339.md) | 3/15 (20.0%) | 2/6 (33.3%) | 0/15 (0.0%) |
| [URI · RFC 3986](docs/progress/rfc3986.md) | 53/53 (100.0%) | 34/34 (100.0%) | 53/53 (100.0%) |
| [UTF-8 · RFC 3629](docs/progress/rfc3629.md) | 4/10 (40.0%) | 3/5 (60.0%) | 0/10 (0.0%) |
| [UUID · RFC 4122](docs/progress/rfc4122.md) | 1/21 (4.8%) | 1/7 (14.3%) | 0/21 (0.0%) |

↳ shows a group of sections within a document. A ? marks a scope with unclassified sections.

</details>

<details>
<summary>All 19 collections by stage</summary>

Each document has one current stage and may belong to several collections.

| Collection | Not started | In progress | Formalized | Interop tested | Total |
| --- | ---: | ---: | ---: | ---: | ---: |
| [IETF · Internet Standards (STD)](docs/progress/targets.md#std) | 120 | 3 | 0 | 3 | 126 |
| [IETF · HTTP · httpbis](docs/progress/targets.md#httpbis) | 33 | 1 | 0 | 0 | 34 |
| [IETF · HTTP APIs · httpapi](docs/progress/targets.md#httpapi) | 5 | 0 | 0 | 0 | 5 |
| [IETF · QUIC](docs/progress/targets.md#quic) | 11 | 0 | 0 | 0 | 11 |
| [IETF · CBOR](docs/progress/targets.md#cbor) | 12 | 0 | 0 | 0 | 12 |
| [IETF · JSON · json](docs/progress/targets.md#json) | 2 | 0 | 0 | 0 | 2 |
| [IETF · JSON · jsonbis](docs/progress/targets.md#jsonbis) | 0 | 1 | 0 | 0 | 1 |
| [IETF · JSONPath](docs/progress/targets.md#jsonpath) | 2 | 0 | 0 | 0 | 2 |
| [WHATWG · Living Standards](docs/progress/targets.md#whatwg) | 26 | 1 | 0 | 0 | 27 |
| [W3C · CSS Snapshot 2024 §2.1](docs/progress/targets.md#css) | 24 | 0 | 0 | 0 | 24 |
| [W3C · SVG, WebAssembly, WCAG](docs/progress/targets.md#w3c) | 3 | 0 | 0 | 0 | 3 |
| [Ecma · ECMA-262 & ECMA-402](docs/progress/targets.md#ecma) | 2 | 0 | 0 | 0 | 2 |
| [Unicode 17 · Core](docs/progress/targets.md#unicode) | 1 | 0 | 0 | 0 | 1 |
| [Unicode 17 · Standard Annexes](docs/progress/targets.md#uax) | 15 | 0 | 0 | 0 | 15 |
| [Dates, UUID, mail, language tags & pointers](docs/progress/targets.md#formats) | 2 | 4 | 0 | 0 | 6 |
| [JSON Schema 2020-12](docs/progress/targets.md#schema) | 0 | 2 | 0 | 0 | 2 |
| [JSON-RPC 2.0](docs/progress/targets.md#rpc) | 0 | 1 | 0 | 0 | 1 |
| [OpenAPI & GraphQL](docs/progress/targets.md#apis) | 2 | 0 | 0 | 0 | 2 |
| [Authentication, authorization & sessions](docs/progress/targets.md#identity) | 33 | 1 | 0 | 0 | 34 |

</details>

Spec counts fully modeled requirements, Impl counts operations with conformance proofs, and Interop counts requirements compared with existing implementations or independent models in differential property tests. Each denominator comes from the document’s inventory.

[Counting rules](policy/coverage.md) · [Comparison results and published cases](docs/progress/comparisons.md) · [All targets](docs/progress/targets.md)
<!-- progress:end -->

## Design

URIs and UUIDs have different syntaxes, but both can be written in [ABNF (RFC 5234)](docs/standards/abnf.md). For grammars whose rule references can be fully expanded, Weblib proves once that the checker accepts exactly the strings described by the grammar.

```mermaid
flowchart TD
    Check["ABNF checker correctness<br/>Abnf.check_iff"]
    Check --> URI["URI · RFC 3986<br/>Uri.isUri_iff"]
    Check --> UUID["UUID · RFC 4122<br/>Uuid.isUuid_iff"]
```

The proofs for [URI syntax](Spec/Uri/Grammar.lean) and [UUID spelling](Spec/Uuid.lean) each apply the same theorem, [`Abnf.check_iff`](Spec/Abnf/Decision.lean), to their respective grammars.

[Design principles](docs/principles.md) · [Dependencies between standards](docs/standards/README.md)

## Standards

| Standard | Scope in Lean |
| --- | --- |
| [ABNF · RFC 5234 / 7405](docs/standards/abnf.md) | Strict rulelists, derivations and typed parsers for finitely expandable rules |
| [UTF-8 · RFC 3629](docs/standards/addresses.md) | Byte grammar and string encoding |
| [URI · RFC 3986](docs/standards/addresses.md) | URI syntax, resolution, normalization and comparison |
| [SSE · HTML §§9.2.5–9.2.6](docs/standards/sse.md) | Incremental decoding, event processing and proof of chunk invariance |
| [Dates · RFC 3339 §§5.6–5.7](docs/standards/date.md) | Calendar dates and their spelling |
| [UUID · RFC 4122](Spec/Uuid.lean) | Hyphenated hexadecimal spelling |
| [JSON · RFC 8259](docs/json/README.md) | Text grammar, trees and value interpretation |
| [JSON Pointer · RFC 6901](docs/standards/addresses.md) | Decoding keys and selecting values |
| [Relative JSON Pointer · draft -01](Spec/JsonPointer/Relative.lean) | Level count and suffix syntax |
| [JSON Schema · 2020-12](docs/jsonschema/README.md) | Document evaluation and value validation |
| [JSON-RPC 2.0](docs/jsonrpc/README.md) | Permitted replies to calls, notifications and batches |

## Use Weblib in Lean

Add the following dependency to `lakefile.toml` in a Lean 4.37.1 project and run `lake update weblib`.

```toml
[[require]]
name = "weblib"
git = "https://github.com/langify-org/weblib.git"
rev = "2d6223ec7c2b074bba227d643db3ff4f4e435371"
```

Use `import Weblib` for all specifications and theorems, or import an individual subject.

Run the JSON Pointer example, then combine two theorems to prove how decoding relates to encoding.

```lean
import JsonPointer.Derived

#eval JsonPointer.Derived.parse "/~01"  -- some ["~1"]

example (s : String) (keys : List String) :
    JsonPointer.Derived.parse s = some keys ↔ JsonPointer.encode keys = s := by
  rw [JsonPointer.Derived.agree, JsonPointer.decode_iff]
```

For any string `s` and list of keys `keys`, the parser returns `keys` if and only if encoding them produces exactly `s`.

## Documentation

- [Module and theorem index](docs/README.md)
- [Using JSON Schema with JSON-RPC](examples/README.md)
- [Contributing a specification](CONTRIBUTING.md) · [Governance](GOVERNANCE.md) · [Code of Conduct](CODE_OF_CONDUCT.md)
- [Normative policies, dependencies and trust](policy/README.md) · [Security policy](SECURITY.md)

## License

Weblib's original specifications, proofs, implementations, tools and documentation are licensed under the [Apache License 2.0](LICENSE). Extracted grammars and third-party test data retain their own terms. See the [third-party notices](THIRD_PARTY_NOTICES.md) and the source information in each progress report.
