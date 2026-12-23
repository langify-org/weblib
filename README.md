# Weblib

[日本語](README.ja.md) · [Documentation](docs/README.md) · [Apache-2.0](LICENSE)

**A Mathlib for the Web.** *From bytes to browsers.*

Weblib is a Lean 4 library of formal specifications, theorems and kernel-checked decision procedures (`↔`) for Web standards. Our long-term goal is to formalize every standard that makes the Web work, so developers can reuse those proofs—and inspect their exact trust boundaries—when verifying applications.

## Motivation

Suppose you've proved in Lean that a booking system never accepts a date in the past. How did you get the date in that proof from the bytes your client sent?

Say you decode the request body as [UTF-8 (RFC 3629)](Spec/Utf8.lean) and read a date in [RFC 3339’s `full-date` format](docs/standards/date.md). The string `2025-02-29` has the right shape, but there was no such day. Extending the guarantee back to the wire takes specifications and proofs for decoding and calendar validation too.

Very little of that work depends on what your application does. Mathematicians can prove a theorem without first defining the natural numbers. We'd like to verify a Web application without first formalizing the same RFCs all over again.

## Architecture and trust model

A formalization is only useful if a reader—whether a downstream engineer, a reviewer returning months later, or an automated agent—can tell **what is mathematically guaranteed, what is tested against real implementations, and where human judgment still governs**. Weblib separates its codebase into three core layers plus isolated sample applications:

```mermaid
flowchart LR
    Src["Pinned Standard<br/>SHA-256 & full outline"] -->|"Clause inventory"| Spec["Spec/ (import Weblib)<br/>Pure types, Prop relations & theorems"]
    Spec <-->|"Kernel-checked ↔<br/>(no one-way narrowing)"| Decide["Decide/ (import WeblibDecide)<br/>Executable decision procedures (#eval)"]
    Decide <-->|"Differential PBT<br/>(seed 20261221)"| Interop["Interop/ & policy/peers.json<br/>Nix-pinned external implementations"]
    Interop -->|"Disagreements"| Div["Structured divergences<br/>Minimal input + Spec theorem"]
    Spec -->|"One-way conformance"| Ex["examples/<br/>Sample apps (excluded from coverage)"]
```

1. **What Lean's kernel and CI guarantee ([`[Soundness Invariants]`](policy/README.md#epistemic-status-of-rules)).**
   - **Axiom & layer isolation:** [`WeblibAudit.lean`](tools/WeblibAudit.lean) verifies that every declaration in `Spec/` and `Decide/` uses zero `sorry` and no axioms outside `{propext, Classical.choice, Quot.sound}`, and CI builds `Spec/` in a sandbox with `Decide/`, `Interop/` and `examples/` deleted.
   - **No "stronger implementation" loophole (`↔`):** If peer tests ran against a concrete implementation that was stricter than `Spec` (`Impl ⊊ Spec`), an overly weak `Spec` could still pass every peer test. Weblib therefore tracks no standalone implementation-percentage metric; instead, every `decisions` bridge is verified at the Lean kernel AST level to conclude `LHS ↔ RHS` with no vacuous or disconnected `Prop` premise, isolating the `Decide/` function on one side and a pure-`Spec/` predicate on the other (any domain certificate premise is disclosed in `docs/progress/<id>.md`). Opinionated applications that fix one permitted strategy live in `examples/`.
   - **Pinned denominators:** Every adopted edition's SHA-256 and complete heading outline are checked. Any unclassified (`pending`) section keeps whole-document ratios at `?`; out-of-scope host or administrative prose requires an explicit `exclude` reason surfaced in reports and CI summaries.
2. **What external peer testing checks ([`Interop/`](Interop/README.md) & [`policy/peers.json`](policy/peers.json)).**
   - Differential property-based tests compare `↔`-verified decision procedures against Nix-pinned third-party implementations (such as Go `net/http` & `mime`, Node.js built-ins, CPython `email` & `urllib`, `uriparser`, Guava, `h11`, `eventsource-parser`, `nlohmann/json` and Python `abnf`). In-repository `model` scripts earn `0%` `Interop` credit.
   - **Why `< 100%` `Interop` and non-zero divergences are expected:** Standards include obligations with no external library API surface (backward-compatibility rules, abstract composition contracts, `SHOULD` advice), which remain uncredited rather than padded. Where real ecosystems diverge, Weblib neither weakens `Spec` nor filters generators; each difference is isolated as a minimal reproducer with a `Spec` witness theorem and classified as either a `Peer bug` or a `Separate contract` (for example, MIME RFC 2045/2231 or WHATWG Fetch vs. HTTP RFC 9110).
3. **Where mechanical checks stop ([`[Residual Audit Holes]`](policy/trust.md#residual-audit-holes-what-mechanical-checks-do-not-close)).**
   - Passing CI never proves semantic completeness. Five boundaries remain subject to direct prose and code review: (1) field projection loss in JSON/JS comparison adapters behind `Decide/`, (2) coarse clause-to-`spec` granularity, (3) unsampled generator corner cases where `Spec` and `Decide` share a misreading, (4) over-permissiveness on genuinely nondeterministic (`MAY`) relations where positive peer outputs only test `Peer ⊆ Spec`, and (5) unobservable obligations or single-peer consensus bugs. Every requirement row in [`docs/progress/`](docs/progress/targets.md) links directly to its Lean declarations and observation hits so consumers can inspect the exact clauses they depend on.

[Architecture & residual holes](policy/trust.md) · [Normative policy taxonomy](policy/README.md) · [Reproducing peer comparisons](Interop/README.md)

<!-- progress:start -->
## Coverage and milestones

**14 of 300 documents have an inventory** · 353/531 requirements formalized · 136/519 observable requirements peer-tested · 9 reviewed peers · 25 theorem-backed divergences (6 bugs · 19 contract boundaries)

<picture>
  <source media="(max-width: 540px)" srcset="docs/progress/dashboard.compact.svg">
  <img src="docs/progress/dashboard.svg" width="800" alt="Formalized and peer-tested coverage by standard. Full counts and report links are in the table below.">
</picture>

Chart shows the top 12 standards and active scopes by Spec coverage.

| Standard / Scope | Spec | Interop | Peers & divergences |
| --- | ---: | ---: | --- |
| [ABNF · RFC 5234](docs/progress/rfc5234.md) | 18/18 (100.0%) | 17/17 (100.0%) | 1 peer · 1 bug |
| [ABNF string literals · RFC 7405](docs/progress/rfc7405.md) | 3/3 (100.0%) | 3/3 (100.0%) | 1 peer · 0 divergences |
| [HTML](docs/progress/whatwg-html.md) · Unclassified sections 1,238 | ? | ? | 4 peers · 0 divergences |
| ↳ [SSE · HTML §§9.2.5–9.2.6](docs/progress/whatwg-html.md#scopes) | 25/25 (100.0%) | 25/25 (100.0%) | 4 peers · 0 divergences |
| [HTTP Semantics · RFC 9110](docs/progress/rfc9110.md) · Unclassified sections 285 | ? | ? | 6 peers · 3 bugs · 19 contract diffs |
| ↳ [Fields · §5](docs/progress/rfc9110.md#scopes) | 68/68 (100.0%) | 27/68 (39.7%) | 6 peers · 2 bugs · 11 contract diffs |
| ↳ [Content-Type · §8.3](docs/progress/rfc9110.md#scopes) | 31/32 (96.9%) | 16/32 (50.0%) | 5 peers · 1 bug · 8 contract diffs |
| [JSON · RFC 8259](docs/progress/rfc8259.md) | 16/19 (84.2%) | 0/18 (0.0%) | Published corpus |
| [JSON Pointer · RFC 6901](docs/progress/rfc6901.md) | 9/12 (75.0%) | 3/12 (25.0%) | 1 peer · 0 divergences |
| [JSON Schema Core](docs/progress/core.md) | 57/131 (43.5%) | 0/123 (0.0%) | Published corpus |
| [JSON Schema Validation](docs/progress/validation.md) | 45/88 (51.1%) | 0/87 (0.0%) | Published corpus |
| [JSON-RPC](docs/progress/rpc.md) | 18/25 (72.0%) | 0/24 (0.0%) | Model only (0% Interop) |
| [Relative JSON Pointer](docs/progress/relative.md) | 2/11 (18.2%) | 0/11 (0.0%) | Published corpus |
| [Timestamps · FullDate · RFC 3339](docs/progress/rfc3339.md) | 3/15 (20.0%) | 0/15 (0.0%) | Published corpus |
| [URI · RFC 3986](docs/progress/rfc3986.md) | 53/53 (100.0%) | 45/53 (84.9%) | 3 peers · 2 bugs |
| [UTF-8 · RFC 3629](docs/progress/rfc3629.md) | 4/10 (40.0%) | 0/10 (0.0%) | — |
| [UUID · RFC 4122](docs/progress/rfc4122.md) | 1/21 (4.8%) | 0/21 (0.0%) | Published corpus |

↳ shows a self-contained section scope within a larger standard. A ? marks a document or scope with unclassified sections.

<details>
<summary>All 19 target collections (300 documents)</summary>

Each document has one current stage and may belong to several collections.

| Collection | Not started | In progress | Formalized | Interop tested | Total |
| --- | ---: | ---: | ---: | ---: | ---: |
| [IETF · Internet Standards (STD)](docs/progress/targets.md#std) | 120 | 3 | 1 | 2 | 126 |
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
| [Dates, UUID & pointers](docs/progress/targets.md#formats) | 0 | 4 | 0 | 0 | 4 |
| [JSON Schema 2020-12](docs/progress/targets.md#schema) | 0 | 2 | 0 | 0 | 2 |
| [JSON-RPC 2.0](docs/progress/targets.md#rpc) | 0 | 1 | 0 | 0 | 1 |
| [OpenAPI & GraphQL](docs/progress/targets.md#apis) | 2 | 0 | 0 | 0 | 2 |
| [Authentication, authorization & sessions](docs/progress/targets.md#identity) | 33 | 1 | 0 | 0 | 34 |

</details>

Spec counts fully modeled protocol requirements (partial coverage earns 0), and Interop counts observable requirements verified via kernel-checked ↔ decision procedures against reviewed external implementations in differential property tests (in-repository models earn 0% Interop; clauses with no external API surface legitimately leave Interop below 100%).

[Counting rules](policy/coverage.md) · [Comparison results and published cases](docs/progress/comparisons.md) · [All targets](docs/progress/targets.md)
<!-- progress:end -->

## Use Weblib in Lean

Add the following dependency to `lakefile.toml` in a Lean 4.37.1 project and run `lake update weblib`:

```toml
[[require]]
name = "weblib"
git = "https://github.com/langify-org/weblib.git"
rev = "5017069360788a63db10e9745f5ff909ff013e73"
```

- `import Weblib` loads all pure specifications and theorems (`Spec/`)—or import a single subject such as `import Http` or `import Uri`.
- `import WeblibDecide` (or `import HttpDecide`, `import UriDecide`, `import JsonSchemaDecide`, etc.) adds the `↔`-verified executable decision procedures (`Decide/`) for `#eval` and runtime checks.

```lean
import JsonPointer.Derived

#eval JsonPointer.Derived.parse "/~01"  -- some ["~1"]

example (s : String) (keys : List String) :
    JsonPointer.Derived.parse s = some keys ↔ JsonPointer.encode keys = s :=
  JsonPointer.Derived.parse_iff s keys
```

For any string `s` and key list `keys`, the grammar-derived parser returns `keys` if and only if encoding them produces `s` ([RFC 6901 §4](https://www.rfc-editor.org/rfc/rfc6901.html#section-4) unescapes `~1` to `/` before `~0` to `~`, so `/~01` decodes to `["~1"]` rather than `["/"]`).

## Composing specifications

Weblib factors shared theories so proofs compose across standards and into applications:

- **Shared grammar engines:** URIs and UUIDs have different syntaxes, yet both are written in [ABNF (RFC 5234)](docs/standards/abnf.md). Weblib proves [`Abnf.check_iff`](Spec/Abnf/Decision.lean) once for finitely expandable grammars, and both [URI syntax](Spec/Uri/Grammar.lean) (`Uri.isUri_iff`) and [UUID spelling](Spec/Uuid.lean) (`Uuid.isUuid_iff`) instantiate that single theorem.
- **Combining standards in an application:** In the [greeting server example](examples/README.md), [JSON-RPC 2.0](docs/jsonrpc/README.md) defines call and reply envelopes while [JSON Schema 2020-12](docs/jsonschema/README.md) constrains arguments via `JsonSchemaDecide` (`input.check`). When validation succeeds, [`Greeting.hasName`](examples/Greeting.lean) guarantees a nonempty `name` field in `input.Valid`, and the sample [sequential JSON-RPC server](examples/JsonRpcServer.lean) proves one-way protocol compliance against `Spec/JsonRpc` (noting explicitly that its wire step delegates parsing to `Lean.Json.parse`).
- **Subject guides:** [ABNF](docs/standards/abnf.md) · [UTF-8, URI & JSON Pointer](docs/standards/addresses.md) · [HTTP Semantics (§§5, 8.3)](docs/standards/http.md) · [Server-Sent Events](docs/standards/sse.md) · [RFC 3339 Dates](docs/standards/date.md) · [JSON](docs/json/README.md) · [JSON Schema](docs/jsonschema/README.md) · [JSON-RPC](docs/jsonrpc/README.md) · [Design principles](docs/principles.md) · [Inter-standard dependencies](docs/standards/README.md)

## Long-term scope

When a browser loads `<img src="../logo.svg">`, which URL does it request, and when can it reuse a cached response? Answering questions like that—or proving that an OAuth / OpenID Connect flow enforces audience (`aud`) and PKCE rules across endpoints—requires composing HTML, URL, Fetch, HTTP caching and identity specifications in one formal system. The table below samples our [300 tracked milestone targets](docs/progress/targets.md) ([selection policy](policy/scope.md)):

| Organization or project | Selected target specifications |
| --- | --- |
| IETF · Core & Transport | [IPv6 RFC 8200](https://www.rfc-editor.org/rfc/rfc8200.html) · [TCP RFC 9293](https://www.rfc-editor.org/rfc/rfc9293.html) · [DNS RFC 1034](https://www.rfc-editor.org/rfc/rfc1034.html) / [RFC 1035](https://www.rfc-editor.org/rfc/rfc1035.html) · [QUIC RFC 9000](https://www.rfc-editor.org/rfc/rfc9000.html) |
| IETF · HTTP | [HTTP Semantics RFC 9110](https://www.rfc-editor.org/rfc/rfc9110.html) · [Caching RFC 9111](https://www.rfc-editor.org/rfc/rfc9111.html) · [HTTP/1.1 RFC 9112](https://www.rfc-editor.org/rfc/rfc9112.html) · [HTTP/2 RFC 9113](https://www.rfc-editor.org/rfc/rfc9113.html) · [HTTP/3 RFC 9114](https://www.rfc-editor.org/rfc/rfc9114.html) |
| Identity · IETF, OpenID & FIDO | [OAuth 2.0 RFC 6749](https://www.rfc-editor.org/rfc/rfc6749.html) · [PKCE RFC 7636](https://www.rfc-editor.org/rfc/rfc7636.html) · [OAuth security RFC 9700](https://www.rfc-editor.org/rfc/rfc9700.html) · [JWT RFC 7519](https://www.rfc-editor.org/rfc/rfc7519.html) · [OpenID Connect Core 1.0](https://openid.net/specs/openid-connect-core-1_0.html) · [CTAP 2.2](https://fidoalliance.org/specs/fido-v2.2-ps-20250714/fido-client-to-authenticator-protocol-v2.2-ps-20250714.html) |
| WHATWG & W3C | [URL](https://url.spec.whatwg.org/) · [Fetch](https://fetch.spec.whatwg.org/) · [HTML](https://html.spec.whatwg.org/multipage/) · [DOM](https://dom.spec.whatwg.org/) · [WebAuthn Level 3](https://www.w3.org/TR/2026/REC-webauthn-3-20260825/) · [CSS Syntax 3](https://www.w3.org/TR/css-syntax-3/) · [WebAssembly Core 2](https://www.w3.org/TR/wasm-core-2/) |
| Languages, Unicode & APIs | [ECMAScript 2025](https://tc39.es/ecma262/2025/) · [Unicode 17.0](https://www.unicode.org/versions/Unicode17.0.0/) · [OpenAPI 3.1.1](https://spec.openapis.org/oas/v3.1.1.html) · [GraphQL September 2025](https://spec.graphql.org/September2025/) |

## Documentation

- [Module and theorem index](docs/README.md)
- [Sample applications: JSON Schema with JSON-RPC](examples/README.md)
- [Contributing a specification](CONTRIBUTING.md) · [Governance](GOVERNANCE.md) · [Code of Conduct](CODE_OF_CONDUCT.md)
- [Normative policies, epistemic rules and trust](policy/README.md) · [Security policy](SECURITY.md)

## License

Weblib's original specifications, proofs, decision procedures, tools and documentation are licensed under the [Apache License 2.0](LICENSE). Extracted grammars and third-party test data retain their own terms. See the [third-party notices](THIRD_PARTY_NOTICES.md) and the source information in each progress report.
