# Security Policy

[Weblib](README.md) · [日本語](SECURITY.ja.md) · [Trust policy](policy/trust.md) · [Contributing](CONTRIBUTING.md)

Weblib provides formal specifications, machine-checked theorems, reference implementations and differential testing tools for Web standards—including authentication, authorization, URI resolution, text encoding and schema validation. Because downstream projects may rely on Weblib definitions to reason about security properties, we treat both **code/tooling vulnerabilities** and **security-critical specification modeling flaws** as security issues.

## Reporting a vulnerability privately

**Do NOT open a public GitHub Issue or Pull Request for undisclosed vulnerabilities.**

Report suspected security issues confidentially through **[GitHub Private Vulnerability Reporting](https://github.com/langify-org/weblib/security/advisories/new)**.

Please include:

1. Affected files, Lean declarations, scripts or workflows, and the commit SHA or `lean-toolchain` version
2. For specification or theorem issues: the pinned standard edition, exact clause citation and a concrete input or scenario demonstrating the security gap
3. For code, CLI or CI issues: a minimal, self-contained reproduction and the impact (arbitrary execution, pin bypass, denial of service, verification soundness bypass)

We aim to acknowledge private reports within **5 business days**, confirm triage and severity within **14 days**, and coordinate fixes and credit through a GitHub Security Advisory before public disclosure.

## What qualifies as a security issue

| Category | Examples | Where to report |
| --- | --- | --- |
| **1. Audit, CI, build and tooling bypasses** | Bypassing [`tools/WeblibAudit.lean`](tools/WeblibAudit.lean) import/axiom checks or [`tools/policy/check.py`](tools/policy/check.py) dependency pin verification; command injection, path traversal or hash-check bypass in `tools/`, `Interop/` or GitHub Actions workflows | **Private Vulnerability Reporting** |
| **2. Security-critical specification or theorem flaws** | A `Spec/` definition or conformance theorem (e.g., in URI authority/scheme handling, UTF-8 decoding, JSON/Schema validation, or OAuth/OIDC/JWT/session models) that silently weakens a security requirement, omits a necessary threat/state hypothesis, or accepts inputs the standard requires rejecting for security reasons | **Private Vulnerability Reporting** when downstream consumers could be misled into an exploitable guarantee; public Issue if clearly non-exploitable |
| **3. Reference executable (`Impl/` / `examples/`) vulnerabilities** | Logic errors violating a claimed conformance theorem, unsafe resource handling or denial-of-service defects in shipped executables (`store`, `validate`, `greet`) beyond their documented non-goals | **Private Vulnerability Reporting** |

Ordinary coverage gaps already recorded in [`standards/inventory/`](standards/inventory/) (such as `pending` sections, explicit `gap` annotations or unproved `candidate` functions) and documented scope exclusions (such as absence of resource limits in witness parsers) are tracked publicly rather than as vulnerabilities.

## Formal verification trust boundaries

Understanding what Weblib proves—and what lies outside the proof boundary—is essential before relying on any theorem in a security argument. See the [architecture and trust policy](policy/trust.md) for the full audit specification.

- **Trusted Computing Base (TCB).** Every theorem checked in CI trusts:
  1. The pinned Lean 4 kernel ([`lean-toolchain`](lean-toolchain)) and the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) enforced by [`WeblibAudit.lean`](tools/WeblibAudit.lean)
  2. Reviewed external Lean revisions and hashes listed in [`policy/lean.json`](policy/lean.json) and fetched offline by [`flake.nix`](flake.nix)
  3. **Human review of `Spec/` definitions and theorem types** against the pinned prose of the Web standard
- **What coverage numbers do NOT guarantee.** A `100%` coverage figure in `Spec`, `Impl` or `Interop` describes only the reviewed inventory of clauses and tested peers. It does **not** certify that a deployed system is secure.
- **Unmodeled operational layers.** Unless explicitly stated in the theorem's hypotheses:
  - Sequential state-transition proofs do not cover concurrent request interleavings or storage races
  - String- or tree-level theorems assume prior wire decoding or normalization obligations have been discharged
  - Side channels, memory/stack exhaustion, compiler/FFI bugs, TLS/network transport and cryptographic hardness remain external assumptions
