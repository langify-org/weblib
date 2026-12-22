# Which standards belong in Weblib?

[Normative policies](README.md) · [日本語](scope.ja.md) · [Targets](../docs/progress/targets.md) · [Coverage rules](coverage.md)

Weblib collects definitions and theorems that can be shared across proofs about Web applications. Start with a question a proof must answer. Which parts of the answer would stay the same if a different application used the same standard?

For example, a booking site decides who may cancel a reservation. Other sites can reuse the rules for interpreting a date, checking the audience of an ID Token or handling a session cookie. The cancellation policy belongs to the application.

## What we include

Look for a public specification with an identifiable edition and a rule that independent implementations can share. A proposal MUST explain at least one of these uses:

| Use | Example questions |
| --- | --- |
| Represent and transport data | Which byte sequences encode text? How does an HTTP cache interpret a response? |
| Exchange data between applications | Which value does a JSON Pointer select? Which messages does an API permit? |
| Authenticate users, authorize access and manage sessions | Who issued a credential, for whom, and when may a server accept it? |
| Specify browser and runtime behavior | Which URL does a browser fetch? How do HTML, CSS and ECMAScript affect the result? |
| Supply a rule needed by another specification | Which Base64url alphabet does a token format use? Which calendar determines the last day of February? |

Follow a dependency as far as the claim needs it. For example, [JWS §2](https://www.rfc-editor.org/rfc/rfc7515.html#section-2) uses the Base64url alphabet from [RFC 4648 §5](https://www.rfc-editor.org/rfc/rfc4648.html#section-5) and omits trailing padding. A proof about that encoding needs both rules. It can motivate a separate proposal for RFC 4648 without pulling every reference in the bibliography into the target list.

Keep product conventions, deployment choices and business logic in specific applications or examples. General mathematical results SHOULD be [shared upstream](trust.md#contribute-upstream). When two implementations disagree, keep the counterexample for review. Their behavior alone cannot settle what the standard requires.

## How we choose a document

We track broad collections, such as the Internet Standards series, to make gaps visible. We also curate documents across publishers when a question cuts across those lists. For example, the Standards Track filter misses [OAuth security guidance](https://www.rfc-editor.org/rfc/rfc9700.html) because it is a Best Current Practice. Both paths require review before the [target list](../docs/progress/targets.md) changes.

1. **Identify the question and the source.** Give the publisher, title, edition, primary HTTPS link and relevant clauses. Name a consumer and two cases the rule distinguishes. For a collection, give a reproducible inclusion rule and explain the scope it covers.
2. **Check the existing targets.** Inspect [`standards/catalog.json`](../standards/catalog.json) and [`standards/selected.json`](../standards/selected.json) first, and reuse the document ID wherever that edition occurs. A document can serve several purposes. [HTTP Semantics](https://www.rfc-editor.org/rfc/rfc9110.html#section-11), for example, defines authentication as well as other HTTP behavior.
3. **Choose the edition deliberately.** Review updates, errata and replacements. Prefer published editions. Keep an older edition or a numbered draft when a consumer depends on that text, and explain the choice. Pin a named version or commit snapshot when starting an inventory of a living specification.
4. **Review the change in scope.** Distinguish newly added document IDs (changes in **distinct** document count) from existing IDs added to another collection in [`standards/collections.json`](../standards/collections.json). State which claims would depend on the new work and what would remain assumed. Follow the [regeneration steps](coverage.md#refresh-milestones) even for a target-only change, and only run `refresh` for a deliberate index update.
5. **Never add placeholder artifacts.** A listed target MAY remain at **Not Started** until formalization begins. Do NOT create placeholder inventories, stub Lean declarations or dummy tests merely to signal adoption.

We prioritize definitions with several consumers, missing prerequisites for existing proofs, and rules where two plausible interpretations lead to different outcomes. The list can grow as new questions arise. It sets no delivery order.

## Applying the criteria to authentication and authorization

The [initial collection](../docs/progress/targets.md#identity) covers questions about delegated access, sign-in and the resulting session. Listing a mechanism here implies no recommendation to deploy it.

| Question | Sources to consult |
| --- | --- |
| May the server grant access? | [OAuth 2.0](https://www.rfc-editor.org/rfc/rfc6749.html) and its extensions govern delegated access. [FAPI 2.0](https://openid.net/specs/fapi-security-profile-2_0-final.html) adds requirements for its profile. |
| What does a client learn about a user? | OpenID Connect defines ID Tokens and rules for discovery, registration, session management and logout in separate documents. |
| How is a token interpreted? | JWT and JOSE define claims, representations and operations. [RFC 8725](https://www.rfc-editor.org/rfc/rfc8725.html) updates guidance for JWT applications. |
| What state crosses requests? | HTTP authentication schemes and cookies specify different ways clients and servers carry information between requests. |
| How does an application use a public key credential? | WebAuthn defines the Web API. CTAP covers communication with authenticators. CBOR and COSE supply shared representations. |

Consider a JWT claims set without `aud`. [JWT §4.1.3](https://www.rfc-editor.org/rfc/rfc7519.html#section-4.1.3) makes this claim optional. Under [OpenID Connect Core §2](https://openid.net/specs/openid-connect-core-1_0.html#IDToken), an ID Token must include `aud` and name the client ID among its audiences. Keep the general representation reusable and state the stricter condition in the profile. Checking the audience alone cannot establish that a user has authenticated.

## What a listing means

| Record | What it answers |
| --- | --- |
| [Targets](../docs/progress/targets.md) | Which documents do we plan to cover? A new entry starts at **Not Started**. |
| [Bibliography](../docs/standards/references.md) | Which documents do the surveyed sources cite or update? Its survey has its own starting points. |
| [Inventory](../standards/inventory/) | Which edition and sections did we review? Which other inventories does the model use? |
| [Coverage](coverage.md) | Which rules have Lean definitions, which operations have conformance proofs and which observations have external comparisons? |

For a protocol, review the [assumptions of each claim](trust.md#layer-boundaries-and-axiom-rules) and [design principles](../docs/principles.md#protocols-with-state) before relying on it. A document's coverage percentage cannot tell you whether a deployed system is secure.

[Propose a target](../CONTRIBUTING.md#propose-a-target) · [Update the lists](coverage.md#refresh-milestones)
