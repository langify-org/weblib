# Design principles

[Weblib](../README.md) · [日本語](principles.ja.md)

**What did we decide counts as correct?** A notification can change a server's state without eliciting a reply. Someone familiar with the standard should be able to find that promise and see why a running implementation keeps it.

## Make a construction usable as one concept at the next layer

Can richer mathematics reduce the work of using a library? Consider a city inside an address inside a profile. In [this example](jsonschema/README.md), reading the address of a checked profile yields a checked address. The same operation reads the city. A library author proves the field exists and satisfies its schema once, however many levels the application needs.

Minimizing the number of underlying principles and minimizing how much a user must learn can pull in different directions. A useful library lets people find a fact by a natural name and reuse just what they need. Public types and laws are the entry point.

## Scope

Weblib formalizes agreements between independently built systems on the web. Start with a particular revision of a public standard and an example that needs it. Identify the part covered. Keep each specification readable on its own when applications combine them.

Consider the [greeting example](../examples/Greeting.lean).

| Question | Where the answer belongs |
| --- | --- |
| Does an absent ID call for a reply? | [JSON-RPC](../JsonRpc/Request.lean) |
| Is an empty string an acceptable name? | [JSON Schema](../JsonSchema/Assertion.lean) and `Greeting.input` |
| How should this method report a rejected value? | `Greeting.handle` chooses the JSON-RPC `invalidParams` error |
| How do we greet a person? | `Greeting.greet` |

MCP is a prospective application. MCP determines which input schema governs a tool call. The gateway decides where to route that call. A contract that independent implementations can share is a good reason to add another standard.

## Keep the vocabulary and choose a type that fits

Make the Lean declaration easy to find from the original term and section. The distinctions that matter determine the representation.

- Use a structure for facts that belong together. [`Call`](../JsonRpc/Request.lean) groups the method and parameters.
- Use an inductive type when the data depends on the case. In [JSON-RPC §4.1](https://www.jsonrpc.org/specification#notification), a notification is a kind of request. `Request.notification` is distinct from `Request.withId .null`.
- Use a predicate for a condition on a value. [`Schema.Satisfies`](../JsonSchema/Schema.lean) takes a schema and a value. Bundle the instance and the evidence as `s.Valid` when a later function needs that evidence.
- Use a relation for a specification that allows several answers. [`Protocol.Exchange`](../JsonRpc/Server/Defs.lean) relates an input to its permitted replies.

## Preserve the choices the standard leaves open

[JSON-RPC §6](https://www.jsonrpc.org/specification#batch) permits different batch response orders. Two ordinary requests with the same ID still need two responses. Sets lose multiplicity. List equality fixes the order. [`Protocol.Batch.ids`](../JsonRpc/Batch/Permutation.lean) uses a permutation. The sequential server establishes a stronger [`Semantics.Batch.ids`](../implementations/JsonRpcLean/Server/Laws.lean). A [conformance proof](../implementations/JsonRpcLean/Conformance.lean) connects the two.

Whether a value satisfies a JSON Schema has one answer. Accordingly, [`validate_iff`](../implementations/JsonSchemaLean/Correctness.lean) states an equivalence. The standard determines the shape of the correctness theorem.

## What to review

1. **Read the contract.** Compare the revision and clauses with the Lean types and definitions. Follow the assumptions behind names. For example, `Server.compliant` gets its method contracts from the handler. [Ping](../examples/JsonRpc/Ping.lean) specifies an expected result independently.
2. **Read the theorem.** Check the quantified inputs, premises, and conclusion. Find the very function it describes in the example. An optimized implementation can prove the same contract.
3. **Read the boundaries.** Locate the end of the proof for [JSON-RPC output](jsonrpc/implementation.md) or [JSON Schema compilation](jsonschema/README.md). Distinguish success, an invalid instance, unsupported features, and resource limits.

Trust in a proof rests on the Lean kernel and the axioms allowed by the [audit of key theorems](../tests/Proofs.lean), namely `propext`, `Classical.choice`, and `Quot.sound`. People review the correspondence between the standard and the definitions. Native execution also depends on the compiler, runtime, and external I/O. [JSON-RPC differential checks](../tests/jsonrpc/interop.py) and [upstream schema cases](../tests/jsonschema/suite.py) compare externally observable results.

## Keep one library small

Someone studying a specification can import it without starting a server. `Weblib` collects the specifications. `JsonRpcLean` and `JsonSchemaLean` each depend on their own specification. They meet in an example. A [shared lemma](../implementations/JsonData/Recursion.lean) states one fact both need about descending into a JSON object.

Let directories follow these dependencies. Before adding an abstraction or dependency, show which definition becomes clearer, which proof becomes reusable, and which assumptions it introduces. For each new standard, make the trip from a small example to the original clause, type, theorem, and running program easy to follow.
