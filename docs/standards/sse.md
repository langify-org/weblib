# Reading server-sent events

[Weblib](../../README.md) · [日本語](sse.ja.md) · [Coverage by section](../progress/whatwg-html.md#scopes)

Give `Sse.start` the origin of the final URL. Feed each byte chunk once. Each call returns the state to keep and just the new signals in order. A `retry` signal updates the delay in milliseconds. A `dispatch` signal queues a message.

```lean
import SseDecide

open Sse

#eval show Trace from
  let (s, a) := (start "https://example.org").feed "id: 7\r\n\r\nretry: 1500\r".toUTF8
  let (t, b) := s.feed "\ndata: first\ndata: 京\n\ndata: pending".toUTF8
  ⟨a ++ b, t.finish⟩
```

The first chunk commits ID `7` on a blank line without sending a message. It then emits `retry 1500` on CR. The next chunk starts with LF, the second half of the same line ending. Only one message is queued, of type `message`, with ID `7` and data `"first\n京"`. The unfinished data at EOF is discarded. `finish` retains the last committed ID and delay.

## Two questions about the same bytes

- **Does a producer satisfy [HTML §9.2.5](https://html.spec.whatwg.org/commit-snapshots/dfb63a41172a0a91253f9165cf6db69cd6a396ca/#parsing-an-event-stream)?** [`validWire`](../../Decide/SseDecide/Grammar.lean) checks UTF-8 and the [ABNF grammar](../../Spec/Sse/Grammar.lean) over Unicode scalar values. `mediaType` separately checks the already parsed MIME essence.
- **What does a recipient observe under [§9.2.6](https://html.spec.whatwg.org/commit-snapshots/dfb63a41172a0a91253f9165cf6db69cd6a396ca/#event-stream-interpretation)?** [`read`](../../Decide/SseDecide.lean) accepts arbitrary bytes. It applies the [Encoding Standard UTF-8 decoder](https://encoding.spec.whatwg.org/commit-snapshots/12e5ae955f719d0cbb597547af9e1c68b28db923/#utf-8-decoder), strips one leading BOM and processes complete lines. `data:\n\n` sends an empty string. A block with no data field sends nothing.

The distinction matters even on valid UTF-8. The grammar admits `data:x\r\n` by deriving CR and LF separately. A recipient treats CRLF as a single line ending. Add one more LF to dispatch `x`.

[The executable examples](../../examples/Sse.lean) include the guide above. The bytes `80 80` fail strict validation. A receiver emits two U+FFFD characters. The [UTF-8 decode hook](https://encoding.spec.whatwg.org/commit-snapshots/12e5ae955f719d0cbb597547af9e1c68b28db923/#utf-8-decode) handles the initial BOM. [`Wire.decodes`](../../Spec/Sse.lean) shows how the two decoders agree on a conforming stream, allowing for that BOM.

[`Milliseconds`](../../Spec/Sse/Events.lean) uses the same [ASCII decimal relation](../../Spec/Abnf/Decimal.lean) as numeric URI ports. The value `000` sets the delay to zero. An empty value, `1_000` or fullwidth digits leave it unchanged.

## What the proofs cover

[`Parser.feed_iff` and `read_iff`](../../Decide/SseDecide.lean) connect the streaming and whole-input functions to [`Advances` and `Interprets`](../../Spec/Sse.lean). `Parser.feed_chunks` preserves the entire resumable state and ordered outputs for any partition. `chunk_invariant` equates `readChunks` and `read` on the concatenation. This includes splits inside a BOM, a scalar or CRLF, as well as empty chunks and invalid bytes.

The caller supplies the origin and schedules tasks. Call [`deliver`](../../Decide/SseDecide/Events.lean) with the closed flag at task execution. Fetching, reconnection and the browser EventSource API are outside these two sections. See the [external comparisons](../../Interop/README.md) for the observations checked against peers.
