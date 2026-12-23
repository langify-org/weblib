import SseDecide

open Sse

-- A CRLF has two possible grammatical derivations. A receiver consumes
-- the pair as one line ending and still needs an empty line to dispatch.
#guard validWire "data:x\r\n".toUTF8
#guard (read "x" "data:x\r\n".toUTF8).signals.isEmpty
#guard (readChunks "x" ["data:x\r".toUTF8, "\n\n".toUTF8]).signals ==
  [.dispatch ⟨"message", "x", "x", ""⟩]

-- Strict UTF-8 and replacement decoding answer different questions.
private def invalid : ByteArray := [0x80, 0x80].toByteArray
#guard !invalid.validateUTF8 && !validWire invalid
#guard String.fromUTF8Lossy invalid == "�"
#guard decode invalid == ['�', '�']
#guard decode [0xe2, 0x82, 65].toByteArray == ['�', 'A']
#guard decode [0xe2, 0x82].toByteArray == ['�']

-- The initial BOM may be split across calls. Remove only the first one.
#guard decode "\uFEFF\uFEFFx".toUTF8 == ['\uFEFF', 'x']
#guard readChunks "x" [[0xef].toByteArray, ByteArray.empty, [0xbb,0xbf].toByteArray,
  "data:".toUTF8, invalid, "\n\n".toUTF8] ==
  ⟨[.dispatch ⟨"message", "��", "x", ""⟩], ⟨"", none⟩⟩

-- Keep the exact delay. An invalid retry line cannot replace it.
#guard milliseconds "" == none && milliseconds "1_000" == none
#guard milliseconds "１２" == none && milliseconds "000" == some 0
#guard (read "x" "retry:9007199254740993\nretry:1_000\n".toUTF8).final.retry ==
  some 9007199254740993

-- Also check the guide's example, including the incomplete final block.
private def exampleTrace : Trace :=
  let (s, a) := (start "https://example.org").feed "id: 7\r\n\r\nretry: 1500\r".toUTF8
  let (t, b) := s.feed "\ndata: first\ndata: 京\n\ndata: pending".toUTF8
  ⟨a ++ b, t.finish⟩

#guard exampleTrace ==
  ⟨[.retry 1500, .dispatch ⟨"message", "first\n京", "https://example.org", "7"⟩], ⟨"7", some 1500⟩⟩
