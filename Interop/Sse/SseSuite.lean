import SseDecide
import AbnfDecide
import Abnf.Decision
import Lean.Data.Json

open Lean Sse

/-- HTML §9.2.5, © WHATWG. The fixture preserves the productions and
comments. Restore CRLF for the strict readers. The two editions should
compile this unprefixed rulelist to the same grammar. -/
private def sourceChecker : IO (ByteArray → Bool) := do
  let text ← IO.FS.readFile "Interop/Sse/stream.abnf"
  let source := (text.replace "\r\n" "\n").replace "\n" "\r\n"
  let [g] := Abnf.Source.compile .rfc5234 source
    | throw (IO.userError "expected one grammar from HTML §9.2.5")
  unless Abnf.Source.compile .rfc7405 source == [g] do
    throw (IO.userError "ABNF editions disagree on the HTML grammar")
  if ok : Abnf.Covered g "stream" 64 then
    return fun bytes => (String.fromUTF8? bytes).any fun s =>
      Abnf.check g "stream" 64 ok (s.toList.map Char.toNat)
  throw (IO.userError "missing expansion certificate for the HTML grammar")

private structure Input where
  origin : String
  mime : String
  closed : Bool
  chunks : Array (List Nat)
  deriving FromJson

private def signal (closed : Bool) : Signal → Json
  | .retry n => Json.mkObj [("retry",toJson (toString n))]
  | .dispatch msg => Json.mkObj [
    ("type",toJson msg.eventType), ("data",toJson msg.data), ("origin",toJson msg.origin),
    ("lastEventId",toJson msg.lastEventId), ("delivered",toJson (deliver closed msg).isSome)]

private def observe (sourceWire : ByteArray → Bool) (i : Input) : IO Json := do
  let mut s := start i.origin
  let mut frames := #[]
  let mut chunks := #[]
  for chunk in i.chunks do
    if chunk.any (· > 255) then throw (IO.userError "expected bytes")
    let bs := (chunk.map Nat.toUInt8).toByteArray
    chunks := chunks.push bs
    let (t,out) := s.feed bs
    frames := frames.push (out.map (signal i.closed),t.buffers.lastEventId)
    s := t
  let all := joinChunks chunks.toList
  let wire := validWire all
  unless sourceWire all == wire do
    throw (IO.userError s!"adapted grammar disagrees with HTML §9.2.5 on {repr all.data}")
  let batch := Sse.read i.origin all
  unless batch == readChunks i.origin chunks.toList do
    throw (IO.userError "chunking changed the trace")
  return Json.mkObj [("type",toJson (mediaType i.mime)), ("wire",toJson wire),
    ("decoded",toJson (String.ofList (decode all))), ("frames",toJson frames),
    ("lastEventId",toJson s.finish.lastEventId), ("retry",toJson (s.finish.retry.map toString))]

def main : IO Unit := do
  let sourceWire ← sourceChecker
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let .ok request := Json.parse line >>= fromJson? (α := Input)
      | throw (IO.userError "expected SSE parameters and chunks")
    IO.println (← observe sourceWire request).compress
