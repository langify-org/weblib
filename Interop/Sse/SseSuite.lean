import SseLean
import Lean.Data.Json

open Lean Sse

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

private def observe (i : Input) : IO Json := do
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
  let batch := Sse.read i.origin all
  unless batch == readChunks i.origin chunks.toList do
    throw (IO.userError "chunking changed the trace")
  return Json.mkObj [("type",toJson (mediaType i.mime)), ("wire",toJson (validWire all)),
    ("decoded",toJson (String.ofList (decode all))), ("frames",toJson frames),
    ("lastEventId",toJson s.finish.lastEventId), ("retry",toJson (s.finish.retry.map toString))]

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let .ok request := Json.parse line >>= fromJson? (α := Input)
      | throw (IO.userError "expected SSE parameters and chunks")
    IO.println (← observe request).compress
