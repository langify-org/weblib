import HttpDecide
import Lean.Data.Json

/-! JSONL adapter for RFC 9110 §§5 and 8.3. Each JSON string is a
lossless byte carrier (code points 0–255), never a UTF-8 decoding. -/

open Lean Http

private structure Input where
  kind : String
  raw : String
  other : String
  fields : List (String × String)
  keys : List String
  body : String
  parts : List String
  deriving FromJson

private def wire (s : String) : Octets := s.toList.map (·.toNat.toUInt8)
private def string (xs : Octets) := String.ofList (xs.map fun b => Char.ofNat b.toNat)

private def selects (keys : List Octets) (s : Section) :=
  let ix := index s
  keys.map fun k => (ix.lookup k).map string

private def fieldSection (i : Input) : Json := Id.run do
  let keys := i.keys.map wire
  let raw := i.fields.map fun (n, v) => Field.mk (wire n) (wire v)
  let some fs := extract .reject raw | return .null
  let repeated : Option (List Octets) := match ContentType.observe fs with
    | .repeated a b rest => some (a :: b :: rest)
    | _ => none
  let forward := Proxy.forward .reject 64 (fun _ => .pass) {headers := raw}
  let options := (Proxy.readOptions 64 fs).map (fun xs => (xs.getD []).map (string ∘ foldCase))
  return Json.mkObj [
    ("repeated", toJson (repeated.map (·.map string))), ("options", toJson options),
    ("ordered", toJson (fs.map fun f => (string f.name, string f.value))),
    ("distinct", toJson (selects keys fs)),
    ("joined", toJson (keys.map fun k => (commaSP (lookupAll k fs)).map string)),
    ("relayed", toJson (forward.map fun out => selects keys out.headers))]

private def entries (ps : Parameters) := ps.entries.map (string ∘ Parameter.spell)

private def media (surface : MediaType) : Json :=
  let m := surface.decode
  let params := m.parameters.map fun (n, v) => (string (foldCase n), string v)
  Json.mkObj [
    ("essence", toJson (string (foldCase m.type ++ 47 :: foldCase m.subtype))),
    ("entries", toJson (entries surface.parameters)), ("params", toJson params), ("unique", toJson m.uniqueNames),
    ("charset", toJson (m.charset.map string))]

private def multipart (s body : Octets) : Json := Id.run do
  let some m := parseMedia s | return .null
  let some b := Multipart.boundary m | return .null
  let some parts := Multipart.separate .recipient m body | return .null
  return Json.mkObj [
    ("boundary", toJson (string b)),
    ("payloads", toJson (parts.map fun part => part.payload.map string))]

private def partFields (s body : Octets) : Json := Id.run do
  let some m := parseMedia s | return .null
  let some es := Multipart.readEntities .recipient m body | return .null
  let readings : Option (List Json) := es.mapM fun part => do
    let e ← Multipart.defaultType m part.part
    return Json.mkObj [
      ("fields", toJson (part.headers.map fun (h : Multipart.Header) => (string h.name, string h.body))),
      ("default", toJson (string (e.type ++ 47 :: e.subtype)))]
  return toJson readings

private def clock : Timestamp := ⟨2026, 1, 1, 0, 0, 0⟩

private def date (s : Octets) : Json :=
  let table : Timestamp.LeapTable := fun y m d =>
    if (y, m, d) = (2016, 12, 31) then .positive else .ordinary
  let instant := Date.parse table Date.upcoming clock s
  Json.mkObj [("syntax", toJson (Date.parseParts s).isSome),
    ("utc", toJson (instant.map fun t => [t.year, t.month, t.day, t.hour, t.minute, t.second])),
    ("output", toJson ((instant.bind (Date.render table)).map string))]

private def observe (i : Input) : Json :=
  let s := wire i.raw
  match i.kind with
  | "typePair" | "countPair" | "boundaryPair" =>
    toJson (do
      let a ← parseMedia s
      let b ← parseMedia (wire i.other)
      return Media.equivalent .standard a b : Option Bool)
  | "quoteStyle" | "preferred" => toJson ((ContentType.rewrite .standard s).map string)
  | "tokenPair" => toJson ([s, wire i.other].map fun x => (ContentType.rewrite .standard x).map string)
  | "fields" => fieldSection i
  | "boundary" => toJson (Multipart.isBoundary s)
  | "compose" =>
    let m : Media := ⟨⟨bytes "multipart", bytes "mixed"⟩, [(bytes "boundary", s)]⟩
    let hs := i.fields.map fun (k,v) => Multipart.Header.mk (wire k) (32 :: wire v) []
    let es := i.parts.map fun payload => Multipart.Entity.mk hs (some (wire payload))
    -- Match the writer's permitted empty epilogue (Reads.epilogue).
    toJson ((Multipart.writeEntities m es).map fun body => string (body ++ Multipart.crlf))
  | "partFields" => partFields s (wire i.body)
  | "multipart" | "padded" | "lfOnly" => multipart s (wire i.body)
  | "date" | "timeError" | "pivot" | "dateSyntax" => date s
  | "list" => toJson ((ListRule.Scanner.token.sender {} s).map (·.map string))
  | "quotedList" =>
    toJson ((ListRule.Scanner.quoted.receive {} 64 s).map (·.map (string ∘ Quoted.decode)))
  | "lex" | "comment" | "quote" | "quoted" => Json.mkObj [
      ("token", toJson (isToken s)), ("field-value", toJson (isFieldValue s)),
      ("afterTrim", toJson (isFieldValue (trim s))),
      ("OWS", toJson (Space.optional.check s)), ("RWS", toJson (Space.required.check s)),
      ("BWS", toJson (Space.bad.check s)), ("quoted-string", toJson (parseQuoted s).isSome),
      ("decoded", toJson ((unquote s).map string)), ("comment", toJson (Comment.parse s).isSome),
      ("events", toJson ((Comment.parse s).map (·.map (string ∘ Comment.Event.spell)))),
      ("fragments", toJson ((parseQuoted s).map (·.map (string ∘ Fragment.spell))))]
  | "parameters" => toJson ((Parameters.parse s).map entries)
  | _ => toJson ((parseMediaType s).map media)

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let .ok request := Json.parse line >>= fromJson? (α := Input)
      | throw (IO.userError "expected an HTTP sample")
    unless (request.raw :: request.other :: request.body :: request.parts ++ request.keys ++
        request.fields.flatMap fun (k,v) => [k,v]).all (·.toList.all (·.toNat ≤ 255)) do
      throw (IO.userError "invalid byte carrier")
    IO.println (observe request).compress
