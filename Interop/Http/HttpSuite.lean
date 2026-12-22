import HttpLean
import Lean.Data.Json

/-! Observe specification-level results. Distinguish no reading, a
reading with an empty value, and multiple different readings. -/
open Lean Http

private abbrev Lines := List (String × String)

private structure Input where
  name : String
  key : String
  raw : String
  ws : String
  quoted : String
  comment : String
  csv : String
  low : Nat
  high : Nat
  budget : Nat
  suffix : String
  media : String
  other : String
  charset : String
  boundary : String
  breaks : List String
  headers : Lines
  trailers : Lines
  output : Lines
  limit : Nat
  total : Nat
  take : Nat
  action : Nat
  status : Option Nat
  bits : Array Bool
  deriving FromJson

private def fields (fs : Lines) : Fields := fs.map fun (k,v) => ⟨k,v⟩
private def lines (fs : Fields) : Lines := fs.map fun f => (f.name,f.value)
private def showView : FieldView → Json
  | .absent => toJson ["absent"]
  | .combined v => toJson ["combined", v]
  | .separate vs => toJson ("separate" :: vs)
  | .duplicate vs => toJson ("duplicate" :: vs)

private def fieldResult (i : Input) : Json :=
  let b := fun n => i.bits[n]!
  let fs := fields i.headers
  let ts := fields i.trailers
  let gs := fields i.output
  let msg := Sections.mk fs ts
  let k := i.key.toLower
  let lists := fun n => n == "accept" || n == "x-list"
  let proxy : Proxy := ⟨if b 0 then [k] else [],
    (fun n => b 1 && n == k), (fun n => b 2 && n == k)⟩
  let known := fun n => (n == "host" && b 3) || (n == "connection" && b 4) || n == "date"
  let semantic := fun (m : Sections) => values (if b 5 then k else "date") (m.headers ++ m.trailers)
  let dict : Dictionary String :=
    ⟨fun maj n vs => toString maj ++ n ++ String.intercalate "," vs,
     fun maj min n => toString maj ++ "." ++ toString min ++ n⟩
  let xs := values i.key fs
  Json.mkObj [
    ("sameName", toJson (sameName i.key (if b 12 then i.name else k))), ("values", toJson xs),
    ("meaning", toJson ([1,2].map fun v => dict.meaning 1 v i.key xs)),
    ("ignorable", toJson (ignorable semantic k msg)),
    ("view", toJson ((combine lists (b 6) i.ws i.key fs).map showView)),
    ("joined", toJson ((combine lists true " " i.key fs).map showView)),
    ("sameOrder", toJson (sameOrder fs gs)), ("sender", toJson (Sections.check lists msg)),
    ("pass", toJson (lines (proxy.forward fs))), ("forwards", toJson (proxy.check fs gs)),
    ("header", toJson (lines (relevant known fs))), ("trailer", toJson (lines (relevant known ts))),
    ("core", toJson (recognizesCore known)),
    ("priority", toJson (controlFirst (fun n => n == "host" || n == "date") fs)),
    ("apply", toJson (mayApply (b 7) (b 8)))]

private def limitResult (i : Input) : Json :=
  let b := fun n => i.bits[n]!
  let limits : Limits := ⟨i.limit, 2 * i.limit, 4 * i.limit⟩
  let sizes : FieldSizes := ⟨i.headers.map (fun (k,v) => k.length + 1 + v.length),
    [(",".intercalate (values i.key (fields i.headers))).length],i.total⟩
  let action : Excess := match i.action with
    | 0 => .reject
    | 1 => .discard
    | _ => .truncate i.take
  let client := clientLimit i.limit i.raw (b 9) (b 10) action
  Json.mkObj [("fits",toJson (limits.fits sizes)), ("server",toJson (limits.server sizes i.status)),
    ("client",toJson (client.map Option.toList)),
    ("trim",toJson (trim i.raw)), ("clean",toJson (recover ⟨b 11,b 12⟩ i.raw)),
    ("ascii",toJson (newFieldValue i.raw))]

private def parameter (p : Parameter) : Json :=
  toJson (p.name, p.value.text, match p.value with | .token _ => false | .quoted _ => true)

private def media (m : MediaType) : Json :=
  toJson (m.type, m.subtype, m.parameters.map (·.map parameter))

private def decision : TypeDecision → Json
  | .declared m => media m
  | .octetStream => toJson "default"
  | .examine => toJson "examine"

private def mediaResult (i : Input) (ms ns : List MediaType) : Json :=
  let b := fun n => i.bits[n]!
  let rules : ParameterRules := ⟨(fun n => n != "x" || b 13), (fun n => n == "k" && b 14)⟩
  let registry : Registry := ⟨["host","content-type","set-cookie","accept"].contains,
    ["text/plain","text/html","text/event-stream","application/json","multipart/form-data"].contains,
    ["utf-8","us-ascii"].contains⟩
  let fs := fields i.headers
  let cs := if b 15 then [] else ["gzip"]
  let target := (describes (b 16) cs).map fun | .selected => "selected" | .enclosed => "enclosed"
  Json.mkObj [
    ("key",toJson (ms.map fun m =>
      let key := MediaType.normalize rules m
      (key.type,key.subtype,lines key.parameters))),
    ("equivalent",toJson (ms.flatMap fun m => ns.map (MediaType.equivalent rules m))),
    ("charset",toJson (charsetMatches i.charset i.charset.toLower)),
    ("charsets",toJson (ms.map registry.charsetsRegistered)),
    ("registry",toJson (ms.map (Registry.recommended registry i.key))),
    ("multipart",toJson (ms.map (multipart · i.boundary i.breaks))),
    ("target",toJson target), ("sends",toJson (sendsType rules (b 17) ns.head? fs)),
    ("permitted",toJson ((contentTypes fs).eraseDups.map decision)),
    ("resolved",toJson ((chooseType (b 18) fs).eraseDups.map fun d =>
      (d.resolve ms.head?).map media)),
    ("chosen",toJson ((chooseType (b 18) fs).eraseDups.map decision))]

private def observe (i : Input) : Json :=
  let b := fun n => i.bits[n]!
  let spaces := [Space.optional, .required, .bad]
  let qs := Grammar.parse Grammar.quoted i.quoted
  let cm := parseComment true i.comment
  let ps := (parseParameters i.suffix).eraseDups
  let ms := (parseMedia i.media).eraseDups
  let ns := (parseMedia i.other).eraseDups
  let bounds : Bounds := ⟨i.low,if b 19 then some i.high else none⟩
  let lists := [ListRole.sender, .recipient i.budget].map fun role =>
    (parseList role bounds Grammar.value i.csv).eraseDups.map (·.map ParameterValue.text)
  Json.mkObj [
    ("syntax",toJson ([isToken i.name, isFieldValue i.raw] ++
      spaces.map (·.check i.ws) ++ [!qs.isEmpty,!cm.isEmpty,!ps.isEmpty,!ms.isEmpty,!ns.isEmpty])),
    ("space",toJson (spaces.map fun s => (s.generate i.ws,s.preferred (b 19) (b 20) i.ws,s.normalize i.ws))),
    ("unquote",toJson (unquote i.quoted)), ("escape",toJson (qs.map Quoted.preferred)),
    ("comment",toJson cm), ("allowed",toJson (parseComment (b 20) i.comment)),
    ("parameters",toJson (ps.map (·.map (·.map parameter)))), ("lists",toJson lists),
    ("media",toJson (ms.map media)), ("other",toJson (ns.map media)),
    ("fields",fieldResult i), ("limits",limitResult i), ("meaning",mediaResult i ms ns)]

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let .ok request := Json.parse line >>= fromJson? (α := Input)
      | throw (IO.userError "expected HTTP field input")
    IO.println (observe request).compress
