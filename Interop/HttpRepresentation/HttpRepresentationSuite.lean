import HttpLean
import WeblibInterop.Http

/-! Observe the actual lengths and metadata keys. Tagging transforms
make order visible in both directions without implementing compression. -/
open Http Lean

private structure Input where
  size : Nat
  len : String
  lengths : List String
  declared : Option String
  code : String
  applied : List String
  fs : List String
  coding : String
  tag : String
  raw : String
  location : String
  method : String
  status : Nat
  priority : List Nat
  budget : Nat
  bits : Array Bool
  deriving FromJson

private def lengths (i : Input) : Json :=
  let b := fun n => i.bits[n]!
  let known := if b 0 then some i.size else none
  let c : ContentLength.Context := ⟨i.method,i.status,known,i.size⟩
  let policies := [ContentLength.Policy.strict,.repair,.recipient i.budget]
  Json.mkObj [
    ("decimal",toJson ((ContentLength.parse i.len).map toString)),
    ("read",toJson (policies.map fun p => (ContentLength.read p i.lengths).map toString)),
    ("send",toJson (ContentLength.request i.size i.declared)),
    ("advice",toJson (ContentLength.requestAdvice (b 1) (b 2) (b 3) i.declared.isSome)),
    ("expected",toJson c.expected), ("response",toJson (c.response i.declared)),
    ("recommended",toJson (c.advice (b 3) (b 4) i.declared.isSome)),
    ("forward",toJson (policies.take 2 |>.map fun p => ContentLength.forwards p known i.lengths i.declared))]

private def kind : Coding.Kind → String
  | .compress => "compress" | .deflate => "deflate" | .gzip => "gzip" | .extension n => n

private def marker : Coding.Kind → UInt8
  | .compress => 1 | .deflate => 2 | .gzip => 3 | .extension n => (4+n.length).toUInt8

private def bytes (xs : Octets) := xs.map UInt8.toNat

private def coding (i : Input) : Json :=
  let b := fun n => i.bits[n]!
  let fs := i.fs.map fun raw => Field.mk "Content-Encoding" raw
  let k := Coding.recognize true i.code
  let codecs := i.applied.map (Coding.recognize true)
  let formats := [Coding.Format.adaptiveLzw,.deflate (b 5),.gzip (b 6),.extension i.code.toLower]
  let media := fun (_ : MediaType) (n : Nat) => some [0,n.toUInt8]
  let add : Coding.Transform := fun alg data => some (marker alg :: data)
  let remove : Coding.Transform := fun alg data => checked (data.head? == some (marker alg)) data.tail
  let content := Coding.encode media add ⟨"application","binary",[]⟩ codecs i.size
  let received := if b 7 then content else some [255]
  Json.mkObj [
    ("names",toJson (Coding.parse .sender i.coding)),
    ("order",toJson (Coding.declares i.applied fs)),
    ("preferred",toJson (Coding.preferred (["compress","deflate","gzip","identity"].contains ·) i.applied)),
    ("unsupported",toJson (Coding.unsupported (fun s => s != "br" && s != "gzip") i.applied)),
    ("reject",toJson (Coding.codingRejection (fun s => s != "br" && s != "gzip") i.applied
      (if b 16 then some 415 else none))),
    ("kind",toJson [kind k,kind (Coding.recognize false i.code)]),
    ("stream",toJson (formats.map (Coding.conforms k))),
    ("coded",toJson (content.map bytes)),
    ("decoded",toJson ((received.bind (Coding.decode remove codecs)).map bytes))]

private def language (i : Input) : Json :=
  let headers := if i.bits[8]! then [Field.mk "Content-Language" i.raw] else []
  let role := ListRole.recipient i.budget
  Json.mkObj [
    ("tag",toJson (Language.tag i.tag)), ("case",toJson (Language.same i.tag i.tag.toLower)),
    ("names",toJson (Language.parse .sender i.raw)),
    ("audience",toJson ((Language.audience role headers).map fun
      | .all => Json.null | .named xs => toJson xs))]

private def location (i : Input) : Json :=
  let b := fun n => i.bits[n]!
  let target := Uri.split "http://x/a/b"
  let uri := ContentLocation.resolve target.render i.location
  let c : ContentLocation.Context := ⟨i.method,i.status,["PUT","POST"].contains i.method,
    target,if b 9 then uri else none⟩
  let created : Timestamp := ⟨2026,1,1,0,0,0⟩
  let rs := ([0,1,2] : List Nat).map fun n => Representation.mk [] [n.toUInt8]
  let rank := fun (r : Representation) =>
    let n := i.priority[rs.idxOf r]?.getD 0
    if n == 0 then none else some n
  let selected := Representation.select rank rs
  let rep := Representation.mk [] [i.size.toUInt8]
  let hypothetical := fun (_ : Timestamp) (_ : Uri.Components) =>
    some (if b 10 then 200 else 404,if b 11 then rep else {rep with data := []})
  let source := Representation.metadataSource i.method (b 12) (if b 13 then some [1] else none) rep.data
  let fs := [Field.mk "Content-location" i.location,Field.mk "Content-Type" "a/b"]
  let saved := uri.map fun u => ContentLocation.update (i.method,target) fs u (b 14)
  Json.mkObj [
    ("chosen",toJson (selected.map (fun r => bytes r.data))),
    ("source",toJson (source.map fun
      | .enclosed xs => ("enclosed",bytes xs)
      | .forHead xs => ("head",bytes xs)
      | .referenced xs => ("selected",bytes xs))),
    ("valid",toJson (ContentLocation.valid i.location)), ("uri",toJson (uri.map Uri.Components.render)),
    ("claim",toJson (uri.map fun u => ContentLocation.corresponds created u rep hypothetical)),
    ("trust",toJson (uri.map fun u => c.trust u (b 15))),
    ("meaning",toJson ((uri.bind c.interpret).map fun
      | .current => "current" | .created => "created" | .negotiated => "negotiated" | .report => "report")),
    ("save",toJson (saved.map fun out => (out.semantics.1,out.semantics.2.render,
      out.metadata.map (·.name),out.history.map Uri.Components.render)))]

private def observe (i : Input) : Json :=
  Json.mkObj [("length",lengths i),("coding",coding i),("language",language i),("location",location i)]

def main : IO Unit := Interop.Http.report observe
