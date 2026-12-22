import HttpLean
import WeblibInterop.Http

/-! Observe a received status separately from a server's status choice.
Project the rebuilt request before adding fresh automatic fields. -/
open Http Lean

private structure Input where
  code : Nat
  method : String
  follow : Nat × String
  next : String
  seq : List Nat
  digits : String
  full : List String
  sent : List String
  bits : Array Bool
  deriving FromJson

private def x := Uri.split "https://x/a"
private def y := Uri.split "https://x/b"

private def designation : Status.Use → String
  | .defined => "defined" | .reserved => "reserved" | .deprecated => "deprecated"
  | .extension => "extension"

private def inspect (i : Input) : Json :=
  let b := fun n => i.bits[n]!
  let n := i.code
  let ps : List Protocol := if b 0 then [⟨"a",none⟩] else []
  let prior := if b 1 then [n] else []
  let view := Status.interpret (fun _ => b 2)
  let words := ["", "Wrong", "raison"]
  let body := if b 3 then some (if b 4 then [] else [1]) else none
  let trailers : Fields := if b 5 then [⟨"X","1"⟩] else []
  let interim := Status.InterimResponse.producer ⟨1,if b 6 then 1 else 0⟩ n
  Json.mkObj [
    ("wire",toJson (Status.parse i.digits)),("valid",toJson (Status.valid n)),
    ("class",toJson ((Status.classify n).map (·.digit))),
    ("understood",toJson ((none :: words.map some).map fun s => view (n,s))),
    ("use",toJson ((Status.designation n).map designation)),("final",toJson (Status.finish i.seq)),
    ("checks",toJson [
      Status.recovery n (if b 7 then 599 else 400), Status.heuristic n,
      Status.mayEstimate n (b 8) (b 9) (b 10),Status.endsAtHeaders n,
      Status.body i.method n body trailers,interim,
      Status.InterimResponse.forward prior n (b 11),Status.InterimResponse.mayIgnore prior n,
      Status.InterimResponse.keepSending (b 12) (b 13) (b 14) (b 15),
      Status.InterimResponse.switching n ps (if b 16 then some ps else none)])]

private def headers (i : Input) : Json :=
  let b := fun n => i.bits[n]!
  let make := fun (fs : List String) => fs.map fun name => Field.mk name "v"
  let rep := fun s => ["content-type","content-location","last-modified","etag","x-rep"].contains s
  let sent := make i.sent
  let full := make i.full
  let all := fun code =>
    [Status.requires rep code (b 17) full sent,
     Status.minimal rep (· == "content-type") (· == "last-modified") code (b 17) sent]
  let vs := sent.filter (fun f => names f.name ["etag","last-modified"])
  let av := full.filter (fun f => names f.name ["etag","last-modified"])
  let selected : Representation := ⟨sent,[1]⟩
  Json.mkObj [
    ("partial",toJson (all 206)), ("stored",toJson (all 304)),
    ("validators",toJson [Status.Success.validators i.method av vs,
      Status.Success.preferredPair (fun _ => b 18) vs,
      Status.Success.current selected (fun r f => r.metadata.contains f && b 19) vs])]

private def meaning : Status.Success.Meaning → String
  | .target => "target" | .metadata => "metadata" | .result => "result" | .action => "action"
  | .options => "options" | .echo => "echo" | .tunnel => "tunnel"

private def success (i : Input) : Json :=
  let b := fun n => i.bits[n]!
  let location := if b 20 then some y else none
  let created := (if b 21 then [x] else []) ++ (if b 22 then [y] else [])
  let update : Fields := [⟨"X","a"⟩]
  let body : Octets := if b 23 then [] else [1]
  let after := if b 24 then update else []
  let doc := if b 25 then 1 else 0
  let selected : Representation := ⟨[],[1,2,3]⟩
  let p : Status.Success.Part := ⟨"bytes","0-0",if b 26 then [1] else [2]⟩
  let ps := if b 27 then [p] else []
  let length := if b 28 then some (if b 29 then "01" else "3") else none
  Json.mkObj [
    ("ok",toJson ((Method.standard i.method).map fun m => meaning (Status.Success.ok m))),
    ("created",toJson ((Status.Success.created x location created).map (·.path))),
    ("checks",toJson [
      Status.Success.expectedContent i.method (b 30) (if b 31 then some body else none),
      Status.Success.noContentAdvice (b 32) (if b 33 then 204 else 200),
      Status.Success.accepted (b 34) (b 35) (if b 36 then some 200 else none),
      Status.Success.monitor (b 37) (b 38) (b 39) (b 40),
      Status.Success.nonAuthoritative (b 41) (if b 42 then 200 else 404) [1] body,
      Status.Success.view 204 0 1 update after doc,Status.Success.view 205 0 1 update after doc,
      Status.Success.partialResponse (b 43) selected (fun r part => part.data == r.data.take 1)
        ps [1] length,
      Status.Success.inspected (b 44) ps (if b 45 then ["0-0"] else [])])]

private def kind : Redirect.Kind → String
  | .choices => "choices" | .permanent => "permanent" | .temporary => "temporary"
  | .indirect => "indirect" | .stored => "stored" | .other => "other"

private def redirect (i : Input) : Json :=
  let b := fun n => i.bits[n]!
  let (n,m) := i.follow
  let fields : List Redirect.Item := [
    ⟨.connection,⟨"Connection","a"⟩,false,false,false⟩,
    ⟨.caller,⟨"X","a"⟩,false,false,false⟩,
    ⟨.origin,⟨"Host","x"⟩,false,false,false⟩,
    ⟨.caller,⟨"Authorization","opaque"⟩,false,b 46,b 47⟩,
    ⟨.caller,⟨"Content-Type","text/plain"⟩,false,false,false⟩,
    ⟨.cache,⟨"If-None-Match","*"⟩,false,false,false⟩,
    ⟨.caller,⟨"X","b"⟩,false,false,false⟩,
    ⟨.caller,⟨"X-Body","v"⟩,true,b 48,false⟩,
    ⟨.caller,⟨"Content-Length","5"⟩,false,false,false⟩,
    ⟨.proxy,⟨"Proxy-Authorization","opaque"⟩,false,false,false⟩]
  let plan : Redirect.Plan := ⟨x.render,"b#nav",n,m,i.next,fields,some [1,2,3,4,5]⟩
  let next := plan.rebuild (fun name => name == "x-body")
  let out := next.map fun req => Json.mkObj [
    ("target",toJson req.target.render), ("method",toJson req.method),
    ("fields",toJson (req.headers.map (fun f => (f.name,f.value)))),
    ("content",toJson (req.content.map List.length))]
  let k := Redirect.classify n
  let preferred := if b 49 then some y else none
  let location := if b 50 then some (if b 51 then y else x) else none
  let future := if b 52 then x else y
  let alts : List Redirect.Alternative := [⟨x,[]⟩,⟨if b 53 then y else x,[⟨"X","a"⟩]⟩]
  let stored : Representation := ⟨[],[1]⟩
  Json.mkObj [
    ("kind",toJson (k.map kind)),("next",toJson out),
    ("methods",toJson (["GET","HEAD","POST","PUT","PATCH"].map (Redirect.method n m))),
    ("checks",toJson [
      Redirect.mayFollow n location,Redirect.cautious (b 54) (b 55),
      Redirect.avoidCycle [x] future (b 56),Redirect.reviewed fields,
      k.any (fun c => Redirect.future c x [y] future),
      k.any (fun c => Redirect.edit (b 57) (b 58) (b 59) c),
      Redirect.locationAdvice n preferred location,
      Redirect.multiple alts,Redirect.listed m alts (if b 60 then some alts.reverse else none),
      Redirect.select (b 61) alts y,Redirect.indirect m (b 62) (b 63) (b 64),
      Redirect.note m y [future],Redirect.notModified i.method (if b 65 then 200 else 404) (b 66) (b 67),
      Redirect.reuse stored (if b 63 then stored else ⟨[],[]⟩) 200,Redirect.forward304 (b 60) (b 61)])]

private def observe (i : Input) : Json :=
  Json.mkObj [("status",inspect i),("headers",headers i),("success",success i),("redirect",redirect i)]

def main : IO Unit := Interop.Http.report observe
