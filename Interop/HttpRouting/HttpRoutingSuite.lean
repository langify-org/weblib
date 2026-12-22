import HttpLean
import WeblibInterop.Http

/-! Observe both message sections, the full Via history and the
negotiation of the next protocol on the existing connection. -/
open Http Lean

private structure Input where
  raw : String
  via : String
  upgrade : String
  ext : String
  port : Option String
  agent : Nat
  hops : List Nat
  requested : List String
  selected : List String
  status : Nat
  bits : Array Bool
  deriving FromJson

private def connections (i : Input) : Json :=
  let b := fun n => i.bits[n]!
  let fs : Fields := [⟨"X","a"⟩,⟨"Cache-Control","private"⟩,⟨i.ext,"0"⟩,⟨"Y","b"⟩] ++
    (if b 0 then [⟨"Connection",i.raw⟩] else []) ++
    (if b 1 then [⟨"cONNECTION","x"⟩] else []) ++
    [⟨"X","c"⟩,⟨"TE","trailers"⟩,⟨"Upgrade","b"⟩]
  let s : Sections := ⟨fs,[⟨"x","t"⟩,⟨i.ext,"2"⟩,⟨"Z","s"⟩,⟨"Keep-Alive","f"⟩]⟩
  let r : Connection.Rules := ⟨b 2, fun n => ["te","upgrade"].contains n, (· == "cache-control")⟩
  let msg : Http.Message := ⟨⟨1,1⟩,.response i.status none,s,some [0,1]⟩
  let fields := fun (xs : Fields) => xs.map (fun f => (f.name,f.value))
  let opts := Connection.options (.recipient 3) fs
  let raw := Connection.options .sender [⟨"Connection",i.raw⟩]
  let out := Connection.forward 3 (b 3) ⟨2,0⟩ msg
  let nominations := (opts.head?.join).getD []
  Json.mkObj [
    ("syntax",toJson raw), ("options",toJson opts), ("producer",toJson (r.producer s)),
    ("ignore",toJson (r.ignore nominations ⟨"UpGrAdE",""⟩)),
    ("reserved",toJson (Connection.reserve (b 4) "foo" (if b 5 then ["FOO"] else ["X"]))),
    ("out",toJson (out.map fun m => Json.mkObj [
      ("version",toJson m.version.major),("headers",toJson (fields m.sections.headers)),
      ("trailers",toJson (fields m.sections.trailers)),("body",toJson (m.content.map (·.map UInt8.toNat)))]))]

private def forwarding (i : Input) : Json :=
  let b := fun n => i.bits[n]!
  let u := Uri.split "https://x/a?q"
  let v := Uri.split "http://p/b"
  let a : Address := ⟨u,.https,⟨none,"x",none⟩⟩
  let o : Origin := ⟨.https,"x",443⟩
  let c : Routing.Client := ⟨fun _ => b 6,fun _ => if b 7 then some v else none⟩
  let p : Peer := ⟨⟨b 8,fun _ => b 9,b 10,b 11⟩,1,o,true,[],443,fun _ => [],fun _ => false,[]⟩
  let next := if b 12 then u else v
  let own := if b 13 then [o] else []
  let route := (c.route u).map fun
    | .cache => "cache" | .proxy uri => uri.path | .handler scheme => scheme
  let after := if b 14 then "n" else if b 15 then "n.net" else "m"
  let code := if b 16 then 200 else 404
  Json.mkObj [
    ("route",toJson route), ("path",toJson (Routing.returnPath i.hops)),
    ("buffer",toJson ((Routing.buffer (i.hops.map fun n => [n.toUInt8,0])).map (·.map UInt8.toNat))),
    ("checks",toJson [
      Routing.dispatch u (if b 17 then u else v) u next (b 8),Routing.originDispatch p a next,
      Routing.loopSafe own o (b 18),Routing.handleLocal own o (b 19),
      Routing.extensions (b 20) (b 21) (b 22),Routing.hostChange (b 23) "net" "n" after,
      Routing.pathChange u next (if b 24 then some (v.path,v.query) else none),
      Routing.contentChange (b 25) (some [1]) (if b 26 then some [1] else none),
      Routing.transformationStatus (b 27) code (if b 28 then 203 else code),
      Routing.headerAdvice (b 29) (b 30) (b 31) (b 32) ["a"] (if b 33 then [] else ["a"])])]

private def showVia (v : Via) : Json :=
  .arr #[toJson v.received.name,toJson v.received.version,toJson v.byName,
    toJson v.port,toJson (v.comment.map (·.raw))]

private def history (i : Input) : Json :=
  let b := fun n => i.bits[n]!
  let x : Via := ⟨⟨none,"1.1"⟩,"x",i.port,some ⟨"(a)",true⟩⟩
  let y : Via := {x with byName := "y", comment := none}
  let z : Via := {x with byName := "z", received := if b 34 then x.received else ⟨none,"1.0"⟩}
  let r : Via := {x with byName := "r", port := none}
  let hop : Via.Hop :=
    ⟨⟨"http",some (if b 35 then "1.1" else "1.0")⟩, "x",some "r",i.port,b 36⟩
  let agent : Via.Agent := match i.agent with
    | 0 => .proxy | 1 => .gatewayRequest | _ => .gatewayResponse
  let added := if b 37 then none else if b 38 then some r else some x
  let sel : Via.Selection := ⟨[r],⟨x,1,b 39⟩,
    [(⟨y,1,true⟩,b 40),(⟨z,if b 41 then 1 else 2,b 42⟩,b 43)]⟩
  Json.mkObj [
    ("syntax",toJson ((Via.parse .sender i.via).map (·.map showVia))),
    ("port",toJson ((Via.portMeaning (some 80) (b 44) i.port).join.map toString)),
    ("records",toJson [Via.records hop r,Via.records hop y,Via.records hop x]),
    ("push",toJson ((Via.push agent hop [y,z] added).map (·.map showVia))),
    ("comment",toJson (Via.removesComment x (if b 45 then {x with comment := none} else y))),
    ("protect",showVia (Via.protect (b 46) (fun _ => if b 47 then some "a" else none) x)),
    ("collapse",toJson ((sel.collapse r).map (·.map showVia))), ("advised",toJson sel.advised)]

private def negotiation (i : Input) : Json :=
  let b := fun n => i.bits[n]!
  let ps := fun (xs : List String) => xs.map fun n => Protocol.mk n none
  let code := fun (p : Protocol) => if p.name.toLower == "a" then 1 else
    if p.name.toLower == "b" then 2 else 3
  let field := if b 48 then some (ps i.selected) else none
  let version : Version := ⟨1,if b 49 then 1 else 0⟩
  let offers := Upgrade.invitation version (some (ps i.requested))
  let opts := if b 50 then ["UPGRADE"] else ["close"]
  let link : Upgrade.Link := ⟨"tcp",1⟩
  let next : Upgrade.Link := ⟨if b 51 then "tcp" else "udp",if b 52 then 1 else 2⟩
  let x : Upgrade.Exchange :=
    ⟨link,if b 53 then "OPTIONS" else "POST",.ordinary (Uri.split "http://a"),b 54⟩
  let selected := field.getD []
  Json.mkObj [
    ("syntax",toJson ((Upgrade.parse .sender i.upgrade).map (·.map fun p => (p.name,p.version)))),
    ("offers",toJson (offers.map (·.name))),
    ("match",toJson (Protocol.matchesName ⟨"T",some "V"⟩ ⟨"t",some (if b 55 then "V" else "v")⟩)),
    ("checks",toJson [Upgrade.producer opts field,Upgrade.preference code (ps i.requested),
      Upgrade.layers code offers selected,
      Upgrade.advertises code code (fun p => code p < 3) offers i.status field,
      Upgrade.switch x next (b 56) (if b 57 then [103,100] else [103]),
      Upgrade.resumes x (if b 58 then x.method else "PUT") x.target (b 59),
      Upgrade.clientStart (b 60) (if b 61 then 4 else 3) 4])]

private def observe (i : Input) : Json :=
  Json.mkObj [("connection",connections i),("routing",forwarding i),
    ("history",history i),("negotiation",negotiation i)]

def main : IO Unit := Interop.Http.report observe
