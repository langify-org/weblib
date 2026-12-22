import HttpLean
import WeblibInterop.Http

/-! Observe an exchange under every standard method. Generated support
lists are deliberately independent of the grammar probes. -/
open Http Lean

private structure Input where
  method : String
  current : List String
  allow : String
  depth : String
  target : String
  media : String
  status : Nat
  names : List String
  n : Nat
  cap : Nat
  sent : Nat
  bits : Array Bool
  deriving FromJson

private def a := Uri.split "https://x/a"
private def z := Uri.split "https://x/z"

private def methods (i : Input) : Json :=
  let b := fun n => i.bits[n]!
  let known := Method.all.map Method.Purpose.name
  let impl := (if b 0 then ["GET"] else []) ++ (if b 1 then ["HEAD"] else []) ++
    (if b 2 then known.drop 2 else [])
  let support := Method.access known impl i.current i.method
  let later := if b 3 then a else z
  let cache : Method.Cache :=
    ⟨b 4,b 5,b 6,b 7,a,if b 8 then some a else if b 9 then some z else none⟩
  let process := fun (x : Nat) (s : Option Nat) => some (s.getD 0 + x + 1)
  let init := if b 10 then some i.cap else none
  let observe := fun (p : Method.Purpose) =>
    let eff := Method.effect p i.n process
    let retry : Method.Retry := ⟨b 11,Method.idempotent p,b 12,b 13,b 14⟩
    Json.mkObj [
      ("name",toJson p.name), ("safe",toJson (Method.safe p)), ("idem",toJson (Method.idempotent p)),
      ("once",toJson (eff init)), ("repeat",toJson (Method.repeatEffect eff (i.sent+1) init)),
      ("retry",toJson [retry.permitted,retry.advisable,retry.automatic (b 15) (b 16)]),
      ("action",toJson (Method.actionAllowed (Method.safe p) (b 17) (b 18))),
      ("ui",toJson (Method.presentation (Method.safe p) (b 19) (b 20) (b 21))),
      ("cache",toJson [Method.cacheable p,cache.store p,cache.reuse p "GET" later,
        cache.reuse p "HEAD" later,cache.reuse p "POST" later,Method.invalidates p i.status a later])]
  Json.mkObj [
    ("standard",toJson ((Method.standard i.method).map Method.Purpose.name)),
    ("known",toJson (Method.registered known i.method)), ("general",toJson (Method.generalPurpose impl)),
    ("special",toJson (Method.specializes (known.contains ·) i.current)),
    ("suggest",toJson (Method.suggested support)),
    ("extension",toJson (Method.extensionCache (b 22) (b 23))),
    ("all",toJson (Method.all.map observe))]

private def actions (i : Input) : Json :=
  let b := fun n => i.bits[n]!
  let bs := [i.n.toUInt8]
  let rep := Representation.mk [] bs
  let changed := {rep with data := bs ++ [1]}
  let accept := fun (x : Representation) => x.data.length == 2
  let sent := if b 24 then some (if b 25 then a else z) else none
  let report := if b 26 then some (if b 27 then [a,z] else [a]) else none
  let created := if b 28 then (if b 29 then [a,z] else [a]) else []
  let field := Field.mk "ETag" "v"
  let extra := Field.mk "X" "z"
  let later := Field.mk "Vary" "Accept"
  let get := [field,later]
  let head := (if b 30 then [field] else []) ++ (if b 31 then [later] else []) ++
    (if b 32 then [extra] else [])
  let resolutions := [Put.Resolution.consistent,.transform changed,.reconfigure (fun _ => b 33),
    .error i.status (b 34)]
  let validators := if b 35 then [field] else []
  let stored := if b 36 then rep else changed
  let sections : Sections := ⟨if b 37 then [field] else [extra],if b 38 then [] else [extra]⟩
  Json.mkObj [
    ("complete",toJson ((Retrieval.complete i.method rep).map fun r => (r.isSome,r.map (·.map UInt8.toNat)))),
    ("head",toJson (Retrieval.headAdvice (fun name => b 39 && name == "vary") get head)),
    ("unchanged",toJson (Retrieval.unchanged i.method a sent)),
    ("advice",toJson (Retrieval.contentAdvice i.method (b 40) (b 41) (b 42))),
    ("private",toJson (Retrieval.privateAdvice i.method (b 43))),
    ("post",toJson [Post.status i.status,Post.creationAdvice created i.status sent report,
      Post.seeOther [a] (sent.map fun u => (if b 44 then 303 else 307,u))]),
    ("put",toJson [Put.completed (b 10) i.status, Put.errorSuggestion (b 45) i.status,
      Put.storageAdvice (· == "etag") sections,
      Put.validators bs stored (b 46) (fun _ _ => b 47) validators,
      Put.targetAdvice (b 48) i.method, Put.redirect (b 49) (· == 307) i.status]),
    ("constraints",toJson (resolutions.map (Put.constraintAdvice accept (b 50) rep))),
    ("delete",toJson (Delete.advice (if !b 33 then .pending else if b 34 then .report else .done)))]

private def event : Tunnel.Event → Json
  | .attempt side bs => toJson ("send",side == .server,bs.map UInt8.toNat)
  | .closeBoth => toJson "close"
  | .discard xs ys => toJson ("drop",xs.map UInt8.toNat,ys.map UInt8.toNat)

private def tunnel (i : Input) : Json :=
  let b := fun n => i.bits[n]!
  let fields := (if b 51 then [Field.mk "Content-Length" "0"] else []) ++
    (if b 52 then [Field.mk "Transfer-Encoding" "chunked"] else [])
  let input := [i.n.toUInt8,1,2]
  let result := Tunnel.receive i.status fields
  let actions := Tunnel.shutdown (if b 53 then .client else .server) input [4] i.sent
  let routes := [Tunnel.Route.direct,.nextProxy,.reject i.status]
  Json.mkObj [
    ("port",toJson ((Tunnel.destination Tunnel.tcpPort i.target).map Prod.snd)),
    ("handles",toJson (routes.map (Tunnel.handles Tunnel.tcpPort i.target (b 54) (b 55) (b 56)))),
    ("safe",toJson (Tunnel.restricted [80,443] ["h:25"] i.target)),
    ("valid",toJson (Tunnel.response i.status fields)), ("ignore",toJson (result.1,result.2.map Field.name)),
    ("events",toJson (actions.map (·.map event)))]

private def diagnostic (i : Input) : Json :=
  let b := fun n => i.bits[n]!
  let allows := if b 57 then [Field.mk "ALLOW" i.allow] else []
  let fs := i.names.map fun name => Field.mk name "v"
  let headers := allows ++ fs ++ (if b 58 then [Field.mk "Content-Type" i.media] else [])
  let data : Option Octets := if b 40 then some [] else none
  let ms := if b 59 then some (MediaType.mk "text" "plain" []) else none
  let n := MaxForwards.parse i.depth
  let step := fun m => match MaxForwards.advance m i.cap n with
    | .pass value => toJson (value.map toString)
    | .respond => toJson false
  let trace := Message.mk ⟨1,1⟩ (.request "TRACE" (.ordinary a))
    ⟨fs,if b 60 then [⟨"Cookie","c"⟩] else []⟩ data
  let sensitive := fun (f : Field) => ["Cookie","Authorization"].contains f.name
  let likely := fun (f : Field) => sensitive f || (b 61 && f.name == "X")
  let (status,report) := Http.Trace.reflect likely trace
  Json.mkObj [
    ("allow",toJson (Allow.parse .sender i.allow)),
    ("advertise",toJson (Allow.advertises i.current headers)),
    ("response",toJson (Allow.response i.current i.status headers)),
    ("forwards",toJson (Allow.forwards headers (if b 62 then headers else fs))),
    ("depth",toJson (n.map toString)), ("steps",toJson (["TRACE","OPTIONS","GET"].map step)),
    ("target",toJson ((optionsTarget (if b 54 then .server else if b 55 then .ordinary a
      else .tunnel i.target)).map (· == .server))),
    ("features",toJson (optionsAdvice ["Allow","X"] headers)),
    ("content",toJson (["OPTIONS","TRACE","CONNECT"].map fun m => requestContent m data ms {} headers)),
    ("final",toJson (Http.Trace.final (b 63) n)),
    ("producer",toJson (Http.Trace.producer sensitive trace)),
    ("report",toJson (status,report.sections.headers.map Field.name,report.sections.trailers.map Field.name))]

private def observe (i : Input) : Json :=
  Json.mkObj [("token",toJson (isToken i.method)),("host",toJson (parseHost i.target).isSome),
    ("methods",methods i),("actions",actions i),("tunnel",tunnel i),("diagnostic",diagnostic i)]

def main : IO Unit := Interop.Http.report observe
