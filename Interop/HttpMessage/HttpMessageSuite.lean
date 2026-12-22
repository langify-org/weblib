import HttpLean
import WeblibInterop.Http

/-! Probe one entire exchange per input. Preserve null versus an
empty byte sequence and keep trailers separate during observation. -/
open Http Lean

private structure Input where
  date : String
  retry : String
  year : Nat
  n : Nat
  method : String
  status : Nat
  major : Nat
  minor : Nat
  versions : List (Nat × Nat)
  wire : String
  lim : Option Nat
  location : Nat
  stream : Nat
  chunks : Option (List (List Nat))
  trailers : List (String × String)
  raw : String
  plan : List String
  bits : Array Bool
  deriving FromJson

private def stamp (t : Timestamp) := [t.year,t.month,t.day,t.hour,t.minute,t.second]

private def dates (i : Input) : Json :=
  let b := fun n => i.bits[n]!
  let now : Timestamp := ⟨i.year,11,6,8,49,37⟩
  let leap : Timestamp.LeapDays := fun y m d => (y,m,d) == (2016,12,31) && b 0
  let ts := readDate leap now i.date
  let fallback := fun s : String =>
    if s.endsWith " +0000" then
      (readDate leap now ((s.dropEnd 6).toString ++ " GMT")).head?
    else none
  let ref := ts.head?.getD now
  let state := if b 1 then ts.head?.map DateState.present |>.getD .invalid else DateState.absent
  let receipts := receiveDate (if b 2 then some now else none) (b 3) state
  let retry := retryAfter leap now i.retry
  Json.mkObj [
    ("syntax",toJson (!(parseDate i.date).isEmpty)), ("ts",toJson (ts.map stamp)),
    ("years",toJson ((parseDate i.date).map (DateParts.year now))),
    ("imf",toJson (formatDate leap ref)), ("sender",toJson (dateProducer leap i.date ref)),
    ("robust",toJson ((robustDate leap now (b 4) fallback i.date).map stamp)),
    ("request",toJson (requestDate leap (if b 1 then some i.date else none) ref)),
    ("origin",toJson (originDate (b 2) i.status (b 1))),
    ("sync",toJson (clockAdvice (b 2) (b 5))),
    ("retrySyntax",toJson (retrySyntax i.retry)),
    ("advice",toJson (dateAdvice now (if b 1 then some ref else none))),
    ("receipts",toJson (receipts.map fun x => (x.recorded.map stamp,match x.header with
      | .absent => Json.null | .invalid => toJson false | .present t => toJson (stamp t)))),
    ("retry",toJson (retry.map fun r => (match r with
      | .atTime t => toJson (stamp t) | .delay n => toJson (toString n),r.elapsed now 30))),
    ("waiting",toJson (match RetryAfter.meaning i.status with
      | .unavailable => "unavailable" | .redirectMinimum => "minimum" | .followUp => "follow"))]

private def versions (i : Input) : Json :=
  let b := fun n => i.bits[n]!
  let vs := i.versions.map fun (x,y) => Http.Version.mk x y
  let rep := fun (v : Http.Version) => (v.major,v.minor)
  let v := Http.Version.mk i.major i.minor
  let history : Http.Version.History := ⟨i.minor,b 6,b 7⟩
  let next := if b 8 then {v with major := v.major + 1}
    else if b 9 then {v with minor := v.minor + 1} else v
  let cs := [Http.Version.Change.incompatibleSyntax,.capabilities,.extension]
  Json.mkObj [
    ("parsed",toJson ((Http.Version.parse i.wire).map rep)),
    ("implicit",toJson ((Http.Version.identify i.major (if b 10 then some i.minor else none)).map rep)),
    ("selected",toJson ((Http.Version.select vs i.lim).map rep)),
    ("send",toJson [v.maySend vs,v.eligible vs i.lim,v.preferred vs i.lim]),
    ("lower",toJson (vs.map (Http.Version.workaround vs i.lim history))),
    ("fallback",toJson (vs.map (Http.Version.fallback vs v))),
    ("changes",toJson (cs.map (Http.Version.evolves v next))),
    ("control",toJson (v.carried.map (· == .firstLine)))]

private def parties (i : Input) : Json :=
  let b := fun n => i.bits[n]!
  let o : Origin := ⟨.https,"example",443⟩
  let c : Channel := ⟨b 11,fun _ => b 12,b 13,b 14⟩
  let roles := [Http.Role.userAgent,.origin,.proxy,.gateway,.tunnel]
  let bs := [i.n.toUInt8]
  Json.mkObj [
    ("agent",toJson (canInferAgent c o (b 15))),
    ("user",toJson (userChoice (b 11) (b 12) (b 13) (b 14) (b 15) (b 16) (b 17))),
    ("roles",toJson (roles.map fun r => (r.applies (b 18) (b 19)).map roles.idxOf)),
    ("relay",toJson (blindRelay bs (if b 20 then bs else []) (b 21) (b 22))),
    ("cache",toJson (roles.map fun r => cacheUse r (b 20) (b 21) (b 22)))]

private def trailers (i : Input) (s : Sections) : Json :=
  let b := fun n => i.bits[n]!
  let rules : TrailerRules := {
    understands := (· != "x-missing")
    permitted := (· != "x-other")
    early := (· == "content-length")
    repeated := (· != "x-single")
    lists := fun k => k == "x-sum" || k == "x-other"
    essential := fun k => k == "x-single"
    merge := fun k => if k == "x-sum" then some (fun hs f => hs ++ [f]) else none }
  let fs := s.trailers
  let caps := fun (ls : Fields) => ls.map fun f => (f.name,f.value)
  let actions := [TrailerRules.Action.discard,.retain,.merge]
  let start := {s with trailers := []}
  Json.mkObj [
    ("sender",toJson (trailerNames .sender i.raw)),
    ("recipient",toJson (trailerNames (.recipient i.minor) i.raw)),
    ("valid",toJson (rules.producer (b 23) (b 24) (if b 25 then some fs else none))),
    ("allowed",toJson (fs.map fun f => (rules.allowed f.name,rules.defined f.name))),
    ("advice",toJson (rules.preferred fs)), ("plan",toJson (advertises s.headers i.plan)),
    ("accept",toJson (acceptsTrailers (b 26) (b 27) [b 28,b 29])),
    ("end",toJson (actions.map fun a => (rules.process (fun _ => a) start fs).map
      fun out => (caps out.headers,caps out.trailers)))]

private def purpose : PayloadKind → String
  | .none => "none" | .tunnel => "tunnel" | .stream => "stream"

private def identifier : Identified → String
  | .absent => "absent" | .target => "target" | .modified => "modified"
  | .parts => "parts" | .claimed u => u.path | .unidentified => "unknown"

private def observe (i : Input) : Json :=
  let b := fun n => i.bits[n]!
  let target : Uri.Components := {scheme := some "http",authority := some "x",path := "/a"}
  let loc := [none,some target,some {target with path := "/b"}][i.location]!
  let req := Pending.mk 0 i.method (.ordinary target) (b 30)
  let other := Pending.mk 1 "HEAD" (.ordinary target) (b 31)
  let pending := if b 32 then [req,other] else [req]
  let mode := if b 33 then Correlation.ordered else .stream i.stream
  let transfer : Transfer := ⟨⟨i.major,i.minor⟩,
    if b 34 then .response i.status none else .request i.method req.target,
    [⟨"Trailer",i.raw⟩],i.chunks.map (·.map (·.map Nat.toUInt8)),
    i.trailers.map fun (k,v) => ⟨k,v⟩⟩
  let msg := assemble transfer
  let frames := [Framing.length i.minor,.explicitEnd (b 35),.implicitClose]
  let rid := requestIdentity loc
  let sid := responseIdentity i.method i.status target loc
  Json.mkObj [
    ("date",dates i),("versions",versions i),("parties",parties i),
    ("trailer",trailers i msg.sections),
    ("data",toJson (msg.content.map (·.map UInt8.toNat))),
    ("method",toJson (match msg.control with | .request m _ => toJson m | .response s _ => toJson s)),
    ("frames",toJson (frames.map (Framing.complete (msg.content.getD []).length (b 36) (b 37)))),
    ("kind",toJson (purpose (payload i.method i.status))),
    ("valid",toJson (responseContent i.method i.status msg.content)),
    ("resources",toJson ([rid,sid].map fun x => (identifier x,x.trust (b 38)))),
    ("request",toJson ((correlate mode pending).map (·.id))),
    ("obligation",toJson (continueRequest req (b 39) (b 37))),
    ("abandon",toJson (mayAbandon i.n 32 (b 34))),
    ("interpret",toJson ((interpretResponse mode pending msg).map fun (p,k) => (p.id,purpose k)))]

def main : IO Unit := Interop.Http.report observe
