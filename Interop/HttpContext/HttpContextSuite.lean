import HttpLean
import WeblibInterop.Http

/-! Observe complete readings, per-role advice, the decision at receipt
of the head and the follow-up trace on the same exchange. -/
open Http Lean

private structure Input where
  q : String
  weight : String
  te : String
  expect : String
  «from» : String
  agent : String
  server : String
  referer : String
  location : String
  status : Nat
  original : Option String
  version : Nat
  bits : Array Bool
  deriving FromJson

private def showCap : TE.Capability → Json
  | .trailers => .str "trailers"
  | .accepts v q => .arr #[toJson v.name,toJson v.parameters,toJson q.val]

private def transfer (i : Input) : Json :=
  let b := fun n => i.bits[n]!
  let qs := Quality.parse i.q
  let ws := Quality.weight i.weight
  let e := Quality.effective qs.head?
  let caps := TE.read .sender i.te
  let opts := if b 0 then ["Te"] else ["Upgrade"]
  Json.mkObj [
    ("q",toJson (qs.map Fin.val)), ("weight",toJson (ws.map Fin.val)), ("effective",toJson e.val),
    ("accepted",toJson (Quality.acceptable e)), ("preferred",toJson (Quality.preferred e 500)),
    ("syntax",toJson (!(TE.parse .sender i.te).isEmpty)),
    ("send",toJson ((TE.parse .sender i.te).any (TE.producer opts))),
    ("te",toJson (caps.map (·.map showCap))), ("retains",toJson (caps.any TE.retains))]

private def expect (i : Input) : Json :=
  let b := fun n => i.bits[n]!
  let v : Version := if i.version == 0 then ⟨1,0⟩ else if i.version == 1 then ⟨1,1⟩ else ⟨2,0⟩
  let xs := Expect.parse .sender i.expect
  let done := if b 1 then some i.status else none
  let wait : Expect.Wait := if b 2 then .immediately else if b 3 then .upTo 7 else .indefinitely
  let test := fun (es : List Expectation) =>
    let h : Expect.Head := ⟨v,b 4,es,b 5,b 6,done⟩
    let follow := if b 7 then some [] else if b 8 then some es else none
    [Expect.asked es,Expect.unknown es,Expect.client (b 5) es wait,Expect.bounded wait,
      Expect.repeats es i.status follow,Expect.effective v es,h.triggered,h.omission,
      h.origin .send100,h.origin (.sendFinal i.status),h.origin .omit100,h.origin .waitForContent,
      h.proxy (b 9) (.sendFinal i.status),h.proxy (b 9) (.forward false),
      h.proxy (b 9) (.forward true),h.proxy (b 9) .waitForContent]
  Json.mkObj [
    ("steps",toJson (xs.map test)),
    ("finish",toJson (Expect.completion (if b 10 then [100,103] else [103]) (b 11) (b 12) done)),
    ("notice",toJson (Expect.earlyAdvice i.status (b 13) (if b 14 then some .close else none)))]

private def product (s : Software) : Json :=
  let showItem : AgentItem → Json := fun
    | .product p => toJson (p.name,p.version)
    | .comment c => .str c.raw
  Json.mkObj [
    ("products",toJson ((.product s.first :: s.rest).map showItem)),
    ("checks",toJson [s.ordered (fun p => if p.name == "a" then 2 else 1),
      s.producer (fun p => p.name != "Ad"),
      s.userAdvice (fun v => v.toList.all Char.isDigit) (fun p => p.name != "x"),
      s.detail (fun p => (p.version.getD "").length ≤ 1) (fun p => p.name != "a") 1])]

private def identifies (i : Input) : Json :=
  let b := fun n => i.bits[n]!
  let field := if b 15 then some i.from else none
  let agent := Software.parse i.agent
  let server := Software.parse i.server
  Json.mkObj [
    ("mail",toJson [Http.From.valid i.from,Http.From.mailbox false i.from,Http.From.userConsent (b 16) field,
      Http.From.contact (b 17) (fun _ => b 18) field,Http.From.serverAdvice (b 19) (b 20)]),
    ("agent",toJson (agent.map product)), ("server",toJson (server.map product)),
    ("send",toJson [Software.includes .userAgent (b 21) agent.head?,
      Software.includes .server false server.head?])]

private def references (i : Input) : Json :=
  let b := fun n => i.bits[n]!
  let base := "https://t/a/b"
  let sent := if b 22 then some i.referer else none
  let c : Referer.Context := ⟨b 23,b 24,b 25,b 26,b 27,b 28⟩
  let a : Origin := ⟨.https,"x",443⟩
  let target : Origin :=
    ⟨if b 29 then .https else .http,if b 30 then "x" else "y",if b 31 then 443 else 8443⟩
  let u := Uri.split "https://x/ab?q"
  let v := {u with
    path := if b 32 then "/a" else "/z"
    query := if b 33 then some "z" else none
    fragment := if b 34 then some "f" else none}
  let fs : Fields := (if b 35 then [⟨"Location",i.location⟩] else []) ++
    if b 36 then [⟨"location","/x"⟩] else []
  let out := Location.resolve base i.original i.status i.location
  let role := match Location.interpret i.status with
    | .created => "created" | .preferredTarget => "redirect" | .other => "other"
  Json.mkObj [
    ("referer",toJson (Referer.valid i.referer)),
    ("uri",toJson ((Referer.resolve base i.referer).map Uri.Components.render)),
    ("checks",toJson [Referer.clean i.referer,c.producer sent,c.advice sent,
      Referer.truncates u v a target,Referer.forwards a target (some i.referer) sent]),
    ("role",toJson role),("location",toJson (Location.valid i.location)),
    ("field",toJson (Location.field fs)),("resolved",toJson (out.map Uri.Components.render)),
    ("specific",toJson (out.map (Location.specific i.status)))]

private def observe (i : Input) : Json :=
  Json.mkObj [("transfer",transfer i),("expect",expect i),("identifies",identifies i),
    ("references",references i)]

def main : IO Unit := Interop.Http.report observe
