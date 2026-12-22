import HttpLean
import WeblibInterop.Http

/-! A possible cause, a valid field and a permitted retry are independent
observations. No actual requests are sent by the suite. -/
open Http Lean Http.Status.Failure

private structure Input where
  method : String
  allowed : List String
  allow : String
  size : Nat
  length : String
  limit : Nat
  upgrade : String
  role : Nat
  format : Nat
  major : Nat
  fault : Array Bool
  retry : Array Bool
  deriving FromJson

private def formatOf (i : Input) : Status.Failure.Format :=
  match i.format with | 0 => .media | 1 => .coding | _ => .inspected

private def causes (i : Input) (ps : List Protocol) : List Cause :=
  let b := fun n => i.fault[n]!
  let role : Role := match i.role with | 0 => .origin | 1 => .gateway | _ => .proxy
  let name := "/" ++ String.ofList (List.replicate i.size 'a')
  [.badRequest (b 0) (b 1),.unauthorized (b 2) (b 3),.forbidden (b 4) (b 5),
   .missing (b 6) (b 7),.disallowed (b 8) i.method i.allowed,
   .unacceptable [0,if b 9 then 1 else 0] (b 10),.proxyAuth (b 11),
   .timeout (b 12) i.size i.limit,.conflict i.size i.limit (b 13),.gone (b 6) (b 14),
   .lengthRequired (ContentLength.parse i.length) (b 15),.precondition [b 2,b 3],
   .tooLarge i.size i.limit,.tooLong name i.limit,.unsupported (formatOf i) (b 16),
   .unsatisfiable (b 17) (b 18),.expectation [b 19,b 20],
   .misdirected role (b 21) (b 22),.unprocessable (b 16) (b 23) (b 1),
   .upgrade (b 0) ps,.internal (b 4) (b 3),
   .unimplemented [i.method,"GET"] i.allowed,.badGateway role (b 9),
   .unavailable (b 10) (b 11),.upstreamTimeout role (b 12),.version ⟨i.major,i.size⟩ [1,2]]

private def observe (i : Input) : Json :=
  let b := fun n => i.retry[n]!
  let codes := Upgrade.parse .sender i.upgrade
  let offered := codes.head?.getD []
  let fs : Fields := if b 0 then [⟨"Allow",i.allow⟩] else []
  let body : Octets := List.replicate i.size 65
  let previous := if b 1 then some "abc" else none
  let next := if b 2 then "abc" else "different"
  let field := if b 3 then "Authorization" else "Proxy-Authorization"
  let first := if b 4 then [0,1] else [0]
  let second := if b 5 then [0,1] else []
  let both := fun code =>
    [challenge code (· == (1 : Nat)) first second,credentials code field previous next]
  let after := if b 6 then 2 else 1
  let duration := if b 7 then some Duration.temporary else none
  let known := if b 8 then some (b 9) else none
  let media := ["text/plain","image/" ++ i.method.toLower]
  let accepted := if b 10 then media.reverse else []
  let contentRange := if b 11 then some (if b 12 then i.size else i.size+1) else none
  let reported := if b 13 then offered else []
  let alts : List Redirect.Alternative := [⟨Uri.split "http://a/x",[]⟩]
  Json.mkObj [
    ("explain",toJson ((causes i offered).map explain)),
    ("length",toJson ((ContentLength.parse i.length).map toString)),
    ("allow",toJson (Allow.parse .sender i.allow)),
    ("upgrade",toJson (!codes.isEmpty)), ("allow405",toJson (Allow.response i.allowed 405 fs)),
    ("origin",toJson (both 401)),("proxy",toJson (both 407)),
    ("checks",toJson [
      report i.method (b 14) duration,display (b 15) (b 16),
      explainChallenge i.size (b 17) (b 15) (b 16),
      forbiddenRetry (b 18) previous (some next),conceals (i.role == 0) (b 19) 404,
      timeoutRetry (b 20) (b 21) 1 after,resolvable i.method ["revision"] (if b 22 then ["revision"] else []),
      lengthRetry body (if b 23 then some i.length else none),
      mayStop (b 24) .terminateRequest,mayStop (b 24) .closeConnection,
      tooLargeAdvice (b 25) (if b 26 then some (.delay i.limit) else none),
      formatFields (formatOf i) (b 7),formatAdvice (formatOf i) (b 7),
      mayDescribeMedia (formatOf i) media accepted,
      rangeAdvice (if b 27 then "BYTES" else "items") ⟨[],body⟩ contentRange,
      misdirectedRetry 1 after,versionAdvice i.method (b 14) offered reported,
      Redirect.listed i.method alts (if b 10 then some alts else none)]),
    ("absence",toJson (absentAdvice known))]

def main : IO Unit := Interop.Http.report observe
