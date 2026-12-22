import HttpLean
import WeblibInterop.Http

/-! Observe complete URI results, the byte identity and both direct
and delegated authority under independent verifier inputs. -/
open Lean Http

private structure Input where
  raw : String
  other : String
  host : String
  path : String
  ref : String
  authority : String
  method : String
  pseudo : Option String
  headers : List (String × String)
  limit : Nat
  major : Nat
  octet : Nat
  code : Nat
  bits : Array Bool
  deriving FromJson

private def service (i : Input) : Json :=
  let b := fun n => i.bits[n]!
  let ident := Http.identity i.host
  let bytes := match ident with
    | some (.ip bs) => bs
    | _ => [192,0,2,i.octet.toUInt8]
  let address := if b 0 then bytes else [127,0,0,1]
  let cert : Certificate := ⟨["a"],fun n => b 1 && n == i.host.toLower,[address]⟩
  let mode : ClientMode := if b 2 then .interactive (b 3) else .automated (b 4) (b 5)
  let action : VerificationAction := if b 6 then .proceed else .badCertificate
  let ok := verified (.normal [if b 7 then "a" else "b"]) cert i.host
  let o : Origin := ⟨if b 8 then .http else .https,i.host.toLower,443⟩
  let other := {o with port := 8443}
  let channel : Channel := ⟨b 9,fun _ => b 10,b 11,b 12⟩
  let peer : Peer := ⟨channel,i.major,if b 13 then o else other,b 14,address,
    if b 15 then 443 else 80,fun _ => [bytes],fun _ => b 16,if b 17 then [o] else []⟩
  let uri : Uri.Components := {scheme := some o.scheme.name, authority := some o.host}
  let target := if b 18 then uri else {uri with path := "/else"}
  Json.mkObj [
    ("id",match ident with
      | some (.ip bs) => toJson (bs.map UInt8.toNat)
      | some (.dns n) => toJson n
      | _ => Json.null),
    ("verify",toJson [ok,verified (.alternative fun _ => b 19) cert i.host,
      verificationPolicy mode ok (b 20) action,terminationAdvice mode ok action]),
    ("origin",toJson [channel.secured o,channel.admissible o,
      protectedShare (b 21) (b 22) channel o,peer.addressed i.host,peer.direct o,peer.authority o,
      peer.answer o (b 23) target uri i.code,
      responsible (if b 0 then [o] else [other]) (if b 1 then [o] else []) [o],
      appropriate channel o (b 24) (b 22)])]

private def observe (i : Input) : Json :=
  let fs := i.headers.map fun (n,v) => Field.mk n v
  let addr := parseAddress i.raw
  let pairs := addr.bind fun a => (parseAddress i.other).map fun c => (a,c)
  let target := targetUri "http://base.example/a/b?z" i.ref
  let checks := addr.map fun a => [a.valid, a.send, a.prefer false, a.prefer true]
  let host := parseHost i.authority
  Json.mkObj [
    ("syntax",toJson [absolutePath i.path,(partialUri i.ref).isSome,
      (httpUri i.raw).any (·.scheme == .http),(httpUri i.raw).any (·.scheme == .https),host.isSome]),
    ("capacity",toJson (uriCapacity i.limit (if i.bits[22]! then 8001 else 7999))),
    ("checks",toJson checks), ("target",toJson (target.map Uri.Components.render)),
    ("origin",toJson ((addr.bind Http.origin).map fun o => [o.scheme.name,o.host,toString o.port])),
    ("normal",toJson ((Http.normalize i.method i.raw).map Uri.Components.render)),
    ("same",toJson (pairs.map fun (a,c) => [Comparison.exact,.syntax,.scheme].map
      fun how => compareAddresses how i.method a c)),
    ("distinct",toJson (pairs.map fun (a,c) => consistentNames a c i.method i.bits[18]!)),
    ("host",toJson (host.map fun a => (a.host,a.port))),
    ("tunnel",toJson ((tunnelDestination i.authority).map fun (_,p) => toString p)),
    ("usage",toJson [hostSource i.authority i.pseudo fs,hostFirst fs,
      RequestTarget.allowed i.method .server,RequestTarget.allowed i.method (.tunnel i.authority),
      target.any fun u => RequestTarget.allowed i.method (.ordinary u)]),
    ("service",service i)]

def main : IO Unit := Interop.Http.report observe
