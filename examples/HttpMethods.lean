import HttpLean

/-! RFC 9110 §§7.6.2, 9 and 10.2.1. -/
open Http

example : Method.Stable (Method.effect .replace 5 (fun n _ => some n)) :=
  Method.stable (.inr (.inl rfl))

#guard Method.standard "GET" == some .retrieve && Method.standard "get" == none
#guard Method.safe .options && Method.idempotent .remove && !Method.safe .remove
#guard !(Method.Retry.mk true false false true false).permitted
#guard (Method.Retry.mk false false false true false).automatic true false
#guard !(Method.Retry.mk false true false false true).automatic true false
#guard (Method.Cache.mk true true true true {} (some {})).reuse .process "GET" {}
#guard !(Method.Cache.mk true true true true {} (some {})).reuse .process "POST" {}
#guard Put.completed false 201 && !Put.completed true 201 && Put.completed true 204
#guard !Put.validators [0] ⟨[],[0]⟩ true (fun _ _ => true) [⟨"ETag","\"t\""⟩]
#guard !Tunnel.handles Tunnel.tcpPort "host:" true true false .direct
#guard !Tunnel.handles Tunnel.tcpPort "host:65536" true true false .nextProxy
#guard Tunnel.shutdown .server [1,2,3] [4] 2 ==
  some [.attempt .client [1,2,3],.closeBoth,.discard [3] [4]]
#guard Allow.response [] 405 [⟨"Allow",""⟩] && !Allow.response [] 405 []
#guard MaxForwards.advance "TRACE" 500 (some 0) == .respond
#guard MaxForwards.advance "OPTIONS" 10 (some 300) == .pass (some 10)
#guard MaxForwards.advance "OPTIONS" 10 none == .pass none
#guard !requestContent "TRACE" (some []) none {} []
#guard requestContent "OPTIONS" (some []) (some ⟨"a","b",[]⟩) {} [⟨"Content-Type","A/B"⟩]
