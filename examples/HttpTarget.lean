import HttpLean

/-! RFC 9110 §§4 and 7. Distinguish the registered name from the IPv4
prefix which Python abnf 2.5.1's Host rule commits to. -/
open Http

#guard parseHost "0.0.0.01" == some ⟨none,"0.0.0.01",none⟩
#guard identity "0.0.0.01" == some (.dns "0.0.0.01")
#guard identity "0.0.0.1" == some (.ip [0,0,0,1])
#guard identity "[::ffff:192.0.2.1]" == some (.ip (List.replicate 10 0 ++ [255,255,192,0,2,1]))
#guard (parseAddress "https://EXAMPLE:00443" >>= origin) == some ⟨.https,"example",443⟩
#guard (parseAddress "http://x:18446744073709551616" >>= origin) ==
  some ⟨.http,"x",18446744073709551616⟩
#guard (normalize "GET" "HTTP://X:").map Uri.Components.render == some "http://x/"
#guard (normalize "OPTIONS" "HTTP://X:").map Uri.Components.render == some "http://x"
#guard (targetUri "http://x/a/b" "../c#id").map Uri.Components.render == some "http://x/c"
#guard !hostSource "x" none [⟨"Host","x"⟩,⟨"HOST","x"⟩]
#guard hostSource "x" (some "x") []
#guard !(RequestTarget.allowed "GET" (.tunnel "x:80"))
#guard RequestTarget.allowed "CONNECT" (.tunnel "x:80")
#guard !(RequestTarget.allowed "CONNECT" (.tunnel "x:"))
