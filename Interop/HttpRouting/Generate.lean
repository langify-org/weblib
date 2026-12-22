import WeblibInterop.Http

/-! Generate field spellings, route choices, forwarding histories and
upgrade offers independently of observed results. -/
open Lean Interop.Http

private def sample (d : Draw) : Json :=
  let ext := "x-" ++ d.letter 0 ++ toString (d.n 1 1000)
  let raw := d.text 2 #["", "close", "Keep-Alive, " ++ ext,"x, y","uPgRaDe","X, Upgrade",
    "TE, Cache-Control, upgrade","TE,Upgrade","X,tE,upgrade","Upgrade,,x","X X","x,","x,X, " ++ ext]
  let port := d.pick 3 #[none,some "",some "00080",some "65536",some (toString (d.n 4 65536))]
  let entry := d.text 5 #["1.1","HTTP/1.0","T/X","HTTP/","/2","2","x"] ++
    d.text 6 #[" ","\t","  "," "] ++ d.text 7 #[ext,"fred","[::1]","x","a.b","x@y"] ++
    (port.map (":" ++ ·)).getD "" ++ d.text 8 #[""," (a(b)c)"," (a,b)"," (x\\)y)","(bad)"," ("]
  let via := d.text 9 #[entry,entry ++ ", 1.0 p",entry,"","1.0 t, " ++ entry, "2 a (x),, 3 b"]
  let upgrade := d.text 10 #[ext,"",ext ++ "/X","HTTP/1.1, " ++ ext,"a,a","b/2,a","x/y/z",
    "X/","HTTP 2","a,,b",","]
  let protocols := #[[],["a"],["A","b"],["a","c"],["a","b"],["c","a"],["b","a"],["b","B"]]
  Json.mkObj [
    ("raw",toJson raw), ("via",toJson via), ("upgrade",toJson upgrade), ("ext",toJson ext),
    ("port",toJson port), ("agent",toJson (d.n 11 3)), ("hops",toJson [d.n 12 9,d.n 13 9,d.n 14 9]),
    ("requested",toJson (d.pick 15 protocols)), ("selected",toJson (d.pick 16 protocols)),
    ("status",toJson (d.pick 17 #[101,101,200,426,400])), ("bits",toJson (d.bits 18 62))]

def main : IO Unit :=
  run "HttpRouting" "HTTP forwarding, Via and protocol switch (abnf, JS)" 1536 80 sample
