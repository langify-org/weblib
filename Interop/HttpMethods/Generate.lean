import WeblibInterop.Http

/-! Vary method spellings separately from support, permissions, effect
inputs, intervening cache decisions and the outcome of an action. -/
open Lean Interop.Http

private def sample (d : Draw) : Json :=
  let n := d.n 0 260
  let extension := "X-" ++ d.letter 1 ++ toString n
  let method := d.text 2 #["GET","HEAD","POST","PUT","DELETE","CONNECT","OPTIONS","TRACE",
    "get","Get","Put","",extension,"G ET"]
  let current := d.pick 3 #[[],["GET"],["GET","HEAD"],[method],["POST","DELETE"],["GET",extension]]
  let allow := d.text 4 #[String.intercalate ", " current, String.intercalate "," current.reverse,
    "","GET, HEAD",method,"GET, ,POST",extension ++ ",GET"]
  let max := d.text 5 #["0","0001","000","",toString n,"-", "18446744073709551616" ++ toString n]
  let target := d.text 6 #["h","h:","h:x","h:0","h:25","h:443","[::1]:80","h:65536",":443",
    "x@h:443","h:" ++ toString n]
  let media := d.text 7 #["text/plain","TEXT/Plain","a/b","text/plain;v=1","text/",""]
  let response := d.pick 8 #[200,201,201,202,204,206,304,307,400,405,409,415,416,500,501]
  let names := d.pick 9 #[[],["Via"],["Cookie","Via","X"],["Authorization","X"],["X","Via","X"]]
  Json.mkObj [
    ("method",toJson method), ("current",toJson current), ("allow",toJson allow),
    ("depth",toJson max), ("target",toJson target), ("media",toJson media),
    ("status",toJson response), ("names",toJson names), ("n",toJson n),
    ("cap",toJson (d.n 10 200)), ("sent",toJson (d.n 11 5)),
    ("bits",toJson (d.bits 12 64))]

def main : IO Unit :=
  run "HttpMethods" "HTTP methods, intended effects and retry policy (abnf, Node HTTP, JS)" 1152 76 sample
