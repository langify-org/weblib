import WeblibInterop.Http

/-! Vary syntax and interpretation independently of the facts
supplied by the resolver, transport and credential verifier. -/
open Interop.Http Lean

private def sample (d : Draw) : Json :=
  let n := toString (d.n 0 256)
  let word := d.letter 1 ++ n
  let name := word ++ ".Example"
  let host := d.text 2 #[name,name.toLower,"","192.0.2." ++ n,"[::1]",
    "[2001:db8::" ++ n ++ "]","[::ffff:192.0.2." ++ n ++ "]","[v3.a]","[::::]",
    "192.0.2.0" ++ n,"[1:2:3:4:5:6:7:8]"]
  let port := d.text 3 #["",":",":00080",":443",":" ++ n,":x",":18446744073709551616" ++ n]
  let scheme := d.text 4 #["http","HTTPS","Http","https","ftp"]
  let auth := (d.text 5 #["","","","@","user:pw@"]) ++ host ++ port
  let path := d.text 6 #["", "/", "/%7e" ++ word, "//" ++ n, "/a/../b", "/%2f", "/%xx", "/ "]
  let raw := scheme ++ "://" ++ auth ++ path ++ d.text 7 #["","?","?a=%41","#f","?b#" ++ n]
  let other := d.text 8 #[raw,raw.toLower,scheme.toLower ++ "://" ++ host.toLower ++ "/",
    scheme ++ "://" ++ host ++ port ++ path,raw.replace "%7e" "~","http://" ++ name]
  let ref := d.text 9 #["",word, "../" ++ word ++ "#id", "//" ++ name ++ "/x", "?", "?x=#f",
    "/x/../" ++ n, "#", "other:" ++ n, "/%zz"]
  let key := d.text 10 #[auth,host ++ port,name ++ ":" ++ n,name,"",word ++ " x"]
  let h := ("hOST",key)
  let x := ("X",word)
  Json.mkObj [
    ("raw",toJson raw), ("other",toJson other), ("host",toJson host),
    ("path",toJson (d.text 11 #[path,word,"//","/" ++ word])), ("ref",toJson ref),
    ("authority",toJson key), ("method",toJson (d.text 12 #["GET","CONNECT","OPTIONS","connect"])),
    ("pseudo",toJson (d.pick 13 #[none,some key,some word])),
    ("headers",toJson (d.pick 14 #[[],[h,x],[x,h],[h,h],[x],[("Host",word)]])),
    ("limit",toJson (7999 + d.n 15 3)), ("major",toJson (d.n 16 3 + 1)),
    ("octet",toJson (d.n 0 256)), ("code",toJson (d.pick 17 #[101,200,500,599,600])),
    ("bits",toJson (d.bits 18 25))]

def main : IO Unit :=
  run "HttpTarget" "HTTP targets and authority (abnf, ipaddress, URL, JS)" 768 43 sample
