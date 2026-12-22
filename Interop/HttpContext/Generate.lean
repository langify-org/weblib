import WeblibInterop.Http

/-! Request heads and response metadata. Vary source and target
separately, and mix weights into transfer coding parameter lists. -/
open Lean Interop.Http

private def sample (d : Draw) : Json :=
  let name := d.letter 0 ++ toString (d.n 1 10)
  let fraction := toString (d.n 2 1000)
  let q := d.text 3 #["0","1","0.","1.","0.001","1.000","0.000","1.1","00.3",".5","0.1234",
    "1.0000","0." ++ fraction,"0." ++ fraction,name,"0." ++ toString (d.n 4 100)]
  let w := d.text 5 #[";Q="," ; q=","\t; Q=",";q =",";q=",";q="] ++ q
  let te := d.text 6 #["","TRAILERS","trailers, gzip","gzip" ++ w,"deflate" ++ w,
    "gzip;foo = \"a,b\"","gzip; X=Y" ++ w,"x;" ,"gzip;Q=2","trailers;X=2","bad token",
    name ++ ";a=\"x\\\"y\"","trailers, " ++ name ++ w]
  let expect := d.text 7 #["100-continue","100-Continue","100-CONTINUE",name,"100-continue, " ++ name,
    "100-continue=1","x=\"r\";a=b","x;","100-continue,,x","","bad token","x=1,100-continue"]
  let address := d.text 8 #[name ++ "@example.org","a..b@c","a.@b","a.b@c.d","\"x y\"@b","a (x)@b",
    "Bot <a@b>","(a) <a@b>","a@[::1]","a . b@c","<@r:a@b>","A. B <a@b>","a@c, b@c","a@",
    "a (x(y))@b","a@b (ok)","a@[a\\]b]","a@b","a@b..c"]
  let choices := #["a","a/1","a/1 b","b/2 a/33","x (a(b)) " ++ name,"x (x\\)y)","x/","(a) b",
    "x/k\tb/2","a\t(a) (b) b/2","Ad/promo","","a//1","x (","a/1 a/2 b/3"]
  let referer := d.text 11 #["about:blank","a/b","?x","../d","//e/c","https://x/u",
    "https://u@x/","//@x","#a","//e#","",name,"/x y","https://x:42/r"]
  let location := d.text 12 #["a,b","/x","../x#","/x#p","https://e/z","https://e/z#","?q","#","","#x",
    "a b","//e/c","%","../" ++ name,"/d/%2C"]
  Json.mkObj [
    ("q",toJson q), ("weight",toJson w), ("te",toJson te), ("expect",toJson expect),
    ("from",toJson address), ("agent",toJson (d.text 9 choices)), ("server",toJson (d.text 10 choices)),
    ("referer",toJson referer), ("location",toJson location),
    ("status",toJson (d.pick 13 #[100,199,200,201,201,301,302,303,304,307,417,417,600])),
    ("original",toJson (d.pick 14 #[none,some "",some name,some "f"])),
    ("version",toJson (d.n 15 3)), ("bits",toJson (d.bits 16 37))]

def main : IO Unit :=
  run "HttpContext" "HTTP context, expectations and quality values (abnf, URL, JS)" 1536 53 sample
