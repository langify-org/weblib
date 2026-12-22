import WeblibInterop.Http

/-! Exercise date syntax independently of calendar validity. Vary both
sides of an exchange and all trailer policies for each generated message. -/
open Lean Interop.Http

private def sample (d : Draw) : Json :=
  let n := d.n 0 66
  let two := fun x => (if x < 10 then "0" else "") ++ toString (x : Nat)
  let sec := two n
  let minute := two (d.n 1 62)
  let clock := "08:" ++ minute ++ ":" ++ sec
  let weekday := d.text 2 #["Sun","Sun","Mon","sun"]
  let date := d.text 3 #["Sun, 06 Nov 1994 " ++ clock ++ " GMT",
    weekday ++ ", 06 Nov 1994 " ++ clock ++ " GMT",
    "Sunday, 06-Nov-94 " ++ clock ++ " GMT",
    "Saturday, 06-Nov-94 08:49:37 GMT","Sunday, 06-Nov-94 08:49:38 GMT",
    "Sun Nov  " ++ (toString (d.n 4 9 + 1)) ++ " " ++ clock ++ " 1994",
    "Sun Nov 06 " ++ clock ++ " 1994", "Fri, 29 Feb 1900 " ++ clock ++ " GMT",
    "Tue, 29 Feb 2000 " ++ clock ++ " GMT","Sat, 31 Dec 2016 23:59:60 GMT",
    "Sun, 06 Nov 1994  " ++ clock ++ " GMT","Sun, 06 Nov 1994 " ++ clock ++ " gmt",
    "Sun, 06 Nov 1994 " ++ clock ++ " +0000","Mon, 01 Jan 0001 " ++ clock ++ " GMT"]
  let retry := d.text 5 #[date,date,"0" ++ toString n,"18446744073709551616" ++ sec,"-" ++ sec,""]
  let method := d.text 6 #["GET","GET","HEAD","CONNECT","POST","OPTIONS"]
  let status := d.pick 7 #[100,101,103,200,200,201,203,204,205,206,300,304,307,401,499,500,503]
  let v := d.n 8 4 + 1
  let m := d.n 9 4
  let t := d.letter 10 ++ toString n
  let pair := ("X-Sum",t)
  let next := ("x-sum",sec)
  let key := d.text 11 #["X-Sum","X-Other","X-Single","Content-Length","X-Missing",":meta"]
  let fs := d.pick 12 #[[],[pair],[pair,next],[(key,t)],[(key,t),pair,(key,sec)]]
  let raw := d.text 13 #["","X-Sum","x-sum, " ++ key,"X-Sum,,X-Other","a b",key]
  let modes := d.pick 14 #[[],["X-Sum"],[key,"X-Sum"],[key]]
  let cs := d.pick 15 #[none,some [],some [[]],some [[n],[m,0,v]],some [[v],[],[n]]]
  let versions := d.pick 16 #[[(1,0),(1,1),(2,0),(3,0)],[(1,1)],[(2,0),(1,0)],[],
    [(3,0),(1,1),(1,0),(1,1)],[(v,m),(1,0),(v,0)]]
  Json.mkObj [
    ("date",toJson date), ("retry",toJson retry), ("year",toJson (d.pick 17 #[1994,2026,2044,2044,2097])),
    ("n",toJson n), ("method",toJson method), ("status",toJson status),
    ("major",toJson v), ("minor",toJson m), ("versions",toJson versions),
    ("wire",toJson (d.text 18 #[toString v ++ "." ++ toString m,"1.01","1","x.0","0.0"])),
    ("lim",toJson (d.pick 19 #[none,some 1,some 2,some 3])),
    ("location",toJson (d.n 20 3)), ("stream",toJson (d.n 21 3)),
    ("chunks",toJson cs), ("trailers",toJson fs), ("raw",toJson raw), ("plan",toJson modes),
    ("bits",toJson (d.bits 22 40))]

def main : IO Unit :=
  run "HttpMessage" "HTTP dates, message roles, versions and trailers (abnf, UTC, JS)" 1024 62 sample
