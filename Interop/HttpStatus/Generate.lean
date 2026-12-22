import WeblibInterop.Http

/-! Generate a status, response sequence, header policy, redirect and
a selected representation. The status and the redirect are separate
draws so that rare response codes do not mask method changes. -/
open Lean Interop.Http

private def sample (d : Draw) : Json :=
  let n := d.n 0 1000
  let code := d.pick 1 #[0,99,100,101,102,103,199,200,201,202,203,204,205,206,299,300,301,
    302,303,304,305,306,307,308,399,400,402,404,405,410,414,418,421,471,499,500,501,505,599,
    600,999,n,n,n,n,n,n,n,n,n,n]
  let method := d.text 2 #["GET","HEAD","POST","PUT","TRACE","DELETE","OPTIONS","CONNECT"]
  let old := d.text 3 #["GET","HEAD","POST","POST","PUT","PATCH"]
  let next := d.text 4 #[old,"GET","HEAD","POST",old,"GET"]
  let follow := d.pick 5 #[300,301,302,303,304,307,308,309,400]
  let prior := d.pick 6 #[[],[100],[103,100],[101,103,102],[200],[99],[100,201],[n]]
  let seq := d.pick 7 #[prior,prior ++ [code],prior ++ [200],prior ++ [400,500],prior ++ [599]]
  let digits := d.text 8 #[toString code,toString n,"000","001","0","2000","20x"," 10","","099"]
  let fields := #["dAtE","cache-control","ETag","EXPIRES","Content-Location","Vary",
    "Content-Type","Last-Modified","X-Rep","X-Unrelated"]
  let names := fun k => ((fields.zip (d.bits k 10)).filter (·.2)).map (·.1)
  let full := names 9
  let sent := d.pick 29 #[full,names 19,full.reverse,full.take 1,full ++ #["X-Rep"]]
  Json.mkObj [
    ("code",toJson code),("method",toJson method),("follow",toJson (follow,old)),
    ("next",toJson next),("seq",toJson seq),("digits",toJson digits),
    ("full",toJson full),("sent",toJson sent),("bits",toJson (d.bits 30 68))]

def main : IO Unit :=
  run "HttpStatus" "HTTP classes, success and redirect (abnf, HTTPStatus, urllib, Node, JS)" 2048 98 sample
