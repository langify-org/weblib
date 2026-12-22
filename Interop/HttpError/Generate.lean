import WeblibInterop.Http

/-! Vary failure witnesses independently of the request fields used to
check retry and response advice. Each case probes every error cause. -/
open Lean Interop.Http

private def sample (d : Draw) : Json :=
  let method := d.text 0 #["HEAD","GET","PUT","POST","PATCH","unknown"]
  let allowed := d.pick 1 #[[],["GET"],[method],["GET","HEAD"],["POST","GET"]]
  let allow := d.text 2 #[String.intercalate ", " allowed,"GET","POST","GET,,HEAD",""]
  let size := d.n 3 20
  let length := d.text 4 #[toString size,"00" ++ toString size,"","01", "9","1x","90071992547409921"]
  let upgrade := d.text 5 #["HTTP/3.0","","a/","x, y","a,,b","h2c"]
  Json.mkObj [
    ("method",toJson method),("allowed",toJson allowed),("allow",toJson allow),
    ("size",toJson size),("length",toJson length),("limit",toJson (d.n 6 20)),
    ("upgrade",toJson upgrade),("role",toJson (d.n 7 3)),("format",toJson (d.n 8 3)),
    ("major",toJson (d.n 9 4 + 1)), ("fault",toJson (d.bits 10 24)),
    ("retry",toJson (d.bits 34 28))]

def main : IO Unit :=
  run "HttpError" "HTTP failures, diagnostics and retry (abnf, Node, JS)" 1024 62 sample
