import WeblibInterop

/-! RFC 9110 §§5, 8.3. Generate octets as same-numbered characters.
Independent choices for syntax, message context, limits and policy.
Deletion shrinks the choice stream, with zero for missing choices. -/
open Interop Lean

private def sample (xs : Array Nat) : Json := Id.run do
  let draw := fun i n => xs.getD i 0 % n
  let flag := fun i => draw i 2 == 1
  let pick := fun i (a : Array String) => a[draw i a.size]!
  let n := toString (draw 0 1000)
  let t := String.singleton (Char.ofNat (65 + draw 1 26)) ++ n
  let b := String.singleton (Char.ofNat (draw 2 256))
  let name := pick 3 #[t, t ++ b, "", "X-" ++ t, "!*$'", "x:" ++ t, b]
  let raw := pick 4 #[b, t, "", t ++ b, b ++ t, " " ++ t ++ "\t", t ++ "\t" ++ b ++ t,
    "\x00" ++ t ++ "\r\n", "\x1f" ++ t, t ++ "\x80", "\t", "a,b"]
  let ws := pick 5 #["", " ", "  ", "\t ", " \t", b, "\r", "x"]
  let esc := pick 6 #["\\\"", "\\\\", "\\a", "\\(", "\\)", "\\,", "\\" ++ b, b]
  let wrap := fun s => "\"" ++ s ++ "\""
  let quoted := pick 7 #[wrap (t ++ esc), wrap (esc ++ ",x"), wrap "", wrap (t ++ "\\"),
    t, "\"" ++ b, wrap b, wrap (t ++ "\r")]
  let inner := pick 8 #[t, t ++ esc, b, "a\\)b", "\n", "(" ++ b ++ ")"]
  let depth := draw 9 4 + 1
  let comment := String.ofList (List.replicate depth '(') ++ inner ++
    String.ofList (List.replicate (if draw 10 5 == 0 then depth-1 else depth) ')')
  let csv := pick 11 #["", t, t ++ ",x", t ++ ",,,", ",\t" ++ t ++ ",", ",,",
    t ++ " , , B,c", wrap (t ++ ", a") ++ ",B", quoted ++ ",x", t ++ ws ++ ",y",
    t ++ ", \"x\\\",z\", a", t ++ ",\"\"", "x;y"]
  let essence := pick 12 #["text/html", "Text/PLAIN", "multipart/Mixed", "X/" ++ t,
    "text", "a /b", "text/event-stream", "Multipart/Form-data", "application/json"]
  let charset := pick 13 #["UTF-8","utf-8","US-ASCII",t,"{}"]
  let boundary := pick 14 #[t,"az","Az",t ++ ", b",""]
  let suffix := pick 15 #["", ";charset=" ++ charset, ";CHARSET=" ++ wrap charset,
    "; Boundary=" ++ wrap boundary, "; boundary=" ++ t, "; k=" ++ quoted, ";;a=b",
    "; x=" ++ t ++ ";X=z", "; k =x", ";k= x", ";k", " ;\t", ";a=" ++ t ++ ";b=B",
    ";k=" ++ t, ";k=" ++ wrap t, ";x=" ++ wrap (t ++ ";,a"), ";x=" ++ b]
  let media := essence ++ suffix
  let other := pick 16 #[media, essence.toLower ++ suffix, media.toLower, essence,
    essence ++ ";k=" ++ t, essence ++ ";b=B;a=" ++ wrap t, "text/html;charset=utf-8",
    essence ++ ";k=" ++ wrap t, essence ++ ";x=z;x=" ++ t, essence ++ ";a=b"]
  let key := pick 17 #["X-" ++ t, "Set-Cookie", "Content-Type", "Accept", "Host", "X-List"]
  let v := if key == "Content-Type" then media
    else if key == "Accept" && flag 51 then "a/b, c/" ++ t else t
  let a := (key, v)
  let z := (key.toLower, if key == "Content-Type" then other else n)
  let mid := ("Date", "D" ++ n)
  let hd := #[[], [a], [a,mid,z], [mid,a,z], [mid], [a,mid], [a,z,a], [a,(name,raw)]]
  let fs := hd[draw 18 hd.size]!
  let ts := #[[],[z],[("Content-Type",media)], [("X-" ++ t,b)]][draw 19 4]!
  let out := #[fs,fs.reverse,fs.drop 1,fs.filter (·.1 != "Date"),[mid,a,z],
    fs ++ [("extra","x")],fs.map (fun p => (p.1.toLower,p.2))][draw 20 7]!
  let lim := draw 21 14
  let bits := (List.range 21).map fun i => flag (22+i)
  return Json.mkObj [
    ("name",toJson name), ("raw",toJson raw), ("key",toJson key), ("ws",toJson ws),
    ("quoted",toJson quoted), ("comment",toJson comment), ("csv",toJson csv),
    ("low",toJson (draw 43 3)), ("high",toJson (draw 44 5)), ("budget",toJson (draw 45 5)),
    ("suffix",toJson suffix), ("media",toJson media), ("other",toJson other),
    ("charset",toJson charset), ("boundary",toJson boundary),
    ("breaks",toJson (#[[], ["\r\n"], ["\r\n","\n"], [b]][draw 46 4]!)),
    ("headers",toJson fs), ("trailers",toJson ts), ("output",toJson out),
    ("limit",toJson lim), ("total",toJson (draw 47 56)), ("take",toJson (draw 48 12)),
    ("action",toJson (draw 49 3)), ("status",toJson (#[none, some 399, some 400, some 431,
      some 499, some 500][draw 50 6]!)), ("bits",toJson bits)]

def main : IO Unit :=
  check "HTTP fields (abnf, Node HTTP, Headers and MIMEType)" "Interop/Http/compare.mjs" 1024
    ((Array.range 52).mapM fun _ => IO.rand 0 65535) sample
