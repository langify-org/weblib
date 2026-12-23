import WeblibInterop

/-! No Http or HttpDecide imports. Construct inputs, including malformed
spellings, before starting any peer or the system under test. -/

open Lean Interop

private structure Row where
  kind : String
  raw : String := ""
  other : String := ""
  fields : List (String × String) := []
  keys : List String := []
  body : String := ""
  parts : List String := []
  deriving ToJson

private def send (kind raw : String) : IO Unit :=
  IO.println (toJson ({kind, raw} : Row)).compress

private def draw (n : Nat) (gen : IO String) : IO String := do
  return String.join (← (List.range n).mapM fun _ => gen)

private def ws := pick #["", " ", "\t", "\t ", "  ", " \t"]
private def alpha := pick #["a", "B", "h", "Z", "k", "n", "Q"]
private def symbol := pick #["a", "4", "C", "!", "'", "~", "_", "#", "-", "^", "%", "|", "+"]
private def token : IO String := do draw (← IO.rand 1 5) symbol
private def qtext := pick #["a", "B", " ", "\t", ";", "=", ",", "\\\"", "\\\\", "Ä", "ÿ"]
private def quoted : IO String := do
  return "\"" ++ (← draw (← IO.rand 0 5) qtext) ++ "\""

private def atoms : IO Unit := do
  let random := do return String.singleton (Char.ofNat (← IO.rand 0 255))
  for _ in [:84] do
    send "lex" (← ws)
    send "lex" (← draw (← IO.rand 1 6) random)
    send "lex" ((← alpha) ++ (← random) ++ (← alpha))
    send "lex" (← token)
    let q ← quoted
    send "quoted" q
    send "quote" (← pick #[q.dropEnd 1 |>.toString, q ++ "x", "\"\\" ++ (← random) ++ "\""])
    let c := "(" ++ (← token) ++ ")"
    let nested := "(" ++ (← pick #["", "\\)", "\t", "é", "\\(", "\\\\"]) ++ c ++ c ++ ")"
    send "comment" (← pick #[nested, "(" ++ nested ++ ")", nested ++ ")", "(" ++ c, c])
    let xs ← (List.range (← IO.rand 1 5)).mapM fun _ => do
      let v ← token
      pick #["", v, v, v]
    let some hd := xs.head? | throw (IO.userError "empty generator")
    let rest ← xs.tail.mapM fun v => do return (← ws) ++ "," ++ (← ws) ++ v
    let s := hd ++ String.join rest
    send "list" s
    send "list" (← pick #[s ++ (← ws) ++ ",", s ++ "()", s ++ " " ++ (← token)])

private def headerSample : IO Unit := do
  let key := "x-" ++ (← token)
  let keys := [key, "x-beta", "x-empty", "x-missing", "set-cookie", "content-type", "connection"]
  let names := #[key, "X-Beta", key.toUpper, "X-Empty", "Set-Cookie", "SET-cookie",
    "Content-Type", "Connection", "cONNECTION"]
  let mut fields := []
  for _ in [:(← IO.rand 1 12)] do
    let name ← pick names
    let val ← match name.toLower with
      | "connection" =>
        let opts ← (List.range (← IO.rand 1 4)).mapM fun _ =>
          pick #["", key, key.toUpper, "X-Beta", "x-empty", "x-other"]
        pure (String.intercalate ((← ws) ++ "," ++ (← ws)) opts)
      | "x-empty" => pure ""
      | "set-cookie" => pure ((← alpha) ++ "=" ++ (← token) ++ (← pick #["", "; Path=/, b="]))
      | "content-type" => pick #["text/plain", "A/B", "application/json", ""]
      | _ => pick #["", "a, b", (← quoted), (← token), "a\t ÿ", "é"]
    fields := (name, (← ws) ++ val ++ (← ws)) :: fields
  IO.println (toJson ({kind := "fields", fields, keys} : Row)).compress

private def media : IO Unit := do
  let essence := (← token) ++ "/" ++ (← token)
  let t ← token
  let q ← quoted
  let a := "P" ++ t ++ "=" ++ q
  let b := "Z" ++ (← token) ++ "=" ++ (← token)
  let charset := (← pick #["Charset", "cHArSet", "charset"]) ++ "=" ++
    (← pick #["UTF-8", "\"uTf-8\"", "Us-ASCii", "ISO-8859-1"])
  let seq ← pick #[[a,b,charset], [b,charset,a], [a], [charset], [], [b,a]]
  let sep := (← ws) ++ ";" ++ (← ws)
  let params := String.join (seq.map (sep ++ ·))
  send "media" (essence ++ params)
  send "duplicate" (essence ++ sep ++ "X=" ++ t ++ sep ++ "x=" ++ (← pick #[q,t]))
  send "escaped" (essence ++ sep ++ "p=\"\\" ++ (← alpha) ++ "\"")
  send "slots" (essence ++ sep ++ sep ++ a ++ sep)
  send "extension" (essence ++ sep ++ "p*=utf-8''" ++ t)
  let bad ← pick #["=" ++ q, t ++ " =", a ++ "!", ";", "x =a", "x= a", "x=\"", "x=\\a"]
  send "parameters" (← pick #[params, sep ++ bad, sep ++ sep ++ a, params ++ sep])
  send "mediaSyntax" (← pick #[essence ++ sep ++ bad, essence ++ params ++ ", " ++ essence,
    essence ++ params ++ sep, t, t ++ "//" ++ t, essence ++ params ++ " "])

private def multipart (headers : Bool) : IO Unit := do
  let b := (← alpha) ++ (← pick #["", ":", " ?", ",", "(", "+", "'"]) ++ (← alpha)
  let pad ← ws
  let raw := (← pick #["MULTIPART/mixed", "multipart/form-data"]) ++
    "; BoUNdary=\"" ++ b ++ "\""
  let start ← pick #["", "note\r\n", "x--" ++ b ++ "\r\n"]
  let finish ← pick #["", "\r\n", "\r\nignore\r\n"]
  let parts ← (List.range (← IO.rand 1 5)).mapM fun _ => do
    let payload ← pick #["", (← token), "\x00ÿ", "a\r\nb", "a\r\n", "a\rb", "a\nb", "x--" ++ b]
    let header ← if headers then do
        let x ← token
        let v ← token
        pure ("X-" ++ x ++ ": " ++ v ++ "\r\nContent-Type: application/octet-stream\r\n")
      else pure ""
    return "--" ++ b ++ pad ++ "\r\n" ++ header ++ "\r\n" ++ payload ++ "\r\n"
  let body := start ++ String.join parts ++ "--" ++ b ++ "--" ++ pad ++ finish
  let kind := if pad.isEmpty then "multipart" else "padded"
  IO.println (toJson ({kind, raw, body} : Row)).compress

/-- Generated MIME extension fields are unstructured ASCII with no
whitespace immediately after the colon. Preserve each continuation's
indentation, repeated names, and the distinction between the two
default part types. The enclosing field is always HTTP Content-Type. -/
private def partFields : IO Unit := do
  let boundary := (← alpha) ++ (← alpha)
  let outer ← pick #["mixed", "DIGEST", "related", "digest"]
  let raw := "multipart/" ++ outer ++ ";boundary=" ++ boundary
  let pieces ← (List.range (← IO.rand 1 3)).mapM fun _ => do
    let name := "X-" ++ (← token)
    let fields ← (List.range (← IO.rand 1 4)).mapM fun _ => do
      let k ← pick #[name, name.toLower, "X-" ++ (← token)]
      let lines ← (List.range (← IO.rand 1 3)).mapM fun _ => do
        return (← pick #["  ", "\t", " \t ", " "]) ++ (← token) ++ "\r\n"
      return k ++ ":" ++ (← token) ++ "\r\n" ++ String.join lines
    return "--" ++ boundary ++ "\r\n" ++ String.join fields ++ "\r\n" ++
      "From: example@example.test\r\n\r\n" ++ (← token) ++ "\r\n"
  let body := String.join pieces ++ "--" ++ boundary ++ "--"
  IO.println (toJson ({kind := "partFields", raw, body} : Row)).compress

/-- Test initial, internal and final positions of the full octet alphabet
and the length boundary. For the sender comparison use collision-free binary
payloads. The writer and the Lean composer see only the decoded delimiter and
payloads, with no serialized envelope in the input. -/
private def composition : IO Unit := do
  for i in [:256] do
    let b := String.singleton (Char.ofNat i)
    send "boundary" (b ++ (← alpha))
    send "boundary" ((← alpha) ++ b ++ (← alpha))
    send "boundary" ((← alpha) ++ b)
  for i in [:72] do
    send "boundary" (← draw i alpha)
    let size ← IO.rand 0 69
    let key := (← draw size (pick #[" ", "(", ")", "+", ",", "-", ".", "/", ":", "=", "?", "_",
      "0", "'", "Z", "a"])) ++ (← alpha)
    let parts ← (List.range (← IO.rand 1 5)).mapM fun _ => do
      draw (← IO.rand 0 7) (pick #["\x00", "\r\n", "\r", "\n", "ÿ", " ", "é", "q", "9"])
    -- One extension name with zero or more occurrences. This keeps
    -- the original occurrence order visible even through a MIME map.
    let name := "X-" ++ (← token)
    let fields ← (List.range (← IO.rand 0 3)).mapM fun _ => do
      return (name, ← pick #["", ← token, (← token) ++ " " ++ (← token)])
    IO.println (toJson ({kind := "compose", raw := key, fields, parts} : Row)).compress

/-- Inputs share the value by construction, without using a printer.
Keep charset values lowercase in this comparison. The WHATWG serializer
preserves value case. Also exercise mandatory and discretionary escapes. -/
private def renderings : IO Unit := do
  let t ← token
  let n := "P" ++ (← token)
  let e := (← token) ++ "/" ++ (← token)
  let sep := (← ws) ++ ";" ++ (← ws)
  let raw := e ++ sep ++ n ++ "=" ++ t
  let other := e ++ ";" ++ n.toLower ++ "=\"" ++ t ++ "\""
  IO.println (toJson ({kind := "tokenPair", raw, other} : Row)).compress
  let content := (← draw (← IO.rand 0 4) qtext) ++ (← pick #[",", ";", " ", "\t"]) ++
    "\\" ++ (← alpha) ++ (← pick #["\\\"", "\\\\"]) ++ (← draw (← IO.rand 0 5) qtext)
  send "quoteStyle" (e ++ sep ++ n ++ "=\"" ++ content ++ "\"")
  send "preferred" ((← pick #["text/HTML", "TEXT/html", "Text/Html", "text/html"]) ++ sep ++
    (← pick #["Charset", "charset", "CHARSET"]) ++ "=" ++ (← pick #["utf-8", "\"utf-8\""]))

/-- Both arguments are raw ASCII spellings. Change presentation alone,
then change an attribute, its count, or the essence. No expected verdicts
are supplied to the peers. The count cases concern syntax and comparison,
not the validity of generating a duplicate parameter. -/
private def typePairs : IO Unit := do
  let pair (kind raw other : String) :=
    IO.println (toJson ({kind, raw, other} : Row)).compress
  let essence := "X" ++ (← token) ++ "/Y" ++ (← token)
  let sep := (← ws) ++ ";" ++ (← ws)
  let name := "P" ++ (← token)
  let v := "A" ++ (← token)
  let cs ← pick #["Utf-8", "US-ASCII", "Iso-8859-1"]
  let special ← draw (← IO.rand 0 6) (pick #["\t", " ", "=", ",", ";", "\\\"", "\\\\", "q"])
  let x := name ++ "=" ++ v
  let y := name.toLower ++ "=\"\\" ++ v ++ "\""
  let z := "Z=\"" ++ special ++ "\""
  let raw := String.intercalate sep [essence, x, z, "CHARSET=\"" ++ cs ++ "\""]
  let other := String.intercalate ";" [essence.toLower, "charset=" ++ cs.toLower, z, y]
  pair "typePair" raw other
  pair "typePair" raw (← pick #[other.replace "charset=" "charset=z",
    "b" ++ other, other.replace "/" "/x", other.replace y (name ++ "=" ++ v.toLower),
    other.replace (";" ++ z) "", other.replace y ("Q=" ++ v)])
  let twice := raw ++ sep ++ x
  pair "countPair" twice (other ++ ";" ++ y)
  pair "countPair" twice other
  let different := name ++ "=b"
  pair "countPair" (raw ++ sep ++ different) (other.replace y (different ++ ";" ++ y))
  pair "countPair" twice (other ++ ";" ++ different)
  let b := "Q" ++ (← draw (← IO.rand 1 8) alpha)
  let multi := "Multipart/Mixed" ++ sep ++ "Boundary=" ++ b
  let start := "multipart/mixed;boundary="
  pair "boundaryPair" multi (start ++ "\"" ++ b ++ "\"")
  pair "boundaryPair" multi (start ++ b.toLower)

private def digits (n : Nat) := (if n < 10 then "0" else "") ++ toString n

/-- Calendar arithmetic is used only to vary the input weekday.
It never supplies an expected result. -/
private def dates : IO Unit := do
  let formats := #["Monday","Tuesday","Wednesday","Thursday","Friday","Saturday","Sunday"]
  let months := #["Jan","Feb","Mar","Apr","May","Jun","Jul","Aug","Sep","Oct","Nov","Dec"]
  let y ← IO.rand 1977 2068
  let month ← IO.rand 0 11
  let d ← IO.rand 1 28
  let prev := y - 1
  let leap := y % 4 == 0 && (y % 100 != 0 || y % 400 == 0)
  let before := #[0,31,59,90,120,151,181,212,243,273,304,334][month]!
  let index := (prev + prev / 4 - prev / 100 + prev / 400 + before +
    (if month ≥ 2 && leap then 1 else 0) + d - 1) % 7
  let long := formats[index]!
  let short := (long.take 3).toString
  let m := months[month]!
  let clock := digits (← IO.rand 0 23) ++ ":" ++ digits (← IO.rand 0 59) ++ ":" ++
    digits (← IO.rand 0 59)
  let imf := s!"{short}, {digits d} {m} {y} {clock} GMT"
  send "date" imf
  send "date" s!"{long}, {digits d}-{m}-{digits (y%100)} {clock} GMT"
  let ad := if d < 10 && (← IO.rand 0 1) == 1 then " " ++ toString d else digits d
  send "date" s!"{short} {m} {ad} {clock} {y}"
  send "timeError" (← pick #[s!"{short}, 30 Feb {y} {clock} GMT", imf.replace clock "24:00:00",
    imf.replace clock "12:60:00", imf.replace clock "12:00:61"])
  send "dateSyntax" (← pick #[imf.toLower, imf.replace " " "  ", imf.replace "GMT" "gmt",
    imf ++ " ", imf.replace clock (clock ++ ".0")])
  let py ← IO.rand 2069 2075
  let pday := formats[(py-1+(py-1)/4-(py-1)/100+(py-1)/400+d-1)%7]!
  send "pivot" s!"{pday}, {digits d}-Jan-{digits (py%100)} {clock} GMT"

def main : IO Unit := do
  let seed := (← IO.getEnv "WEBLIB_SEED").getD "20261221"
  let some n := seed.toNat? | throw (IO.userError "expected a natural number for WEBLIB_SEED")
  IO.setRandSeed n
  atoms
  for _ in [:144] do headerSample
  for _ in [:80] do media
  for _ in [:96] do multipart false
  for _ in [:64] do dates
  for _ in [:96] do
    let items ← (List.range (← IO.rand 1 6)).mapM fun _ => quoted
    send "quotedList" (String.intercalate ((← ws) ++ "," ++ (← ws)) items)
  for _ in [:64] do multipart true
  for _ in [:40] do
    let essence := (← token) ++ "/" ++ (← token)
    let name ← token
    let value ← token
    let param := essence ++ ";" ++ name
    let other := param ++ "=" ++ value
    let invalid (kind raw : String) :=
      IO.println (toJson ({kind, raw, other} : Row)).compress
    invalid "beforeEquals" (param ++ " =" ++ value)
    invalid "afterEquals" (param ++ "= " ++ value)
    let b ← alpha
    let raw := "multipart/mixed;boundary=" ++ b
    let body := "--" ++ b ++ "\n\n" ++ (← token) ++ "\n--" ++ b ++ "--"
    IO.println (toJson ({kind := "lfOnly", raw, body} : Row)).compress

  for _ in [:64] do partFields
  composition
  for _ in [:64] do renderings
  for _ in [:64] do typePairs
