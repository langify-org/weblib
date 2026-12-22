import WeblibInterop

/-! The shrinker deletes random choices. Missing choices default to zero.
Keep each sample self-contained, including the reference's own base. -/
open Interop

private def sample (xs : Array Nat) : List String := Id.run do
  let num := fun i n => xs.getD i 0 % n
  let pick := fun i (a : Array String) => a[num i a.size]!
  let letter := String.singleton (Char.ofNat (97 + num 1 26))
  let n := toString (1 + num 2 250)
  let word := letter ++ n
  let ipv4 := "192.0.2." ++ n
  let host := pick 3 #["", "H" ++ n, ipv4, "0" ++ ipv4, "[::" ++ n ++ "]",
    "[v" ++ n ++ ".a:B]", "[::ffff:" ++ ipv4 ++ "]","%41%2f" ++ n, word ++ ".example."]
  let port := pick 4 #["", ":", ":" ++ n, ":80", ":00080", ":65536", ":70000000000"]
  let user := pick 5 #["", "@", word ++ "@", word ++ ":pw@", "a%40" ++ n ++ "@"]
  let auth := user ++ host ++ port
  let path := pick 6 #["", "/", "/a/..", "/../" ++ word, "/%2e/./" ++ word, "/a//b",
    "/a/../" ++ word, "/" ++ word ++ "/.", "/%2f%41%252F", "/.//" ++ n]
  let q := pick 7 #["", "?", "?q=/" ++ word, "?x=../%41&y=%2F"]
  let f := pick 8 #["", "#", "#%2f%41/" ++ word, "#/" ++ word ++ "?"]
  let base := pick 9 #["x://a/b/c?q", "x://b" ++ n, "x://a/b/?", "x:/a/b/"]
  let ref := pick 10 #["", word, "./" ++ word, "../a/" ++ word, "../../..", "/" ++ word,
    "a:b", "x:" ++ word, "//" ++ auth ++ path, "x://" ++ auth ++ path, path, "x:/a/../" ++ word,
    word ++ "/./..", word ++ "//q", "/%2e%2e/" ++ word, word ++ "/a:b"]
  let bad := pick 11 #["%G" ++ n, "a b", "1:" ++ word, "//[:::" ++ n ++ "]", "//a:" ++ letter,
    "#x#" ++ n, "x://u@u@" ++ word, "//[v7.]", "/京" ++ word, "/%", "x://[" ++ ipv4 ++ "]"]
  match num 0 12 with
  | 0 => return ["ref", bad, base]
  | 1 | 2 =>
    if num 11 12 == 11 then return ["ref","/.//" ++ word ++ q ++ f,"x:/a/b/"]
    return ["ref", ref ++ q ++ f, base]
  | 3 => return ["edge", pick 11 #["X:" ++ word, "y:" ++ word ++ "/../g", "x:a/../" ++ n] ++ q ++ f,base]
  | 4 => return ["norm","X://" ++ auth ++ path ++ q ++ f]
  | 5 =>
    let data := pick 10 #["界", "😀", "/?#&=", "\x00", "é", "~%-._", "+", " "]
    let esc := pick 11 #["%ff", "%00", "%2F", "%252F", "%7e", "%", "%0g", "+", "%C3%A9"]
    return ["bytes",word ++ data,letter ++ esc ++ n ++ q, pick 3 #["%2F", "#", "a b", "", word ++ "/?"]]
  | 6 =>
    let h := pick 10 #[host,"127.1","0x7f000001","0177.0.0.1","[::1]","192.0.2." ++ n,
      "caf%c3%a9.example","%ff","a..b","h" ++ n ++ ".example.", "[v" ++ n ++ ".a:1]"]
    return ["host",user ++ h ++ pick 11 #[port,":25",":1023",":1024",":0",":",":80"],
      pick 6 #["yes","no"]]
  | 7 =>
    return ["base",pick 10 #["embedded","enclosing","retrieval","default","none","relative"],
      "https://" ++ word ++ ".test/a/b?c#x",pick 11 #["../" ++ word ++ "#f","d","/b/" ++ n]]
  | 8 =>
    let suffix := pick 10 #["", "/", "?", "#", "?q", "#f", "/#" ++ n, "/%7e" ++ word]
    let root := "x://h/" ++ word
    let (x,y) := match num 11 8 with
      | 0 => (word ++ suffix, word ++ suffix)
      | 1 => ("X://H/" ++ word ++ suffix,root ++ suffix)
      | 2 => ("X://H:080/" ++ word ++ suffix,root ++ suffix)
      | 3 => (root ++ "#f",root)
      | 4 => (root ++ "?",root)
      | 5 => (root ++ suffix,root ++ suffix)
      | _ => (root ++ "/",root)
    return ["compare",x,y,pick 3 #["both","access","license","neither"]]
  | 9 =>
    let h := pick 10 #["LOCAL","H" ++ n,""]
    return ["profile","X://" ++ user ++ h ++ port ++ path ++ q ++ f]
  | 10 =>
    let part := pick 10 #["%252F", "%2F", "%00", "%0D%0A","%2E%2E","ok","%26%3D", "%FF"]
    return ["data",pick 11 #["X://h","y://h","x:","x://","x://u:%40@h:80"] ++ "/" ++ word ++ "/" ++ part ++
      "?q=" ++ part ++ "&k=%26#" ++ word, pick 8 #["binary","text"]]
  | _ =>
    return ["context",pick 11 #[word ++ ".test/p", "/x", "//x", "x:" ++ word, bad],
      pick 5 #["short","durable","base"], word ++ pick 6 #["", "%2f", "#", "/?"],
      pick 8 #["agree","conflict","unknown","partial"]]

def main : IO Unit :=
  check "URI (uriparser, Python abnf, stdlib)" "Interop/Uri/compare.mjs" 1440
    ((Array.range 12).mapM fun _ => IO.rand 0 65535) (Lean.toJson ∘ sample)
