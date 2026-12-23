import UriDecide
import Lean.Data.Json

open Lean Uri
local instance : ToJson UInt8 := ⟨toJson ∘ UInt8.toNat⟩

private def arr (xs : List Json) := Json.arr xs.toArray

private def parts (c : Components) := arr [
  toJson c.scheme,toJson c.authority,toJson c.path,toJson c.query,toJson c.fragment]

private def refs (s base : String) := Json.mkObj [
  ("uri",toJson (isUri s)), ("absolute",toJson (isAbsolute s)),
  ("reference",toJson (isReference s)), ("parts",toJson ((parse s).map parts)),
  ("build",toJson ((parse s).bind build)),
  ("strict",toJson ((resolve base s).map parts)),
  ("compat",toJson ((resolveCompat base s).map parts)),
  ("local",toJson ((retrieval base s).map Option.isNone))]

private def profile : Profiles
  | "x" => some {defaultPort := some 80, defaultHost := some "local"}
  | _ => none

private def bases (mode source relative : String) : Context :=
  {embedded := match mode with
      | "embedded" => some source
      | "relative" => some relative
      | _ => none
   enclosing := if ["enclosing","relative"].contains mode then some source else none
   retrievals := if ["default","none"].contains mode then [] else
      ["https://first.test",if mode == "retrieval" then source else "https://final.test"]
   fallback := if mode == "none" then none else some "https://fallback.test"}

-- An IDNA fixture for the generated non-ASCII label. The peer runs the
-- Python codec independently. No DNS or network activity in either process.
private def idna : Idna
  | "café.example" => some "xn--caf-dma.example"
  | name => some name.toLower

private def destination : Destination → String
  | .v4 s => "4:" ++ s
  | .v6 s => "6:" ++ s
  | .dns s => "dns:" ++ s
  | .unsupported => "unsupported"

private def tcp : TcpPolicy :=
  {defaultPort := fun _ => some 80
   compatible := fun scheme n => scheme == "x" && n == 80
   lookup := fun host =>
      if host == "" then []
      else if host == "[::1]" then [.v6 0 1]
      else if ["127.1","0177.0.0.1","0x7f000001"].contains host then [.v4 0x7f000001]
      else [.v4 0xc0000201]
   allowed := fun ip => ip != .v4 0x7f000001 && ip != .v6 0 1}

private def hosts (raw publicData : String) : Option Json := do
  let a ← parseAuthority raw
  let d ← display raw
  let k ← classify a.host
  return Json.mkObj [
    ("fields",arr [toJson a.user,toJson a.host,toJson a.port]),
    ("kind",toJson (match k with
      | .ipv4 => "ipv4" | .ipv6 => "ipv6" | .future => "future" | .name => "name")),
    ("destination",toJson ((forDns idna a.host).map destination)),
    ("display",toJson [some d.host,d.port]), ("contact",toJson (contact tcp "X" a)),
    ("publish",toJson (permits a (.publish (publicData != "yes")))),
    ("clear",toJson (permits a (.store false))), ("encrypted",toJson (permits a (.store true)))]

private def comparisons (x y mode : String) :=
  let left : RelativeTo := ⟨"x://base/a/p",x⟩
  let right : RelativeTo := ⟨"x://base/b/p",y⟩
  let e : Evidence :=
    {observed := fun a b => (mode == "both" || mode == "access") &&
        a.authority == b.authority && a.query == b.query && a.path == b.path ++ "/"
     licensed := fun a _ => (mode == "both" || mode == "license") && a.scheme == some "x"}
  let cmp := fun p m => toJson (compareRefs p m left right)
  Json.mkObj [("text",toJson (exactText x y)), ("exact",cmp .identifier .exact),
    ("syntax",cmp .identifier .syntaxOnly), ("scheme",cmp .identifier (.scheme profile)),
    ("protocol",cmp .identifier (.protocol profile e)), ("retrieve",cmp .retrieval (.scheme profile))]

private def backend (binary : Bool) : Backend :=
  {delimiter := fun f c => (f == .query && (c == '&' || c == '=')) || (f == .user && c == ':')
   binary := fun _ => binary
   allowed := fun field bs => field != .path ||
     (!bs.contains 47 && bs != [46,46] && !bs.contains 13 && !bs.contains 10)}

private def registry : Registry
  | "x" => some fun c => c.authority.any (!·.isEmpty)
  | _ => none

private def context (raw time frag mode : String) :=
  let guess : Hint := ⟨if time == "base" then some "x://h" else none,
    time == "durable",fun s => some ("x://" ++ s)⟩
  let media : Interpret := fun t f =>
    if mode == "unknown" || (mode == "partial" && t == "b") then none
    else if mode == "conflict" && t == "b" then some ("other-" ++ f) else some f
  toJson [completeSuffix guess raw, meaning media ["a","b"] frag]

private def observe : List String → Json
  | ["ref",s,b] | ["edge",s,b] => refs s b
  | ["norm",s] => toJson ((normalize generic s).map parts)
  | ["profile",s] => toJson ((normalize profile s).map parts)
  | ["base",mode,s,r] => toJson (establish (bases mode s r))
  | ["compare",x,y,mode] => comparisons x y mode
  | ["host",raw,pub] => toJson (hosts raw pub)
  | ["bytes",s,t,f] => Json.mkObj [("data",toJson (Percent.encodeData s)),
      ("latin1",toJson (Percent.encodeWith (fun str => str.toList.map (·.toNat.toUInt8)) (t ++ "é"))),
      ("bytes",toJson (Percent.bytes t.toList)), ("decoded",toJson (Percent.decode t)),
      ("fragment",toJson (Percent.fragment s)), ("isFragment",toJson (isFragment f))]
  | ["data",s,mode] => Json.mkObj [
      ("fields",toJson ((inspectData (backend (mode == "binary")) s).map (List.map Prod.snd))),
      ("checkScheme",toJson ((checkScheme registry s).map parts)),
      ("transport",toJson ((transport s).map parts))]
  | ["context",s,time,f,mode] => context s time f mode
  | _ => panic! "Unknown URI operation"

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let .ok row := Json.parse line >>= fromJson? (α := List String)
      | throw (IO.userError "expected a URI case")
    IO.println (observe row).compress
