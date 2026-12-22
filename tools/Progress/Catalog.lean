import Progress.Json
import Std.Time.Format

/-! The indexed and curated sources of milestone targets are disjoint.
Collection membership is allowed to overlap. -/
open Lean
namespace Progress

def indexes : Rows String := [
  ("rfc", "https://www.rfc-editor.org/rfc-index.xml"),
  ("whatwg", "https://spec.whatwg.org/"),
  ("css", "https://www.w3.org/TR/css-2024/"),
  ("unicode", "https://www.unicode.org/versions/Unicode17.0.0/")]

def workingGroups := ["httpbis", "httpapi", "quic", "cbor", "json", "jsonbis", "jsonpath"]

def groupTitles : Rows String := [
  ("std", "Internet Standards (STD)"), ("httpbis", "HTTP · httpbis"),
  ("httpapi", "HTTP APIs · httpapi"), ("quic", "QUIC"), ("cbor", "CBOR"),
  ("json", "JSON · json"), ("jsonbis", "JSON · jsonbis"), ("jsonpath", "JSONPath"),
  ("whatwg", "WHATWG · Living Standards"), ("css", "W3C · CSS Snapshot 2024 §2.1"),
  ("w3c", "W3C · SVG, WebAssembly, WCAG"), ("ecma", "Ecma · ECMA-262 & ECMA-402"),
  ("unicode", "Unicode 17 · Core"), ("uax", "Unicode 17 · Standard Annexes"),
  ("formats", "Dates, UUID, mail, language tags & pointers"), ("schema", "JSON Schema 2020-12"),
  ("rpc", "JSON-RPC 2.0"), ("apis", "OpenAPI & GraphQL"),
  ("identity", "Authentication, authorization & sessions")]

def label (s : String) : Bool := !s.trimAscii.isEmpty && !s.contains '\n' && !s.contains '\r'

def identifier (s : String) : Bool :=
  !s.isEmpty && s.front.isLower && s.all (fun (c : Char) => c.isAlphanum || c == '-')

def names (xs : List String) : Bool := xs.all label && (Std.HashSet.ofList xs).size == xs.length

def https (url : String) : Bool :=
  let host := (url.drop 8).takeWhile (fun (c : Char) => !"/?#".contains c)
  url.startsWith "https://" && !host.isEmpty && !host.startsWith ":" &&
    url.all (fun (c : Char) => !c.isWhitespace && !"#()".contains c)

def hexString (s : String) (n : Nat) : Bool :=
  s.length == n && s.all (fun (c : Char) => c.isDigit || "abcdef".contains c)

structure Pin where
  url : String
  sha256 : String
  deriving FromJson, ToJson, BEq, Inhabited

def Pin.validate (pin : Pin) (key : String) : Check Unit :=
  check (https pin.url && hexString pin.sha256 64) s!"{key}: invalid pin"

structure Target where
  title : String
  url : String
  groups : List String := []
  deriving Inhabited, BEq

def Target.decode (indexed : Bool) (v : Ordered) : Check Target := do
  if !indexed then
    check ((← v.fields).lookup "groups").isNone "put memberships in collections.json"
  return {title := ← v.readAs "title", url := ← v.readAs "url",
          groups := ← if indexed then v.readAs "groups" else pure []}

abbrev Groups := Rows (List String)

structure Catalog where
  retrieved : String
  targets : Rows Target
  groups : Groups

def targetLists (retrieved : String) (indexed selected : Rows Target) (collections : Groups) :
    Check Catalog := do
  let targets := indexed ++ selected
  let ids := targets.map Prod.fst
  check ((Std.HashSet.ofList ids).size == ids.length) "duplicate milestone target"
  let indexGroups := ["std", "whatwg", "css", "uax"] ++ workingGroups
  let mut urls : Std.HashMap String String := ∅
  for (key, t) in targets do
    check (identifier key && label t.title && https t.url) s!"{key}: invalid target"
    if let some original := urls[t.url]? then throw s!"{key}: duplicate target URL, reuse {original}"
    urls := urls.insert t.url key
  for (key, t) in indexed do
    check (!t.groups.isEmpty && names t.groups && t.groups.all indexGroups.contains) s!"{key}: invalid index groups"
  for (group, keys) in collections do
    check ((groupTitles.lookup group).isSome && !indexGroups.contains group) s!"{group}: invalid curated collection"
    check (!keys.isEmpty && names keys) s!"{group}: empty or duplicate members"
    for key in keys do check (ids.contains key) s!"{group}: unknown target {key}"
  for (key, t) in selected do
    check t.groups.isEmpty s!"{key}: put memberships in collections.json"
    check (collections.any (·.2.contains key)) s!"selected target without a collection: {key}"
  let groups := groupTitles.map fun (group, _) =>
    (group, (collections.lookup group).getD (indexed.filterMap fun (k, t) =>
      if t.groups.contains group then some k else none))
  return {retrieved, targets, groups}

def loadCatalog : IO Catalog := do
  let catalog ← Ordered.read "standards/catalog.json"
  let selected ← Ordered.read "standards/selected.json"
  let collections ← Ordered.read "standards/collections.json"
  IO.ofExcept do
    let retrieved ← catalog.readAs "retrieved"
    discard <| Std.Time.PlainDate.fromSQLDateString retrieved
    let pins : Rows Pin ← catalog.table "indexes" Ordered.decode
    check (pins.length == indexes.length) "missing catalog index"
    for (key, pin) in pins do
      pin.validate key
      check (indexes.lookup key == some pin.url) s!"{key}: wrong index"
    let result ← targetLists retrieved (← catalog.table "targets" (Target.decode true))
      (← selected.rows (Target.decode false)) (← collections.rows Ordered.decode)
    for (group, members) in result.groups do check (!members.isEmpty) s!"empty group: {group}"
    return result

end Progress
