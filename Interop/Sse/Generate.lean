import WeblibInterop

/-! Generate bytes and chunk boundaries independently. The shrinker
removes choices. Missing choices default to zero. -/
open Interop Lean

private def octets (s : String) := s.toUTF8.data.toList.map UInt8.toNat

private def split (ns bytes : List Nat) : List (List Nat) :=
  match ns, bytes with
  | [], _ | _, [] => [bytes]
  | n :: rest, _ => bytes.take n :: split rest (bytes.drop n)

private def sample (xs : Array Nat) : Json := Id.run do
  let draw := fun i n => xs.getD i 0 % n
  let pick := fun i (a : Array String) => a[draw i a.size]!
  let endLine := pick 1 #["\n","\r","\r\n"]
  let line := fun s => s ++ endLine
  let block := fun fields => String.join (fields.map line) ++ endLine
  let n := toString (draw 2 65536)
  let tag := String.singleton (Char.ofNat (97 + draw 3 26)) ++ n
  let v := pick 4 #[""," ","\t",":", "💡", "京", "é", "\x00", "\uFEFF", "a:b"] ++ tag
  let bad := #[[128,128], [237,160,128], [255], [226,130], [192,128], [244,144,128,128],
    [224,128,128], [240,159,146], [239,187], [245,161,66]][draw 5 10]!
  let data := "data:" ++ v
  let idLine := "id:" ++ tag
  let header := pick 6 #["","","","\uFEFF","\uFEFF\uFEFF"]
  let body : List Nat := match draw 0 15 with
    | 0 => octets (pick 7 #["", endLine, line data, data, line ("retry:" ++ n), ":", "data"])
    | 1 => octets (block ["event: " ++ tag, data, "data:  " ++ v, "data"])
    | 2 => octets (block [idLine] ++ block [data] ++ block ["data", "id"] ++ block [data])
    | 3 => octets (block [idLine,"id: a\x00b",data] ++ block ["data: " ++ n])
    | 4 => octets (block ["retry: 00" ++ n, "retry:" ++ pick 7 #["+1","1 ","-2","", "１２","0.5","1_000"],data])
    | 5 => octets (block ["event: ghost",": " ++ v] ++ block ["DATA:no","x:" ++ v,"data"])
    | 6 => octets (block ["data:  " ++ v ++ ":tail", "data:\t" ++ tag, "data:"])
    | 7 => octets (block [data,idLine] ++ line "id: pending" ++ line ("retry:" ++ n) ++ line data ++ "data")
    | 8 => octets "data:" ++ bad ++ octets (v ++ endLine ++ endLine)
    | 9 => octets (block [data] ++ "data:") ++ bad
    | 10 => octets ("data:" ++ tag ++ "\r\ndata:尾\r\n\r\n" ++ line "data" ++ "\r\n")
    | 11 => octets (block ["event:test","event",data] ++ block ["data:💡","id: "])
    | 12 => octets (block ["retry:9007199254740993" ++ n, "retry:0", "data:"])
    | 13 => octets (block ["data:" ++ v, "event:" ++ tag, idLine] ++ block [data,"unknown:"])
    | _ =>
      let fields := ["data","data:","data: " ++ v,":",idLine,"event:" ++ tag,"retry:" ++ n,
        "id","event","x:","Data:" ++ v,"id:a\x00b","", ""].toArray
      octets (String.join ((List.range (draw 7 12)).map fun i =>
        fields[draw (8+i) fields.size]! ++ pick (9+i) #["\n","\r","\r\n"]))
  let bs := octets header ++ body
  let chunks := match draw 8 5 with
    | 0 => [bs]
    | 1 => bs.map fun b => [b]
    | 2 => [[],bs.take 1,[],(bs.drop 1).take 1,[],bs.drop 2,[]]
    | _ => split (xs.toList.drop 9 |>.map (· % 9)) bs
  return Json.mkObj [("origin",toJson ("https://" ++ tag ++ ".test")),
    ("mime",toJson (pick 9 #["text/event-stream","tEXt/EvENt-STrEam","text/plain","application/json"])),
    ("closed",toJson (draw 10 3 == 0)), ("chunks",toJson chunks)]

def main : IO Unit :=
  check "SSE (eventsource-parser, TextDecoder, Python abnf)" "Interop/Sse/compare.mjs" 1024
    ((Array.range 21).mapM fun _ => IO.rand 0 65535) sample
