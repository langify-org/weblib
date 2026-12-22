import WeblibInterop.Http

/-! Mix large and zero-padded lengths, repeated field lines, tag
grammars, coding order, alternative representations and resolved keys. -/
open Lean Interop.Http

private def sample (d : Draw) : Json :=
  let size := d.n 0 256
  let n := toString size
  let y := toString (size+1)
  let huge := "18446744073709551616" ++ n ++ String.ofList (List.replicate (d.n 1 90) '9')
  let len := d.text 2 #[n,"0" ++ n,"0",huge,"-" ++ n,"",n ++ ".0"," " ++ n,n ++ "\t"]
  let lengths := d.pick 3 #[[],[len],[n],["00" ++ n],[huge],[n,n],[n,"0" ++ n],
    [n,y],[n ++ ", " ++ y],["0" ++ n ++ ",\t" ++ n],[n ++ ",," ++ n],[len ++ ","],[","],
    [n,huge],["0", ""],["+" ++ n],["0" ++ huge,huge]]
  let declared := d.pick 4 #[none,some n,some ("0" ++ n),some len,some y,some huge]
  let a := d.text 5 #["gzip","COMPRESS","Deflate","x-GZIP","X-compress","identity","x-" ++ n]
  let k := d.text 6 #["compress","gzip","deflate","br"]
  let applied := d.pick 7 #[[],[a],[a,k],[k,a],[a,a,k]]
  let fs := d.pick 8 #[[],[", " ++ a],[""],[a ++ " " ++ k],[a ++ ", " ++ k],
    applied,applied.reverse,[String.intercalate ", " (applied.map String.toLower)]]
  let tag := d.text 9 #["en","eN-us","mi","es-419","zH-cmn-Hans-CN","en-a-a1-x-test","I-Klingon",
    "x-" ++ n,"en-1901","en-" ++ d.letter 10 ++ "s", "fr-abcde","sgn-BE-FR",
    "", "a", "en-GB-", "en-x", "en US", "en-123456789", "en-a-1","es-*", "x"]
  let raw := d.text 11 #[tag,"en, " ++ tag,tag ++ ",mi",",en,,mi,", "mi, en",""]
  let location := d.text 12 #["/v/" ++ n,"../a","?q=" ++ n,"","#id","/a#",
    "https://other.example/" ++ n,"http://x/a/b", "a b","//x/b","/%GG", "b"]
  Json.mkObj [
    ("size",toJson size), ("len",toJson len), ("lengths",toJson lengths),
    ("declared",toJson declared), ("code",toJson a), ("applied",toJson applied),
    ("fs",toJson fs), ("coding",toJson (String.intercalate ", " fs)),
    ("tag",toJson tag), ("raw",toJson raw), ("location",toJson location),
    ("method",toJson (d.text 13 #["GET","HEAD","PUT","POST","CONNECT"])),
    ("status",toJson (d.pick 14 #[103,200,201,201,202,204,304,400])),
    ("priority",toJson (d.pick 15 #[[0,0,0],[1,0,2],[1,1,0],[3,3,3],[2,1,0],[1,3,3]])),
    ("budget",toJson (d.n 16 5)), ("bits",toJson (d.bits 17 20))]

def main : IO Unit :=
  run "HttpRepresentation" "HTTP representation metadata (abnf, BigInt, URL, zlib, JS)" 1024 37 sample
