import Progress.Evidence

/-! Deterministic SVG for the wide and compact README images. -/
namespace Progress

def limit := 12

/-- Fixed-point output with ties rounded to even. -/
def decimal (n total digits : Nat) : String :=
  let scale := 10 ^ digits
  let q := n * scale / total
  let r := n * scale % total
  let rounded := if 2*r > total || (2*r == total && q % 2 == 1) then q+1 else q
  toString (rounded / scale) ++ "." ++ String.ofList ((Nat.toDigits 10 (rounded % scale)).leftpad digits '0')

def percent (p : Fraction) := decimal (100 * p.1) p.2 1 ++ "%"

def Score.columns (s : Score) : Rows Fraction :=
  [("spec", s.spec), ("impl", s.impl), ("interop", s.interop)]

def status (results : Results) (key : String) : String :=
  ((results.lookup key).map (·.score.status)).getD "Not Started"

def featured (titles : Rows String) (results : Results) : Rows String :=
  let weight := fun key =>
    let s := ((results.lookup key).getD default).score
    if s.pending > 0 || s.spec.2 == 0 then ((-1 : Int), (1 : Int))
    else (Int.ofNat s.spec.1, Int.ofNat s.spec.2)
  let sorted := titles.mergeSort fun (a, x) (b, y) =>
    let (p, q) := weight a
    let (r, t) := weight b
    if p*t == r*q then x < y || (x == y && a ≤ b) else p*t > r*q
  sorted.take limit

private def style := r#"
text { font: 14px -apple-system,BlinkMacSystemFont,"Segoe UI",sans-serif; fill:#1f2937 }
.heading { font-weight:600 }
.number { font-variant-numeric:tabular-nums }
.muted { fill:#536170 }
.panel { fill:#fff; stroke:#d1d9e0 }
.band { fill:#f6f8fa }
.track { fill:#e8edf2 }
.started { fill:#d78619 }
.spec { fill:#0969da }
.impl { fill:#8250df }
.interop { fill:#09816b }
@media (prefers-color-scheme:dark) {
 text { fill:#e6edf3 }
 .muted { fill:#a0aec0 }
 .panel { fill:#0d1117; stroke:#30363d }
 .band { fill:#161b22 }
 .track { fill:#293340 }
 .started { fill:#f1b654 }
 .spec { fill:#58a6ff }
 .impl { fill:#bc8cff }
 .interop { fill:#3dc9a3 }
}
"#

private def shortNames : Rows String := [
  ("ABNF string literals", "ABNF literals"), ("JSON Schema Core", "Schema Core"),
  ("JSON Schema Validation", "Schema Validation"), ("Relative JSON Pointer", "Relative Pointer"),
  ("Timestamps · FullDate", "FullDate")]

private def escape (s : String) : String :=
  ((s.replace "&" "&amp;").replace "<" "&lt;").replace ">" "&gt;"

private def text (x y : Nat) (value : String) (css := "heading") (align := "start") :=
  s!"<text x=\"{x}\" y=\"{y}\" class=\"{css}\" text-anchor=\"{align}\">{escape value}</text>"

private def bar (x y len height : Nat) (kind : String) (p : Fraction) : Array String := Id.run do
  let (n, total) := p
  if total == 0 then return #[]
  let radius := toString (height / 2) ++ (if height % 2 == 1 then ".5" else "")
  let mut out := #[]
  for (css, size) in [("track", len * total), (kind, len * n)] do
    if size > 0 then
      out := out.push s!"<rect class=\"{css}\" x=\"{x}\" y=\"{y}\" width=\"{decimal size total 4}\" height=\"{height}\" rx=\"{radius}\"/>"
  return out

def chart (titles : Rows String) (groups : Groups) (results : Results) (ja compact : Bool) : String := Id.run do
  let keys := featured titles results
  let (width, margin, top, step) := if compact then (400, 14, 142, 43) else (800, 22, 116, 34)
  let height := top + step * keys.length + 10
  let title := if ja then "規格群の着手状況と文書別カバレッジ" else "Milestones and coverage by document"
  let mut out := #[
    s!"<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"{width}\" height=\"{height}\" viewBox=\"0 0 {width} {height}\" role=\"img\">",
    s!"<title>{title}</title>", s!"<style>{style}</style>",
    s!"<rect class=\"panel\" x=\".5\" y=\".5\" width=\"{width-1}\" height=\"{height-1}\" rx=\"12\"/>"]
  for (group, name) in [("std", "Internet Standards"), ("whatwg", "WHATWG")], i in [:2] do
    let members := (groups.lookup group).getD []
    let started := members.countP (fun key => status results key != "Not Started")
    let x := if compact then margin else margin + i*width/2
    let y := if compact then 25+i*44 else 33
    let len := (if compact then width else width/2) - 2*margin
    let caption := if ja then "着手済み" else "started"
    out := out.push (text x y name)
    out := out.push (text (x+len) y s!"{started} / {members.length} {caption}" "number muted" "end")
    out := out ++ bar x (y+10) len 6 "started" (started, members.length)
  let column := if compact then 72 else 176
  let left := fun (j : Nat) => width-margin-(3-j)*column
  let band := fun (y h : Nat) => s!"<rect class=\"band\" x=\"1\" y=\"{y}\" width=\"{width-2}\" height=\"{h}\"/>"
  out := out.push (band (top-36) 36)
  out := out.push (text margin (top-13) (if ja then "文書" else "Document"))
  for kind in ["Spec", "Impl", "Interop"], j in [:3] do
    out := out.push (text (left j + column/2) (top-13) kind "heading" "middle")
  for (key, title) in keys, i in [:keys.length] do
    let s := ((results.lookup key).getD default).score
    let y := top + i*step
    if i % 2 == 1 then out := out.push (band y step)
    let name := if compact then (shortNames.lookup title).getD title else title
    let maxLen := if compact then 18 else 27
    let label := if name.length ≤ maxLen then name else (name.take (maxLen-1)).copy ++ "…"
    out := out.push (text margin (y + if compact then 25 else 22) label "")
    for (kind, p) in s.columns, j in [:3] do
      let x := left j
      if s.pending == 0 && p.2 > 0 then
        out := out ++ bar (x+9) (y + if compact then 29 else 14)
          (if compact then 54 else 96) (if compact then 4 else 7) kind p
      let value := if s.pending > 0 then "?" else if p.2 == 0 then "—" else if p.1 == 0 then "0%" else percent p
      out := out.push (text (x + if compact then 36 else 164) (y+22) value
        (if p.1 > 0 && s.pending == 0 then "number" else "number muted") (if compact then "middle" else "end"))
  return "\n".intercalate (out.toList ++ ["</svg>", ""])

end Progress
