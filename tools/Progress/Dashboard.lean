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
  [("spec", s.spec), ("interop", s.interop)]

def status (results : Results) (key : String) : String :=
  ((results.lookup key).map (·.score.status)).getD "Not Started"

structure ChartRow where
  key : String
  title : String
  score : Score
  deriving Inhabited

def featured (titles : Rows String) (results : Results) : List ChartRow := Id.run do
  let mut rows : List ChartRow := []
  for (key, title) in titles do
    let res := (results.lookup key).getD default
    if res.score.pending > 0 && !res.scopes.isEmpty then
      for (scopeName, view) in res.scopes do
        rows := ⟨s!"{key}:{scopeName}", s!"{title} · {scopeName}", view⟩ :: rows
    else
      rows := ⟨key, title, res.score⟩ :: rows
  let sorted := rows.reverse.mergeSort fun a b =>
    let sa := a.score
    let sb := b.score
    let okA := sa.pending == 0 && sa.spec.2 > 0
    let okB := sb.pending == 0 && sb.spec.2 > 0
    if okA != okB then okA
    else if !okA then a.title < b.title || (a.title == b.title && a.key ≤ b.key)
    else
      let lhs := sa.spec.1 * sb.spec.2
      let rhs := sb.spec.1 * sa.spec.2
      if lhs != rhs then lhs > rhs
      else if sa.spec.1 != sb.spec.1 then sa.spec.1 > sb.spec.1
      else
        let il := sa.interop.1 * max 1 sb.interop.2
        let ir := sb.interop.1 * max 1 sa.interop.2
        if il != ir then il > ir
        else a.title < b.title || (a.title == b.title && a.key ≤ b.key)
  return sorted.take limit

private def style := r#"
text { font: 14px -apple-system,BlinkMacSystemFont,"Segoe UI",sans-serif; fill:#1f2937 }
.heading { font-weight:600 }
.number { font-variant-numeric:tabular-nums }
.muted { fill:#536170 }
.panel { fill:#fff; stroke:#d1d9e0 }
.band { fill:#f6f8fa }
.track { fill:#e8edf2 }
.spec { fill:#0969da }
.interop { fill:#09816b }
@media (prefers-color-scheme:dark) {
 text { fill:#e6edf3 }
 .muted { fill:#a0aec0 }
 .panel { fill:#0d1117; stroke:#30363d }
 .band { fill:#161b22 }
 .track { fill:#293340 }
 .spec { fill:#58a6ff }
 .interop { fill:#3dc9a3 }
}
"#

private def shortNames : Rows String := [
  ("ABNF string literals", "ABNF literals"),
  ("JSON Schema Core", "Schema Core"),
  ("JSON Schema Validation", "Schema Validation"),
  ("Relative JSON Pointer", "Relative Pointer"),
  ("Timestamps · FullDate", "FullDate"),
  ("HTTP Semantics · Fields · §5", "HTTP · Fields §5"),
  ("HTTP Semantics · Content-Type · §8.3", "HTTP · Content-Type"),
  ("HTML · SSE · HTML §§9.2.5–9.2.6", "HTML · SSE §9.2")]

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

private def peerBadge (s : Score) (ja compact : Bool) : String × Bool :=
  if s.peers > 0 then
    if compact then
      let diffs := if s.bugs + s.contracts == 0 then "0"
        else s!"{s.bugs}B/{s.contracts}C"
      (s!"{s.peers}p · {diffs}", true)
    else if ja then
      let diffs :=
        if s.bugs == 0 && s.contracts == 0 then "相違0"
        else if s.contracts == 0 then s!"バグ{s.bugs}"
        else if s.bugs == 0 then s!"契約{s.contracts}"
        else s!"バグ{s.bugs}/契約{s.contracts}"
      (s!"{s.peers}実装 · {diffs}", true)
    else
      let pLabel := if s.peers == 1 then "1 peer" else s!"{s.peers} peers"
      let diffs :=
        if s.bugs == 0 && s.contracts == 0 then "0 diffs"
        else if s.contracts == 0 then (if s.bugs == 1 then "1 bug" else s!"{s.bugs} bugs")
        else if s.bugs == 0 then s!"{s.contracts}C"
        else s!"{s.bugs}B / {s.contracts}C"
      (s!"{pLabel} · {diffs}", true)
  else if s.byPeer.model > 0 then
    (if compact then "model" else if ja then "独立モデル" else "model only", false)
  else ("—", false)

def chart (titles : Rows String) (_groups : Groups) (results : Results) (ja compact : Bool) : String := Id.run do
  let rows := featured titles results
  let (width, margin, top, step) := if compact then (400, 14, 142, 43) else (800, 22, 116, 34)
  let height := top + step * rows.length + 10
  let title := if ja then "特定済み要件のカバレッジと外部実装照合" else "Formalized and peer-tested coverage by standard"
  let mut out := #[
    s!"<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"{width}\" height=\"{height}\" viewBox=\"0 0 {width} {height}\" role=\"img\">",
    s!"<title>{title}</title>", s!"<style>{style}</style>",
    s!"<rect class=\"panel\" x=\".5\" y=\".5\" width=\"{width-1}\" height=\"{height-1}\" rx=\"12\"/>"]
  let specTotal : Fraction := ((results.map (·.2.score.spec.1)).sum, (results.map (·.2.score.spec.2)).sum)
  let interopTotal : Fraction := ((results.map (·.2.score.interop.1)).sum, (results.map (·.2.score.interop.2)).sum)
  let topBars := [
    ("spec", if ja then "特定済み要件の形式化 (Spec)" else "Identified requirements (Spec)", specTotal),
    ("interop", if ja then "観測可能要件の外部照合 (Interop)" else "Observable requirements (Interop)", interopTotal)]
  for (kind, heading, frac) in topBars, i in [:2] do
    let x := if compact then margin else margin + i * width / 2
    let y := if compact then 25 + i * 44 else 33
    let len := (if compact then width else width / 2) - 2 * margin
    let summary := if frac.2 == 0 then "0 / 0" else s!"{frac.1} / {frac.2} ({percent frac})"
    out := out.push (text x y heading)
    out := out.push (text (x + len) y summary "number muted" "end")
    out := out ++ bar x (y + 10) len 6 kind frac
  let column := if compact then 72 else 156
  let left := fun (j : Nat) => width - margin - (3 - j) * column
  let band := fun (y h : Nat) => s!"<rect class=\"band\" x=\"1\" y=\"{y}\" width=\"{width-2}\" height=\"{h}\"/>"
  out := out.push (band (top - 36) 36)
  out := out.push (text margin (top - 13) (if ja then "規格 / スコープ" else "Standard / scope"))
  let peerHeader := if compact then (if ja then "照合" else "Peers") else (if ja then "外部照合・相違" else "Peers · diffs")
  for kind in ["Spec", "Interop", peerHeader], j in [:3] do
    out := out.push (text (left j + column / 2) (top - 13) kind "heading" "middle")
  for item in rows, i in [:rows.length] do
    let s := item.score
    let y := top + i * step
    if i % 2 == 1 then out := out.push (band y step)
    let name := if compact then (shortNames.lookup item.title).getD item.title else item.title
    let maxLen := if compact then 19 else 35
    let labelText := if name.length ≤ maxLen then name else (name.take (maxLen - 1)).copy ++ "…"
    out := out.push (text margin (y + if compact then 25 else 22) labelText "")
    for (kind, p) in s.columns, j in [:2] do
      let x := left j
      if s.pending == 0 && p.2 > 0 then
        out := out ++ bar (x + 8) (y + if compact then 29 else 14)
          (if compact then 54 else 84) (if compact then 4 else 7) kind p
      let value := if s.pending > 0 then "?" else if p.2 == 0 then "—" else if p.1 == 0 then "0%" else percent p
      out := out.push (text (x + if compact then 35 else 148) (y + 22) value
        (if p.1 > 0 && s.pending == 0 then "number" else "number muted") (if compact then "middle" else "end"))
    let (badge, active) := peerBadge s ja compact
    let px := left 2 + (if compact then 36 else 148)
    out := out.push (text px (y + 22) badge (if active then "number" else "number muted") (if compact then "middle" else "end"))
  return "\n".intercalate (out.toList ++ ["</svg>", ""])

end Progress
