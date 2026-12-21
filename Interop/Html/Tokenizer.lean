import HtmlLean.Tokenizer
import Lean.Data.Json

/-! html5lib tokenizer adapter. The only token transformations here are
coalescing character runs, omitting EOF and converting to the test format. -/
open Html Html.Tokenizer Lean

private def stringify (ts : List Token) : Json := Id.run do
  let mut out := #[]
  let mut chars := ""
  for t in ts do
    if let .char c := t then
      chars := chars.push c
      continue
    if !chars.isEmpty then
      out := out.push (Json.arr #[toJson "Character", toJson chars])
      chars := ""
    match t with
    | .char _ | .eof => pure ()
    | .start name attrs slash =>
      let obj := Json.mkObj (attrs.map fun a => (a.name, toJson a.value))
      let fields := #[toJson "StartTag", toJson name, obj]
      out := out.push (.arr (if slash then fields.push (toJson true) else fields))
    | .stop name => out := out.push (toJson ["EndTag", name])
    | .comment s => out := out.push (toJson ["Comment", s])
    | .instruction target data => out := out.push (toJson ["ProcessingInstruction", target, data])
    | .doctype d => out := out.push (.arr #[toJson "DOCTYPE", toJson d.name,
        toJson d.publicId, toJson d.systemId, toJson (!d.quirks)])
  return .arr out

private def initialMode : String → Except String Mode
  | "Data state" => .ok (.text .data)
  | "RCDATA state" => .ok (.text .rcdata)
  | "RAWTEXT state" => .ok (.text .rawtext)
  | "PLAINTEXT state" => .ok (.text .plaintext)
  | "Script data state" => .ok (.text .script)
  | "CDATA section state" => .ok .cdata
  | other => .error s!"unsupported state {other}"

def main : IO Unit := do
  let input ← (← IO.getStdin).readToEnd
  let cases ← IO.ofExcept (Json.parse input >>= fromJson? (α := Array (String × String × Option String)))
  for (s, initial, lastStart) in cases do
    let mode ← IO.ofExcept (initialMode initial)
    let result := HtmlLean.tokenize s {mode, lastStart}
    let errors := result.errors.map fun e => (e.offset, e.code)
    IO.println (Json.mkObj [("output", stringify result.tokens), ("errors", toJson errors)]).compress
