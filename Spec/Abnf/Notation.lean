import Abnf.Source
import Lean.Elab.Term

/-! Transcribe indented excerpts with the same grammar as the strict reader.
The surrounding Lean literal and margin removal are outside the strict syntax. -/
namespace Abnf

deriving instance Lean.ToExpr for Expr

namespace Reader

/-- Discard the left margin common to the whole excerpt, preserving the
extra indentation that marks continuation lines in RFC 5234. -/
def excerpt (source : String) : String :=
  let lines := (source.replace "\r\n" "\n").splitOn "\n"
  let margins := lines.filterMap fun line =>
    let indent := (line.toList.takeWhile fun c => c == ' ' || c == '\t').length
    if line.length == indent then none else some indent
  let width := margins.min?.getD 0
  String.join (lines.map fun line => (line.drop width).toString ++ "\r\n")

/-- Pick a complete reading of the excerpt and resolve local and core
rules. A reference to prose needs a binding and cannot stand alone. -/
def read (source : String) : Except String Grammar :=
  match (Source.read .rfc7405 (excerpt source)).head? with
  | none => .error "invalid rule list"
  | some rules =>
    match Source.assemble [] rules with
    | none => .error "duplicate definition or extension without a previous definition"
    | some g => Source.link (Source.withCore g)

theorem read_sound (h : read source = .ok g) :
    Source.Compiles .rfc7405 (excerpt source) [] g := by
  unfold read at h
  split at h
  · cases h
  · rename_i rules picked
    split at h
    · cases h
    · rename_i defs assembled
      exact ⟨rules, defs, Source.read_iff.mp (List.mem_of_mem_head? picked),
        Source.assemble_iff.mp assembled, Source.link_iff.mp h⟩

end Reader

elab "abnf% " source:str : term => do
  match Reader.read source.getString with
  | .error msg => Lean.throwErrorAt source s!"ABNF: {msg}"
  | .ok g => return Lean.toExpr g

end Abnf
