import Html.Tokenizer.Text
import Html.Tokenizer.Doctype

/-!
HTML §§13.2.3 and 13.2.5. Finite runs on a decoded scalar stream without
tree-builder feedback, script insertion, or abort. Modes supplied by a
tree builder can be chosen explicitly at entry. EOF is emitted once.
-/
namespace Html.Tokenizer

def preprocess : List Char → List Char
  | [] => []
  | '\r' :: '\n' :: cs => '\n' :: preprocess cs
  | '\r' :: cs => '\n' :: preprocess cs
  | c :: cs => c :: preprocess cs

theorem preprocess_no_cr (cs : List Char) : '\r' ∉ preprocess cs := by
  fun_induction preprocess cs <;> simp_all [ne_comm]

theorem preprocess_fixed {cs : List Char} (h : '\r' ∉ cs) : preprocess cs = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.mem_cons, not_or] at h
    rw [preprocess]
    rw [ih h.2]
    all_goals simp [Ne.symm h.1]

theorem preprocess_idempotent (cs : List Char) :
    preprocess (preprocess cs) = preprocess cs := preprocess_fixed (preprocess_no_cr cs)

instance (c : Char) : Decidable (Noncharacter c) := by unfold Noncharacter; infer_instance
instance (c : Char) : Decidable (Control c) := by unfold Control; infer_instance

/-- Input-stream diagnostics apply once, even if a state reconsumes c.
Lookahead only consumes ASCII punctuation, letters and digits. -/
def inputCheck (s : State) (c : Char) : State :=
  if decide (Noncharacter c) then s.err "noncharacter-in-input-stream"
  else if decide (Control c) && c != '\x00' && !space c then s.err "control-character-in-input-stream"
  else s

def step (read : Reader) (s : State) (c : Char) (cs : List Char) : Move :=
  let s := inputCheck s c
  match s.mode with
  | .text m => textStep read s m c cs
  | .less m => lessStep read s m c cs
  | .endOpen m => endOpen read s m c cs
  | .endName m => endName read s m c cs
  | .tag m => tagStep read s m c cs
  | .markup => markup s c cs
  | .comment m => one (commentStep s m c)
  | .doc m => docStep s m c cs
  | .cdata => one (cdata s c)
  | .bracket => one (if c = ']' then s.go .cdataEnd else cdata (s.put ']') c)
  | .cdataEnd =>
    if c = ']' then one (s.put ']')
    else if c = '>' then one (s.go (.text .data))
    else one (cdata (s.write [']', ']']) c)
  | .piOpen =>
    if c.isAlpha || c == '_' then one (instructionTarget s c)
    else one (invalidTarget s "invalid-first-character-of-processing-instruction-target" c)
  | .piTarget => one (instructionTarget s c)
  | .piAfter => one (instructionAfter s c)
  | .piData => one (instructionData s c)
  | .piQuestion => one (instructionData (if c = '>' then s else s.push '?') c)

private def textEOF (s : State) : TextMode → State
  | .data | .rcdata | .rawtext | .plaintext | .script | .escapeStart | .escapeStartDash => s
  | _ => s.err "eof-in-script-html-comment-like-text"

def atEOF (s : State) : State :=
  match s.mode with
  | .text m => textEOF s m
  | .less .data => (s.err "eof-before-tag-name").put '<'
  | .less m => textEOF (s.put '<') m
  | .endOpen .data => (s.err "eof-before-tag-name").write ['<', '/']
  | .endOpen m | .endName m => textEOF (s.write (['<', '/'] ++ s.buf.toList)) m
  | .tag .attrName => s.finishName.err "eof-in-tag"
  | .tag _ => s.err "eof-in-tag"
  | .markup => ((s.err "incorrectly-opened-comment").setBuf "").sendComment
  | .comment .bogus => s.sendComment
  | .comment _ => (s.err "eof-in-comment").sendComment
  | .doc .bogus => s.sendDoc
  | .doc _ => (s.quirk "eof-in-doctype").sendDoc
  | .cdata => s.err "eof-in-cdata"
  | .bracket => (s.put ']').err "eof-in-cdata"
  | .cdataEnd => (s.write [']', ']']).err "eof-in-cdata"
  | .piOpen | .piTarget | .piAfter | .piData | .piQuestion => s.err "eof-in-processing-instruction"

structure Output where
  tokens : List Token
  errors : List Diagnostic
  deriving Repr, DecidableEq

def finish (s : State) : Output :=
  let t := atEOF s
  ⟨t.tokens.reverse ++ [.eof], t.errors.reverse⟩

def Move.advance (m : Move) (pos : Nat) : State := { m.state with pos := pos + 1 + m.extra }

inductive Runs (read : Reader) : State → List Char → Output → Prop where
  | nil : Runs read s [] (finish s)
  | cons : step read s c cs = m →
      Runs read (m.advance s.pos) (cs.drop m.extra) out → Runs read s (c :: cs) out

theorem Runs.eof {read s cs out} (h : Runs read s cs out) :
    ∃ ts, out.tokens = ts ++ [.eof] := by
  induction h with
  | nil => exact ⟨_, rfl⟩
  | cons _ _ ih => exact ih

theorem Runs.unique {read s cs out other} (h : Runs read s cs out)
    (g : Runs read s cs other) : out = other := by
  induction h generalizing other with
  | nil => cases g; rfl
  | cons eq _ ih =>
    cases g with
    | cons eq' rest => rw [eq] at eq'; cases eq'; exact ih rest

end Html.Tokenizer
