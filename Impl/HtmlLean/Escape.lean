import Html.Escape
import HtmlLean.Tokenizer

namespace HtmlLean
open Html Html.Tokenizer

def escape (attr : Bool) (s : String) : String :=
  String.ofList (s.toList.flatMap (escapeChar attr))

private def data (ts : List Token) (pos : Nat) : State := {tokens := ts, pos}

private theorem literal_step {c : Char} (clean : CleanText [c]) (lit : escapeKey false c = none)
    (ts : List Token) (pos : Nat) (rest : List Char) :
    step Reference.read (data ts pos) c rest = one ((data ts pos).put c) := by
  obtain ⟨nul, _, nc, ctl⟩ := clean c (by simp)
  have lt : c ≠ '<' := by intro e; subst c; cases lit
  have amp : c ≠ '&' := by intro e; subst c; cases lit
  have input : inputCheck (data ts pos) c = data ts pos := by
    by_cases h : Control c
    · simp [inputCheck, nc, ctl h]
    · simp [inputCheck, nc, h]
  simp only [step, input]
  simp [data, textStep, baseText, ordinary, lt, amp, nul, State.go]

private theorem amp_step {c : Char} {key : String} (h : escapeKey false c = some key)
    (ts : List Token) (pos : Nat) (rest : List Char) :
    step Reference.read (data ts pos) '&' (key.toList ++ rest) =
      ⟨(data ts pos).put c, key.toList.length⟩ := by
  obtain ⟨mem, term, _⟩ := escapeKey_entry h
  have decoded := Reference.read_correct (Html.Reference.Denotes.named mem term) false rest
  change reference Reference.read (data ts pos) false (key.toList ++ rest) = _
  simp only [List.tail_cons] at decoded
  rw [reference, decoded]
  rfl

private theorem run_escaped {cs} (h : CleanText cs) (ts : List Token) (pos : Nat) :
    run (data ts pos) (cs.flatMap (escapeChar false)) =
      ⟨ts.reverse ++ cs.map Token.char ++ [.eof], []⟩ := by
  induction cs generalizing ts pos with
  | nil => rw [List.flatMap_nil, run, List.map_nil, List.append_nil]; rfl
  | cons c cs ih =>
    have hc : CleanText [c] := by
      intro x hx
      rw [List.mem_singleton.mp hx]
      exact h c (by simp)
    have tail : CleanText cs := fun x hx => h x (List.mem_cons_of_mem _ hx)
    rw [List.flatMap_cons, escapeChar]
    cases he : escapeKey false c with
    | none =>
      simp only [List.cons_append, List.nil_append]
      rw [run, literal_step hc he]
      simpa [data, one, Move.advance, State.put, State.emit] using ih tail (.char c :: ts) (pos + 1)
    | some key =>
      simp only [List.cons_append]
      rw [run, amp_step he]
      simp only [List.drop_left]
      simpa [data, one, Move.advance, State.put, State.emit] using ih tail (.char c :: ts) (pos + 1 + key.toList.length)

/-- Round trip through the actual HTML data state, with no diagnostics
and exactly one EOF, including when the text itself contains markup. -/
theorem tokenize_escape (s : String) (h : CleanText s.toList) :
    tokenize (escape false s) = ⟨s.toList.map Token.char ++ [.eof], []⟩ := by
  simp only [tokenize, escape, String.toList_ofList, preprocess_fixed (escape_no_cr h false)]
  exact run_escaped h [] 0


def quoted (name attr value : String) (pos : Nat) : State :=
  {mode := .tag (.quoted '"'), tag := {name, current := ⟨attr, value⟩}, pos}

private theorem quoted_literal {c : Char} (clean : CleanText [c]) (lit : escapeKey true c = none)
    (tag attr v : String) (pos : Nat) (rest : List Char) :
    step Reference.read (quoted tag attr v pos) c rest =
      one ((quoted tag attr v pos).value (String.singleton c)) := by
  obtain ⟨nul, _, nc, ctl⟩ := clean c (by simp)
  have dq : c ≠ '"' := by intro e; subst c; cases lit
  have amp : c ≠ '&' := by intro e; subst c; cases lit
  have input : inputCheck (quoted tag attr v pos) c = quoted tag attr v pos := by
    by_cases h : Control c
    · simp [inputCheck, nc, ctl h]
    · simp [inputCheck, nc, h]
  simp only [step, input]
  simp [quoted, tagStep, valueStep, dq, amp, nul]

private theorem quoted_amp {c : Char} {key : String} (h : escapeKey true c = some key)
    (tag attr v : String) (pos : Nat) (rest : List Char) :
    step Reference.read (quoted tag attr v pos) '&' (key.toList ++ rest) =
      ⟨(quoted tag attr v pos).value (String.singleton c), key.toList.length⟩ := by
  obtain ⟨mem, term, _⟩ := escapeKey_entry h
  have decoded := Reference.read_correct (Html.Reference.Denotes.named mem term) true rest
  change reference Reference.read (quoted tag attr v pos) true (key.toList ++ rest) = _
  simp only [List.tail_cons] at decoded
  rw [reference, decoded]
  rfl

private theorem run_quoted {cs} (h : CleanText cs) (tag attr v : String) (pos : Nat) :
    run (quoted tag attr v pos) (cs.flatMap (escapeChar true) ++ ['"', '>']) =
      ⟨[.start tag [⟨attr, v ++ String.ofList cs⟩] false, .eof], []⟩ := by
  induction cs generalizing v pos with
  | nil =>
    simp only [List.flatMap_nil, List.nil_append, String.ofList_nil, String.append_empty]
    rw [run]
    change run { (quoted tag attr v pos).finishAttr.go (.tag .afterQuoted) with pos := pos + 1 } ['>'] = _
    rw [run]
    change run _ [] = _
    rw [run]
    rfl
  | cons c cs ih =>
    have hc : CleanText [c] := by
      intro x hx
      rw [List.mem_singleton.mp hx]
      exact h c (by simp)
    have tail : CleanText cs := fun x hx => h x (List.mem_cons_of_mem _ hx)
    rw [List.flatMap_cons, List.append_assoc, escapeChar]
    cases he : escapeKey true c with
    | none =>
      simp only [List.cons_append, List.nil_append]
      rw [run, quoted_literal hc he]
      simpa [quoted, one, Move.advance, State.value, String.ofList_cons, ← String.append_assoc]
        using ih tail (v ++ String.singleton c) (pos + 1)
    | some key =>
      simp only [List.cons_append]
      rw [run, quoted_amp he]
      simp only [List.drop_left]
      simpa [quoted, Move.advance, State.value, String.ofList_cons, ← String.append_assoc]
        using ih tail (v ++ String.singleton c) (pos + 1 + key.toList.length)

/-- Start just inside the opening quote of a tag's only attribute.
The closing quote and angle bracket are consumed by the tokenizer. -/
theorem tokenize_quoted_escape (tag attr s : String) (h : CleanText s.toList) :
    tokenize (escape true s ++ "\">") (quoted tag attr "" 0) =
      ⟨[.start tag [⟨attr, s⟩] false, .eof], []⟩ := by
  have noCR : '\r' ∉ s.toList.flatMap (escapeChar true) ++ ['"', '>'] := by
    simp [escape_no_cr h true]
  simp only [tokenize, escape, String.toList_append, String.toList_ofList]
  rw [show "\">".toList = ['"', '>'] from rfl, preprocess_fixed noCR]
  simpa using run_quoted h tag attr "" 0

/-- End-to-end instance with a literal tag envelope. The tokenizer reads
the tag name, attribute name, both quotes, the value and the closing '>'. -/
theorem tokenize_title_attribute (s : String) (h : CleanText s.toList) :
    tokenize ("<p title=\"" ++ escape true s ++ "\">") =
      ⟨[.start "p" [⟨"title", s⟩] false, .eof], []⟩ := by
  have noCR : '\r' ∉ ("<p title=\"" ++ escape true s ++ "\">").toList := by
    simp [escape, escape_no_cr h true]
  rw [tokenize, preprocess_fixed noCR, String.toList_append, String.toList_append,
      List.append_assoc, escape, String.toList_ofList, run_iff]
  have middle := (run_iff ..).mp (run_quoted h "p" "title" "" 10)
  rw [String.ofList_toList, String.empty_append] at middle
  simp only [String.toList_ofList, List.cons_append, List.nil_append]
  iterate 10 refine .cons rfl ?_
  exact middle

end HtmlLean
