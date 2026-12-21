import Html.Tree
import HtmlLean.Tokenizer

namespace HtmlLean
open Html Html.Tokenizer Html.Tree

def enter (cfg : Settings) (s : Leading) : List Token → Prefix
  | [] => ⟨s, []⟩
  | t :: ts =>
    match initialStep cfg s t with
    | .consume next => enter cfg next ts
    | .reprocess next => ⟨next, t :: ts⟩

theorem enter_correct (cfg : Settings) (s : Leading) (ts : List Token) :
    Enters cfg s ts (enter cfg s ts) := by
  induction ts generalizing s with
  | nil => exact .nil
  | cons t ts ih =>
    rw [enter]
    split
    · exact .consume (by assumption) (ih _)
    · exact .stop (by assumption)

theorem enter_iff (cfg : Settings) (s : Leading) (ts : List Token) (p : Prefix) :
    enter cfg s ts = p ↔ Enters cfg s ts p :=
  ⟨fun eq => eq ▸ enter_correct cfg s ts, (enter_correct cfg s ts).unique⟩

private theorem pending_head {cfg s t next} (h : initialStep cfg s t = .reprocess next) :
    next.stage = .inHead := by
  unfold initialStep at h
  split at h
  · cases h; simpa using (by assumption : s.stage == .inHead)
  · cases t <;> simp only at h
    all_goals repeat' split at h
    all_goals cases h <;> rfl

theorem enter_eof (cfg : Settings) (s : Leading) (ts : List Token) :
    (enter cfg s (ts ++ [.eof])).leading.stage = .inHead := by
  induction ts generalizing s with
  | nil =>
    simp only [List.nil_append, enter]
    by_cases h : s.stage = .inHead <;> simp [initialStep, h, Leading.head]
  | cons t ts ih =>
    rw [List.cons_append, enter]
    split
    · exact ih _
    · exact pending_head (by assumption)

/-- Only the data state is needed before entering "in head". The
remaining tokens are a lookahead in data mode. Future parsing must
coordinate tokenizer mode changes before interpreting the remaining input. -/
def leading (input : String) (cfg : Settings := {}) : Leading :=
  (enter cfg {mode := cfg.initialMode} (tokenize input).tokens).leading

theorem leading_inHead (input : String) (cfg : Settings) :
    (leading input cfg).stage = .inHead := by
  obtain ⟨ts, h⟩ := (run_correct {} (preprocess input.toList)).eof
  unfold leading tokenize
  rw [h]
  exact enter_eof ..

def implied (rule : Implied) (stack : List OpenElement) :=
  stack.dropWhile rule.pops

theorem implied_iff (rule : Implied) (stack rest : List OpenElement) :
    implied rule stack = rest ↔ Generated rule stack rest := by
  constructor
  · rintro rfl
    refine ⟨stack.takeWhile rule.pops, (List.takeWhile_append_dropWhile ..).symm, ?_, ?_⟩
    · exact List.all_eq_true.mp List.all_takeWhile
    · intro e he
      have h := List.head?_dropWhile_not rule.pops stack
      unfold implied at he
      rw [he] at h
      exact h
  · rintro ⟨removed, rfl, all, stop⟩
    unfold implied
    rw [List.dropWhile_append_of_pos all]
    cases rest with
    | nil => rfl
    | cons e es => simp [stop e rfl]

theorem implied_fixed (rule : Implied) (stack : List OpenElement) :
    implied rule (implied rule stack) = implied rule stack := by
  obtain ⟨_, _, _, stop⟩ := (implied_iff rule stack _).mp rfl
  exact (implied_iff ..).mpr ⟨[], by simp, by simp, stop⟩

end HtmlLean
