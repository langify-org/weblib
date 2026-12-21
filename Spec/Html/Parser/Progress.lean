import Html.Parser.Dispatch

/-! Well-founded reprocessing of a single token. Temporary text modes
return to a stable mode. EOF can close templates, a nested table can
pop the existing table, and the remaining retries follow a finite
ordering of the insertion modes. No bound on input depth is used. -/
namespace Html.Parser
open Builder
open Tokenizer (Token)

def Mode.temporary : Mode → Nat
  | .text | .tableText => 1
  | _ => 0

def Mode.depth (m : Mode) (n : Nat) : Nat :=
  match m with
  | .inTable | .caption | .colgroup | .tableBody | .row | .cell | .inTemplate => n + 1
  | _ => 0

def Mode.order : Mode → Nat
  | .inBody | .inTable => 0
  | .afterHead | .afterBody | .afterAfterBody | .caption | .colgroup | .tableBody => 1
  | .inHead | .row | .frameset | .afterFrameset | .afterAfterFrameset => 2
  | .headNoscript | .leading | .cell => 3
  | .inTemplate => 4
  | .text | .tableText => 5

def Builder.rank (b : Builder) :=
  (b.mode.temporary, b.templates.length, b.mode.depth b.stack.length, b.mode.order)

def Decreases (s b : Builder) : Prop :=
  s.mode.temporary < b.mode.temporary ∨ (s.mode.temporary = b.mode.temporary ∧
    (s.templates.length < b.templates.length ∨ (s.templates.length = b.templates.length ∧
      (s.mode.depth s.stack.length < b.mode.depth b.stack.length ∨
       (s.mode.depth s.stack.length = b.mode.depth b.stack.length ∧ s.mode.order < b.mode.order)))))

theorem Decreases.lex {s b : Builder} (h : Decreases s b) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))) s.rank b.rank := by
  unfold Builder.rank
  rcases h with h | ⟨e, h | ⟨f, h | ⟨g, h⟩⟩⟩
  · exact .left _ _ h
  · rw [e]; exact .right _ (.left _ _ h)
  · rw [e, f]; exact .right _ (.right _ (.left _ _ h))
  · rw [e, f, g]; exact .right _ (.right _ (.right _ h))

namespace Progress

private def Good (b : Builder) : Action → Prop
  | .done _ => True
  | .retry s => Decreases s b

private theorem done {b s} : Good b (.done s) := trivial

private theorem stable (m : Mode) : m.stable.temporary = 0 := by cases m <;> rfl

private theorem depth_le (m : Mode) (n : Nat) : m.depth n ≤ n + 1 := by
  cases m <;> simp [Mode.depth]

private theorem close_le (b : Builder) (n : String) :
    (b.close n).stack.length ≤ b.stack.length := by
  unfold close through
  simp only [List.length_drop]
  exact Nat.le_trans (Nat.sub_le ..) (List.dropWhile_suffix _).length_le

private theorem implied_le (b : Builder) (rule : Tree.Implied) :
    (b.implied rule).stack.length ≤ b.stack.length :=
  (List.dropWhile_suffix _).length_le

private theorem until_le (b : Builder) (names : List String) :
    (b.untilName names).stack.length ≤ b.stack.length :=
  (List.dropWhile_suffix _).length_le

private theorem body (b : Builder) (t : Token) : Good b (b.bodyStep t) := by
  cases t <;> try exact done
  simp only [bodyStep]
  split
  · exact done
  · unfold templateEOF
    split
    · rename_i h
      have ne := (Bool.and_eq_true_iff.mp h).1
      have len : 0 < b.templates.length := by simpa [List.length_pos_iff] using ne
      simp [Good, Decreases, closeTemplate, reset, go, stable, err]
      omega
    · exact done

private theorem lower {b s : Builder} (h : s.mode.temporary = 0)
    (eq : s.templates.length = b.templates.length)
    (lt : s.mode.depth s.stack.length < b.mode.depth b.stack.length ∨
      (s.mode.depth s.stack.length ≤ b.mode.depth b.stack.length ∧ s.mode.order < b.mode.order)) :
    Good b (.retry s) := by
  unfold Good Decreases
  omega

private theorem head (b : Builder) (t : Token)
    (ok : 0 < b.mode.depth b.stack.length ∨ 1 < b.mode.order) :
    Good b (b.headStep t) := by
  have next : Good b (.retry (b.pop.go .afterHead)) := by
    refine lower rfl rfl ?_
    exact ok.imp_right (fun h => ⟨Nat.zero_le _, h⟩)
  unfold headStep
  dsimp only
  repeat' first | exact done | exact next | split

private theorem keepTemplates (b : Builder) (ns : List Tree.Node) (p : Option Idx) :
    (ns.foldl (fun s n => s.misc n p) b).templates = b.templates := by
  induction ns generalizing b with
  | nil => rfl
  | cons _ _ ih => rw [List.foldl_cons, ih]; rfl

private theorem before (b : Builder) (t : Token) (hm : b.mode = .leading) :
    Good b (b.leadingStep t) := by
  unfold leadingStep
  split
  · split <;> exact done
  · apply lower rfl
    · simp only [beginHead, Builder.insert, push, keepTemplates]
      split <;> simp only [keepTemplates]
    · exact Or.inr ⟨Nat.zero_le _, by rw [hm]; exact Nat.lt_succ_self 2⟩

private theorem noscript (b : Builder) (t : Token) (hm : b.mode = .headNoscript) :
    Good b (b.noscriptStep t) := by
  have h := head b t (Or.inr (by rw [hm]; decide))
  have next : Good b (.retry (b.err.pop.go .inHead)) :=
    lower rfl rfl (Or.inr ⟨Nat.zero_le _, by rw [hm]; exact Nat.lt_succ_self 2⟩)
  unfold noscriptStep
  dsimp only
  repeat' first | exact done | exact h | exact next | split

private theorem afterHead (b : Builder) (t : Token) (hm : b.mode = .afterHead) :
    Good b (b.afterHeadStep t) := by
  have next : Good b (.retry {(b.insert "body") with mode := .inBody, framesetOK := true}) :=
    lower rfl rfl (Or.inr ⟨Nat.zero_le _, by rw [hm]; exact Nat.lt_succ_self 0⟩)
  unfold afterHeadStep
  dsimp only
  repeat' first | exact done | exact next | split

private theorem afterBody (b : Builder) (t : Token) (hm : b.mode.order = 1) :
    Good b (b.afterBodyStep t) := by
  have next : Good b (.retry (b.err.go .inBody)) :=
    lower rfl rfl (Or.inr ⟨Nat.zero_le _, by rw [hm]; exact Nat.lt_succ_self 0⟩)
  unfold afterBodyStep
  dsimp only
  repeat' first | exact done | exact next | exact body b t | split

private theorem frameset (b : Builder) (t : Token) (hm : b.mode.order = 2) :
    Good b (b.framesetStep t) := by
  have h := head b t (Or.inr (by omega))
  unfold framesetStep
  dsimp only
  repeat' first | exact done | exact body b t | exact h | split

private theorem foster (b : Builder) (t : Token) : Good b (b.fosterToken t) := by
  have h := body {b.err "foster parenting" with foster := true} t
  unfold fosterToken
  split
  · exact done
  · rename_i eq
    rw [eq] at h
    exact h

private def Table (b : Builder) := b.mode.depth b.stack.length = b.stack.length + 1

private theorem nested (b : Builder) (tab : Table b) (h : b.inScope "table" .table) :
    Good b (.retry (b.err.close "table").reset) := by
  have pos : 0 < b.stack.length := by
    cases eq : b.stack with
    | nil => simp [inScope, sees, eq, reaches] at h
    | cons => simp
  have lt : (b.err.close "table").stack.length < b.stack.length := by
    unfold close through
    simp only [err, List.length_drop]
    exact Nat.lt_of_le_of_lt (Nat.sub_le_sub_right (List.dropWhile_suffix _).length_le 1)
      (Nat.sub_lt pos (by decide))
  refine lower (stable _) rfl (Or.inl ?_)
  rw [tab]
  exact Nat.lt_of_le_of_lt (depth_le ..) (Nat.succ_lt_succ lt)

private theorem table (b : Builder) (t : Token) (tab : Table b) : Good b (b.tableStep t) := by
  have h := head b t (Or.inl (by rw [tab]; omega))
  unfold tableStep
  split
  · split
    · unfold tableTextStep
      split <;> first | exact done | (exfalso; exact (by assumption : ∀ c, Token.char _ = Token.char c → False) _ rfl)
    · exact foster ..
  · exact done
  · exact done
  · exact done
  · split
    · exact nested b tab (by assumption)
    · exact done
  all_goals repeat' first | exact done | exact foster .. | exact h | exact body .. | split

private theorem tableLower {b s : Builder} (tab : Table b) (h : s.mode.temporary = 0)
    (eq : s.templates.length = b.templates.length) (le : s.stack.length ≤ b.stack.length)
    (lt : s.mode.order < b.mode.order) : Good b (.retry s) :=
  lower h eq (.inr ⟨by rw [tab]; exact Nat.le_trans (depth_le ..) (Nat.succ_le_succ le), lt⟩)

private theorem cell (b : Builder) (t : Token) (hm : b.mode = .cell) :
    Good b (b.cellStep t) := by
  have tab : Table b := by unfold Table; rw [hm]; rfl
  have again : Good b (b.finishCell none) := by
    unfold finishCell
    simp only [Option.elim_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    split
    · exact done
    · by_cases h : b.implied.current.among ["td", "th"] <;> simp only [h, ↓reduceIte] <;>
        refine tableLower tab rfl rfl ?_ (by rw [hm]; exact Nat.lt_succ_self 2)
      all_goals
        simp only [go, clear, pop, List.length_drop]
        exact Nat.le_trans (Nat.sub_le ..) (Nat.le_trans (until_le ..) (implied_le b _))
  have finish (n : String) : Good b (b.finishCell (some n)) := by
    unfold finishCell
    simp only [Option.elim_some, Option.isSome_some, ↓reduceIte]
    split <;> exact done
  unfold cellStep
  repeat' first | exact done | exact again | exact finish _ | exact body .. | split

private theorem row (b : Builder) (t : Token) (hm : b.mode = .row) :
    Good b (b.rowStep t) := by
  have tab : Table b := by unfold Table; rw [hm]; rfl
  have finish (r : Bool) : Good b (b.finishRow r) := by
    unfold finishRow
    split
    · exact done
    · cases r
      · exact done
      · refine tableLower tab rfl rfl ?_ (by rw [hm]; exact Nat.lt_succ_self 1)
        simp only [go, pop, List.length_drop]
        exact Nat.le_trans (Nat.sub_le ..) (until_le ..)
  have h := table b t tab
  unfold rowStep
  repeat' first | exact done | exact finish _ | exact h | split

private theorem group (b : Builder) (t : Token) (hm : b.mode = .tableBody) :
    Good b (b.tableBodyStep t) := by
  have tab : Table b := by unfold Table; rw [hm]; rfl
  have finish (r : Option String) : Good b (b.finishGroup r) := by
    unfold finishGroup
    split
    · exact done
    · cases r
      · refine tableLower tab rfl rfl ?_ (by rw [hm]; exact Nat.lt_succ_self 0)
        simp only [go, pop, List.length_drop]
        exact Nat.le_trans (Nat.sub_le ..) (until_le ..)
      · exact done
  have h := table b t tab
  unfold tableBodyStep
  repeat' first | exact done | exact finish _ | exact h | split

private theorem col (b : Builder) (t : Token) (hm : b.mode = .colgroup) :
    Good b (b.colgroupStep t) := by
  have tab : Table b := by unfold Table; rw [hm]; rfl
  have h := head b t (Or.inl (by rw [tab]; omega))
  have next : Good b (.retry (b.pop.go .inTable)) :=
    tableLower tab rfl rfl (by simp [go, pop]) (by rw [hm]; exact Nat.lt_succ_self 0)
  unfold colgroupStep
  dsimp only
  repeat' first | exact done | exact next | exact h | exact body .. | split

private theorem caption (b : Builder) (t : Token) (hm : b.mode = .caption) :
    Good b (b.captionStep t) := by
  have tab : Table b := by unfold Table; rw [hm]; rfl
  have finish (r : Bool) : Good b (b.finishCaption r) := by
    unfold finishCaption
    split
    · exact done
    · rename_i h
      cases r
      · exact done
      · unfold endScoped
        simp only [h, ↓reduceIte]
        by_cases h' : b.implied.current.is "caption" <;> simp only [h', ↓reduceIte] <;>
          refine tableLower tab rfl rfl ?_ (by rw [hm]; exact Nat.lt_succ_self 0)
        all_goals exact Nat.le_trans (close_le ..) (implied_le b _)
  unfold captionStep
  repeat' first | exact done | exact finish _ | exact body .. | split

private theorem template (b : Builder) (t : Token) (hm : b.mode = .inTemplate) :
    Good b (b.templateStep t) := by
  have tab : Table b := by unfold Table; rw [hm]; rfl
  have h := head b t (Or.inl (by rw [tab]; omega))
  have eof : Good b b.templateEOF := by
    by_cases ht : b.templates.isEmpty
    · simp [templateEOF, ht, Good]
    · simpa [bodyStep, ht] using body b .eof
  unfold templateStep
  split
  · split
    · exact h
    · dsimp only
      split <;> refine tableLower tab rfl (List.length_modifyHead) (Nat.le_refl _) ?_ <;>
        simp [hm, Mode.order]
  all_goals first | exact h | exact done | exact eof | exact body ..

private theorem html (b : Builder) (t : Token) : Good b (b.htmlStep t) := by
  unfold htmlStep
  split
  · exact before b t (by assumption)
  · exact head b t (.inr (by rename_i h; rw [h]; decide))
  · exact noscript b t (by assumption)
  · exact afterHead b t (by assumption)
  · exact body b t
  · rename_i hm
    unfold textStep
    split
    · exact done
    · apply Or.inl
      rw [hm]
      exact Nat.lt_of_le_of_lt (Nat.le_of_eq (stable b.original)) (by decide)
    all_goals exact done
  · exact table b t (by unfold Table; rename_i hm; rw [hm]; rfl)
  · rename_i hm
    unfold tableTextStep
    split
    · exact done
    · exact done
    · apply Or.inl
      rw [hm]
      exact Nat.lt_of_le_of_lt (Nat.le_of_eq (stable b.original)) (by decide)
  · exact caption b t (by assumption)
  · exact col b t (by assumption)
  · exact group b t (by assumption)
  · exact row b t (by assumption)
  · exact cell b t (by assumption)
  · exact template b t (by assumption)
  all_goals first
    | exact afterBody b t (by rename_i h; rw [h]; rfl)
    | exact frameset b t (by rename_i h; rw [h]; rfl)

private theorem foreign {b s : Builder} {t : Token} (h : b.foreignStep t = .inl s) :
    s.mode = b.mode ∧ s.templates = b.templates ∧ s.stack.length ≤ b.stack.length := by
  unfold foreignStep at h
  split at h
  · cases h; exact ⟨rfl, rfl, Nat.le_refl _⟩
  · split at h
    · cases h; exact ⟨rfl, rfl, (List.dropWhile_suffix _).length_le⟩
    · split at h <;> try contradiction
      · dsimp only at h
        repeat' split at h
        all_goals cases h <;> exact ⟨rfl, rfl, Nat.le_refl _⟩
      · cases h; exact ⟨rfl, rfl, Nat.le_refl _⟩

theorem dispatch_decreases {b s : Builder} {t : Token} (h : b.dispatch t = .retry s) :
    Decreases s b := by
  unfold dispatch at h
  split at h
  · rename_i u he
    obtain ⟨hm, ht, hs⟩ := foreign he
    have hd : u.mode.depth u.stack.length ≤ b.mode.depth b.stack.length := by
      rw [hm]; cases b.mode <;> simp [Mode.depth, hs]
    have hh := html u t
    rw [h] at hh
    change Decreases s u at hh
    unfold Decreases at *
    rw [hm, ht] at hh
    rw [hm] at hd
    omega
  · contradiction

end Progress
end Html.Parser
