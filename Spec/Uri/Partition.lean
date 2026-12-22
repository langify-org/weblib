import Uri.Layout

/-! Recover the layout from the first literal delimiters. In particular
a relative path can contain a colon only after the first slash. -/
namespace Uri
open Abnf

namespace Layout

private abbrev slashTail : Expr := .seq (.range 47 47) (.ref "segment")

private theorem slash_path (h : Part "path-abempty" p) : SlashPath p := by
  rw [Spells.rule (body := .rep 0 none slashTail) (by rfl)] at h
  obtain ⟨parts, _, _, each, eq⟩ := Derives.rep_iff.mp h
  cases parts with
  | nil => left; simpa using eq.symm
  | cons x xs =>
    obtain ⟨u,v,hu,_,rfl⟩ := Derives.seq_iff.mp (each x List.mem_cons_self)
    obtain rfl := Source.terminal_iff.mp hu
    right
    cases e : p.toList with
    | nil => simp [e] at eq
    | cons c cs =>
      simp [e] at eq
      have char : c = '/' := Char.toNat_inj.mp eq.1.symm
      exact ⟨String.ofList cs, String.toList_injective (by simp [e,char])⟩

private def First (p : String) : Prop := ∀ cs, p.toList ≠ '/' :: cs

private theorem first_append {x : String} (no : '/' ∉ x.toList) (ne : x ≠ "") :
    First (x ++ tail) := by
  intro cs eq
  rw [String.toList_append, List.append_eq_cons_iff] at eq
  rcases eq with ⟨e,_⟩|⟨xs,e,_⟩
  · exact ne (String.toList_eq_nil_iff.mp e)
  · simp [e] at no

private theorem segment_ne (h : Part "segment-nz" x) : x ≠ "" := by
  rintro rfl
  have cert : Covered grammar "segment-nz" 64 := by decide +kernel
  have no : check grammar "segment-nz" 64 cert [] = false := by decide +kernel +revert
  have yes : check grammar "segment-nz" 64 cert [] = true := check_iff.mpr h
  contradiction

private theorem rootless (h : Part "path-rootless" p) : First p := by
  rw [Spells.rule (body := .seq (.ref "segment-nz") (.ref "path-abempty")) (by rfl), Spells.seq] at h
  obtain ⟨x,y,hx,_,rfl⟩ := h
  exact first_append (Spells.excludesChar (name := "segment-nz") (by decide +kernel) hx) (segment_ne hx)

private theorem noscheme (h : Part "path-noscheme" p) : First p ∧ RelativeHead p := by
  rw [Spells.rule (body := .seq (.ref "segment-nz-nc") (.ref "path-abempty")) (by rfl), Spells.seq] at h
  obtain ⟨x,y,hx,hy,rfl⟩ := h
  have s : '/' ∉ x.toList := Spells.excludesChar (name := "segment-nz-nc") (by decide +kernel) hx
  have c : ':' ∉ x.toList := Spells.excludesChar (name := "segment-nz-nc") (by decide +kernel) hx
  have ne : x ≠ "" := by
    rintro rfl
    have cert : Covered grammar "segment-nz-nc" 64 := by decide +kernel
    have no : check grammar "segment-nz-nc" 64 cert [] = false := by decide +kernel +revert
    have yes : check grammar "segment-nz-nc" 64 cert [] = true := check_iff.mpr hx
    contradiction
  refine ⟨first_append s ne, ?_⟩
  have safe : ∀ a ∈ x.toList, (a != '/') = true :=
    fun a ha => bne_iff_ne.mpr fun eq => s (eq ▸ ha)
  unfold RelativeHead
  rw [String.toList_append, List.takeWhile_append_of_pos safe]
  rcases slash_path hy with rfl | ⟨y,rfl⟩ <;> simp [c]

private theorem absolute_path (h : Part "path-absolute" p) : NoNetwork p ∧ RelativeHead p := by
  let tail := Expr.seq (.ref "segment-nz") (.ref "path-abempty")
  rw [Spells.rule (body := .seq (.range 47 47) (.rep 0 (some 1) tail)) (by rfl), Spells.seq] at h
  obtain ⟨x,y,hx,hy,rfl⟩ := h
  obtain rfl := (Spells.char '/').mp hx
  refine ⟨?_, by simp [RelativeHead]⟩
  intro cs eq
  have starts : y.toList = '/' :: cs := by simpa using eq
  rcases Spells.opt.mp hy with rfl | hz
  · contradiction
  · exact rootless ((Spells.rule (body := tail) (by rfl)).mpr hz) cs starts

private theorem empty_path (h : Part "path-empty" p) : p = "" := by
  rw [Spells.rule (body := .empty) (by rfl)] at h
  have eq : ∀ {xs}, Derives grammar .empty xs → xs = [] := by intro xs d; cases d; rfl
  simpa using eq h

private theorem relative_head (h : Hierarchy false a p) : RelativeHead (marked "//" a ++ p) := by
  cases a with
  | some a => simp [RelativeHead, marked]
  | none =>
    simp only [marked, String.empty_append]
    rcases h with hp|hp|hp
    · exact (absolute_path hp).2
    · exact (noscheme hp).2
    · rw [empty_path hp]; simp [RelativeHead]

private theorem no_network (h : Hierarchy b none p) : NoNetwork p := by
  rcases h with hp|hp|hp
  · exact (absolute_path hp).1
  · intro cs
    cases b
    · exact (noscheme hp).1 ('/' :: cs)
    · exact rootless hp ('/' :: cs)
  · rw [empty_path hp]; intro cs; simp

theorem split_render (h : Layout c) : split c.render = c := by
  obtain ⟨s,a,p,q,f⟩ := c
  obtain ⟨hs,hp,hq,_⟩ := h
  dsimp only at hs hp hq
  have marks := hier_no_mark hp
  have safe : '#' ∉ (schemePart s).toList ∧ '?' ∉ (schemePart s).toList := by
    cases s with
    | none => simp [schemePart]
    | some x =>
      have h1 : '#' ∉ x.toList := Spells.excludesChar (name := "scheme") (by decide +kernel) hs
      have h2 : '?' ∉ x.toList := Spells.excludesChar (name := "scheme") (by decide +kernel) hs
      simp [schemePart,h1,h2]
  refine split_at ?_ ?_ ?_ ?_
  · have tail : '#' ∉ (marked "?" q).toList := by
      cases q with
      | none => simp [marked]
      | some x =>
        have hx : '#' ∉ x.toList := Spells.excludesChar (name := "query") (by decide +kernel) hq
        simp [marked,hx]
    rw [String.toList_append, List.mem_append, not_or, String.toList_append, List.mem_append, not_or]
    exact ⟨⟨safe.1,marks.1⟩,tail⟩
  · rw [String.toList_append, List.mem_append, not_or]
    exact ⟨safe.2,marks.2⟩
  · cases s with
    | none => exact relative_head hp
    | some x =>
      constructor <;> refine Spells.excludesChar (name := "scheme") ?_ hs <;> decide +kernel
  · cases a with
    | none => exact no_network hp
    | some x => exact ⟨Spells.excludesChar (by decide +kernel) hp.1, slash_path hp.2⟩

end Layout

theorem Partition.split_eq (h : Partition s c) : split s = c :=
  h.2 ▸ h.1.split_render

theorem split_iff (h : Reference s) : split s = c ↔ Partition s c := by
  obtain ⟨d,hd⟩ := Layout.reference_iff.mp h
  rw [hd.split_eq]
  exact ⟨fun eq => eq ▸ hd, fun hc => hd.split_eq.symm.trans hc.split_eq⟩

theorem Partition.reference (h : Partition s c) : Reference s := Layout.reference_iff.mpr ⟨_,h⟩

theorem Partition.unique (h : Partition s a) (k : Partition s b) : a = b :=
  h.split_eq.symm.trans k.split_eq

theorem Partition.syntax_iff (h : Partition s c) : Syntax s ↔ c.scheme.isSome := by
  rw [Layout.syntax_iff]
  exact ⟨fun ⟨_,p,q⟩ => p.unique h ▸ q, fun q => ⟨_,h,q⟩⟩

theorem Partition.absolute_iff (h : Partition s c) :
    Absolute s ↔ c.scheme.isSome ∧ c.fragment = none := by
  rw [Layout.absolute_layout]
  exact ⟨fun ⟨_,p,q⟩ => p.unique h ▸ q, fun q => ⟨_,h,q⟩⟩

theorem Syntax.reference (h : Syntax s) : Reference s :=
  let ⟨_,p,_⟩ := Layout.syntax_iff.mp h
  p.reference

theorem Absolute.syntax (h : Absolute s) : Syntax s :=
  let ⟨c,p,sch,_⟩ := Layout.absolute_layout.mp h
  Layout.syntax_iff.mpr ⟨c,p,sch⟩

theorem Reference.partition (h : Reference s) : Partition s (split s) := (split_iff h).mp rfl

theorem Layout.withoutFragment (h : Layout c) : Layout {c with fragment := none} :=
  ⟨h.scheme,h.hier,h.query,trivial⟩

end Uri
