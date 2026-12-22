import Sse.Run

namespace Sse

abbrev Step (σ α β : Type) := σ → α → σ × List β

private def advance (f : Step σ α β) (acc : σ × List β) (a : α) : σ × List β :=
  let (s, out) := f acc.1 a
  (s, out.reverseAux acc.2)

/-- Tail-recursive traversal. Each produced element is visited exactly
twice even for many tiny chunks. -/
def drive (f : Step σ α β) (s : σ) (xs : List α) : σ × List β :=
  let (t, rev) := xs.foldl (advance f) (s, [])
  (t, rev.reverse)

private theorem fold_acc (f : Step σ α β) (s : σ) (xs : List α) (out : List β) :
    xs.foldl (advance f) (s,out) =
    ((drive f s xs).1, (drive f s xs).2.reverse ++ out) := by
  induction xs generalizing s out with
  | nil => simp [drive]
  | cons a xs ih =>
    simp only [drive, List.foldl_cons, advance, List.reverseAux_eq, List.append_nil,
      List.reverse_reverse]
    rw [ih, ih (f s a).1 _]
    simp

@[simp] theorem drive_nil (f : Step σ α β) (s) : drive f s [] = (s,[]) := rfl

theorem drive_append (f : Step σ α β) (s : σ) (xs ys : List α) :
    drive f s (xs ++ ys) =
      let (t, a) := drive f s xs
      let (u, b) := drive f t ys
      (u, a ++ b) := by
  unfold drive
  rw [List.foldl_append,fold_acc,fold_acc]
  simp [drive]

theorem drive_cons (f : Step σ α β) (s : σ) (x : α) (xs : List α) :
    drive f s (x :: xs) =
      let (t,a) := f s x
      let (u,b) := drive f t xs
      (u,a ++ b) := by
  have one : drive f s [x] = f s x := by simp [drive,advance,List.reverseAux_eq]
  simpa only [List.singleton_append,one] using drive_append f s [x] xs

theorem drive_iff {f : Step σ α β} {R : σ → α → σ → List β → Prop}
    (one : ∀ {s a t ys}, f s a = (t,ys) ↔ R s a t ys) :
    drive f s xs = (t,ys) ↔ Runs R s xs t ys := by
  constructor
  · intro eq
    induction xs generalizing s t ys with
    | nil => cases eq; exact .nil
    | cons x xs ih =>
      rw [drive_cons] at eq
      cases eq
      exact .cons (one.mp (Prod.eta _).symm) (ih (Prod.eta _).symm)
  · intro h
    induction h with
    | nil => rfl
    | cons p _ ih => rw [drive_cons,one.mpr p]; simp only [ih]

/-- Sequential composition, retaining only partial state between chunks. -/
def pipe (f : Step σ α β) (g : Step τ β γ) : Step (σ × τ) α γ := fun (s,t) x =>
  let (u,bs) := f s x
  let (v,cs) := drive g t bs
  ((u,v),cs)

theorem drive_pipe (f : Step σ α β) (g : Step τ β γ) (s : σ) (t : τ) (xs : List α) :
    drive (pipe f g) (s,t) xs =
      let (u,bs) := drive f s xs
      let (v,cs) := drive g t bs
      ((u,v),cs) := by
  induction xs generalizing s t with
  | nil => rfl
  | cons x xs ih =>
    rw [drive_cons, drive_cons f]
    simp only [pipe, ih, drive_append]

end Sse
