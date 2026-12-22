import Http.Recovery
import HttpLean.Fields

/-! RFC 9110 §§5.4–5.5. Preserve the two independent safety decisions
for losing field data and retaining forbidden control characters. -/
namespace Http

def Limits.fits (l : Limits) (s : FieldSizes) : Bool :=
  s.lines.all (· ≤ l.line) && s.values.all (· ≤ l.value) && s.total ≤ l.total

theorem Limits.fits_iff : Limits.fits l sizes ↔ Limits.Fits l sizes := by
  simp [fits, Fits, and_assoc]

def Limits.server (l : Limits) (sizes : FieldSizes) (status : Option Nat) : Bool :=
  if l.fits sizes then status.isNone else status.any fun n => 400 ≤ n && n < 500

theorem Limits.server_iff : Limits.server l sizes status ↔ Limits.Server l sizes status := by
  simp [server, Server, fits_iff, Option.any_eq_true]
  split <;> simp_all [← fits_iff]

def clientLimit (limit : Nat) (raw : String) (framingSafe meaningSafe : Bool) (action : Excess) :
    Option (Option String) :=
  if raw.length ≤ limit then some (some raw)
  else if framingSafe && meaningSafe then
    match action with
    | .reject => none
    | .discard => some none
    | .truncate n => if n ≤ limit then some (some (String.ofList (raw.toList.take n))) else none
  else none

theorem clientLimit_iff : clientLimit limit raw f m action = out ↔
    ClientLimit limit raw f m action out := by
  constructor
  · rintro rfl
    unfold clientLimit
    split
    · exact .fits (by assumption)
    split
    · rename_i ok
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
      cases action with
      | reject => exact .reject (by omega) (by simp)
      | discard => exact .discard (by omega) a b rfl
      | truncate n =>
        dsimp only
        split
        · exact .truncate (by omega) a b rfl (by omega)
        · exact .reject (by omega) (by simp; grind)
    · exact .reject (by omega) (by grind)
  · intro h
    cases h <;> simp only [clientLimit] <;> grind

theorem dropWhile_iff : xs.dropWhile wsp = ys ↔ WithoutLeading xs ys := by
  constructor
  · rintro rfl
    refine ⟨xs.takeWhile wsp, List.takeWhile_append_dropWhile.symm,
      List.all_eq_true.mp List.all_takeWhile, ?_⟩
    intro c eq
    have stop := List.head?_dropWhile_not wsp xs
    rw [eq] at stop
    exact stop
  · rintro ⟨pad,rfl,all,stop⟩
    rw [List.dropWhile_append_of_pos all]
    cases ys with
    | nil => rfl
    | cons c rest => simp [stop c rfl]

def trim (s : String) : String :=
  .ofList ((s.toList.dropWhile wsp).reverse.dropWhile wsp).reverse

theorem trim_iff : trim s = value ↔ Trimmed s value := by
  simp only [Trimmed, ← dropWhile_iff, exists_eq_left']
  rw [← List.reverse_inj, List.reverse_reverse]
  exact (String.toList_inj (s₁ := trim s)).symm.trans (by rw [trim, String.toList_ofList])

def recoverOctet (p : Recovery) (c : Char) : Option Char :=
  if dangerous c then if p.replaceDanger then some ' ' else none
  else if c.toNat ≤ 255 && (wsp c || fieldVChar c || p.safeContext) then some c else none

theorem recoverOctet_iff : recoverOctet p c = some d ↔ RecoversOctet p c d := by
  unfold recoverOctet RecoversOctet
  repeat' split
  all_goals simp_all <;> grind

theorem mapM_iff {f : α → Option β} {r : α → β → Prop}
    (one : ∀ {x y}, f x = some y ↔ r x y) : xs.mapM f = some ys ↔ Each r xs ys := by
  induction xs generalizing ys with
  | nil =>
    constructor
    · intro eq; cases eq; exact .nil
    · intro h; cases h; rfl
  | cons x xs ih =>
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, one, ih, pure, Option.some.injEq]
    constructor
    · rintro ⟨_,a,_,b,rfl⟩
      exact .cons a b
    · intro h
      cases h with
      | cons a b => exact ⟨_,a,_,b,rfl⟩

def recover (p : Recovery) (raw : String) : Option String :=
  (raw.toList.mapM (recoverOctet p)).map (trim ∘ String.ofList)

theorem recover_iff : recover p raw = some v ↔ Recovers p raw v := by
  simp only [recover, Recovers, Option.map_eq_some_iff, mapM_iff recoverOctet_iff,
    Function.comp_apply, trim_iff]

end Http
