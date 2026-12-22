import Http.Fields
import HttpLean.Grammar

/-! RFC 9110 §§5.1–5.3. Operate on occurrences, keeping the incoming order. -/
namespace Http

def sameName (a b : String) := a.toLower == b.toLower

theorem sameName_iff : sameName a b ↔ SameName a b := by simp [sameName, SameName]

def ignorable [DecidableEq α] (meaning : Sections → α) (n : String) (msg : Sections) :=
  let keep := fun (f : Field) => !sameName f.name n
  decide (meaning msg = meaning ⟨msg.headers.filter keep, msg.trailers.filter keep⟩)

theorem ignorable_iff [DecidableEq α] {meaning : Sections → α} :
    ignorable meaning n msg ↔ Ignorable meaning n msg := by
  exact decide_eq_true_iff

def Field.check (f : Field) := isToken f.name && isFieldValue f.value

theorem Field.check_iff : Field.check f ↔ Field.Syntax f := by
  simp [check, Syntax, isToken_iff, isFieldValue_iff]

def values (name : String) (fs : Fields) : List String :=
  (fs.filter (fun f => sameName f.name name)).map Field.value

private theorem selected (n : String) (fs : Fields) : Selects n fs (values n fs) := by
  induction fs with
  | nil => exact .nil
  | cons f fs ih =>
    by_cases h : sameName f.name n
    · simpa [values, h] using Selects.keep (sameName_iff.mp h) ih
    · simpa [values, h] using Selects.skip (fun p => h (sameName_iff.mpr p)) ih

theorem values_iff : values n fs = xs ↔ Selects n fs xs :=
  ⟨fun eq => eq ▸ selected n fs, (selected n fs).unique⟩

theorem values_append (n : String) (fs gs : Fields) :
    values n (fs ++ gs) = values n fs ++ values n gs :=
  values_iff.mpr ((selected n fs).append (selected n gs))

private theorem named (h : SameName a b) : values a fs = values b fs := by
  simp only [values, sameName, show a.toLower = b.toLower from h]

private theorem absent (h : ∀ f ∈ fs, ¬ SameName f.name n) : values n fs = [] := by
  simpa [values, List.filter_eq_nil_iff, sameName_iff] using h

def sameOrder (fs gs : Fields) :=
  (fs ++ gs).all fun f => values f.name fs == values f.name gs

theorem sameOrder_iff : sameOrder fs gs ↔ SameOrder fs gs := by
  simp only [sameOrder, List.all_eq_true, beq_iff_eq, SameOrder, ← values_iff]
  constructor
  · intro ok n xs
    by_cases h : ∃ f ∈ fs ++ gs, SameName f.name n
    · obtain ⟨f,mem,e⟩ := h
      rw [← named e, ← named (fs := gs) e, ok f mem]
    · have no : ∀ f ∈ fs ++ gs, ¬ SameName f.name n := by simpa using h
      obtain ⟨a,b⟩ := List.forall_mem_append.mp no
      rw [absent a, absent b]
  · exact fun h f _ => (h f.name _).mpr rfl

def mayRepeat (lists : ListFields) (name : String) : Bool :=
  name.toLower == "set-cookie" || canCombine lists name

theorem mayRepeat_iff : mayRepeat lists name ↔ MayRepeat lists name := by
  simp [mayRepeat, MayRepeat]

def Sections.check (lists : ListFields) (message : Sections) :=
  let fs := message.headers ++ message.trailers
  fs.all Field.check && fs.all fun f => mayRepeat lists f.name || (values f.name fs).length ≤ 1

theorem Sections.check_iff : Sections.check lists msg ↔ Sections.Producer lists msg := by
  simp [check, Producer, Field.check_iff, mayRepeat_iff, ← values_iff, or_comm]
  grind

def view (lists : ListFields) (join : Bool) (ows name : String) :
    List String → Option FieldView
  | [] => some .absent
  | [x] => some (.combined x)
  | x :: y :: xs =>
    let vs := x :: y :: xs
    if !mayRepeat lists name then some (.duplicate vs)
    else if !join || !canCombine lists name then some (.separate vs)
    else if Space.check .optional ows then some (.combined (("," ++ ows).intercalate vs))
    else none

theorem view_iff : view lists join ows name xs = some v ↔ Views lists join ows name xs v := by
  constructor
  · rcases xs with _ | ⟨x, _ | ⟨y, ys⟩⟩
    · intro h; cases h; exact .absent
    · intro h; cases h; exact .one
    · rw [view]
      dsimp only
      split
      · intro h; cases h; exact .conflict (by simp_all [← mayRepeat_iff])
      split
      · intro h; cases h; exact .separate (by simp_all [← mayRepeat_iff]) (by simp_all)
      split
      · intro h; cases h; exact .join (by simp_all) (by simp_all) (Space.check_iff.mp (by assumption))
      · simp
  · intro h
    cases h with
    | absent | one => rfl
    | conflict bad => simp [view, ← Bool.not_eq_true, mayRepeat_iff, bad]
    | separate ok reason =>
      rcases reason with a | a <;> simp [view, mayRepeat_iff.mpr ok, a]
    | join ok want space =>
      simp [view, mayRepeat, ok, want, Space.check_iff.mpr space]

def combine (lists : ListFields) (join : Bool) (ows name : String) (fs : Fields) :=
  view lists join ows name (values name fs)

theorem combine_iff : combine lists join ows n fs = some v ↔ Combines lists join ows n fs v := by
  simp [combine, Combines, ← values_iff, view_iff]

def Proxy.required (p : Proxy) (name : String) : Bool :=
  !(p.nominated.any (sameName · name)) && !p.blocked name.toLower && !p.transformed name.toLower

theorem Proxy.required_iff : Proxy.required p n ↔ Proxy.Required p n := by
  simp [required, Required, ← Bool.not_eq_true, sameName_iff, and_assoc]

def Proxy.check (p : Proxy) (input output : Fields) : Bool :=
  input.all fun f => !p.required f.name || values f.name input == values f.name output

theorem Proxy.check_iff : Proxy.check p input output ↔ Proxy.Forwards p input output := by
  simp [check, Forwards, ← values_iff, ← Bool.not_eq_true, required_iff]
  grind

def Proxy.forward (p : Proxy) (input : Fields) :=
  input.filter fun f => p.required f.name

theorem Proxy.forward_iff : Proxy.forward p fs = gs ↔ Proxy.Projects p fs gs := by
  constructor
  · rintro rfl
    induction fs with
    | nil => exact .nil
    | cons f fs ih =>
      by_cases h : p.Required f.name
      · simpa [forward, required_iff.mpr h] using Projects.pass h ih
      · simpa [forward, show p.required f.name = false by simp [← Bool.not_eq_true, required_iff, h]]
          using Projects.skip h ih
  · intro h
    induction h with
    | nil => rfl
    | pass ok _ ih => simp [forward, required_iff.mpr ok, ← ih]
    | skip no _ ih => simp [forward, required_iff, no, ← ih]

theorem Proxy.forward_preserves (p : Proxy) (input : Fields) (req : p.Required name) :
    values name (p.forward input) = values name input := by
  rw [values, forward, List.filter_filter, values]
  congr 1
  apply List.filter_congr
  intro f _
  by_cases h : sameName f.name name
  · have e : f.name.toLower = name.toLower := sameName_iff.mp h
    have ok : p.required f.name = p.required name := by simp [required, sameName, e]
    simp [ok, required_iff.mpr req]
  · simp [h]

theorem Proxy.forward_passes (p : Proxy) (input : Fields) : p.Passes input (p.forward input) := by
  constructor
  · intro f _ req xs hs
    rw [← values_iff, p.forward_preserves _ req]
    exact values_iff.mpr hs
  · intro f h
    exact required_iff.mp (List.mem_filter.mp h).2

def relevant (known : String → Bool) (fs : Fields) := fs.filter (fun f => known f.name.toLower)

theorem relevant_iff : relevant known fs = out ↔ Relevant known fs out := eq_comm

def recognizesCore (known : String → Bool) := known "connection" && known "host"

theorem recognizesCore_iff : recognizesCore known ↔ RecognizesCore known := by
  simp [recognizesCore, RecognizesCore, and_comm]

def controlFirst (control : String → Bool) (fs : Fields) :=
  decide (fs.Pairwise fun a b => control b.name.toLower → control a.name.toLower)

theorem controlFirst_iff {control : String → Bool} : controlFirst control fs ↔ ControlFirst control fs := decide_eq_true_iff

def mayApply (complete authorized : Bool) := authorized && complete

theorem mayApply_iff : mayApply complete authorized ↔ MayApply complete authorized := by
  simp [mayApply, MayApply, and_comm]

end Http
