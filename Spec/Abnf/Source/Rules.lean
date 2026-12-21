import Abnf.Source.Syntax

/-!
# Ordered definitions and incremental alternatives

For a self-contained grammar, an ordinary definition must have a fresh
name, and an incremental alternative needs a previous definition. Later
references are fine. Host-supplied definitions can also precede a fragment.
-/
namespace Abnf.Source

def extend (g : Grammar) (key : String) (old extra : Expr) : Grammar :=
  g.map fun p => if p.1 == key then (key, .alt old extra) else p

inductive Adds : Grammar → Rule → Grammar → Prop where
  | define : g.lookup k = none → Adds g ⟨k,false,e⟩ (g ++ [(k,e)])
  | more : g.lookup k = some old → Adds g ⟨k,true,e⟩ (extend g k old e)

inductive Assembles : Grammar → List Rule → Grammar → Prop where
  | nil : Assembles g [] g
  | cons : Adds g r h → Assembles h rs out → Assembles g (r :: rs) out

def add? (g : Grammar) (r : Rule) : Option Grammar :=
  match r.extend, g.lookup r.name with
  | false, none => some (g ++ [(r.name,r.body)])
  | true, some e => some (extend g r.name e r.body)
  | _, _ => none

theorem add_iff : add? g r = some out ↔ Adds g r out := by
  constructor
  · rcases r with ⟨k,b,e⟩
    cases b <;> cases h : g.lookup k <;> simp [add?, h]
    · rintro rfl; exact .define h
    · rintro rfl; exact .more h
  · intro h
    cases h with
    | define eq | more eq => simp [add?, eq]

def assemble (g : Grammar) (rules : List Rule) : Option Grammar := rules.foldlM add? g

theorem assemble_iff : assemble g rules = some out ↔ Assembles g rules out := by
  induction rules generalizing g with
  | nil =>
    constructor
    · intro h; cases h; exact .nil
    · intro h; cases h; rfl
  | cons r rs ih =>
    change (Option.bind (add? g r) fun next => assemble next rs) = some out ↔ _
    rw [Option.bind_eq_some_iff]
    constructor
    · rintro ⟨_, step, rest⟩
      exact .cons (add_iff.mp step) (ih.mp rest)
    · intro h
      cases h with
      | cons step rest => exact ⟨_, add_iff.mpr step, ih.mpr rest⟩

theorem lookup_extend {g : Grammar} (h : g.lookup k = some old) :
    (extend g k old extra).lookup k = some (.alt old extra) := by
  induction g with
  | nil => contradiction
  | cons p g ih =>
    obtain ⟨key, body⟩ := p
    by_cases eq : key = k
    · simp [extend, eq]
    · have ne : (k == key) = false := by simp [Ne.symm eq]
      simp [extend, List.lookup_cons, eq, ne]
      simpa [extend] using ih (by simpa [List.lookup_cons, ne] using h)

/-- An extension adds an alternative without giving either branch priority.
References in both branches are interpreted in the resulting grammar. -/
theorem extended_iff {g : Grammar} (h : g.lookup k = some old) :
    let final := extend g k old extra
    Derives final (.ref k) xs ↔ Derives final old xs ∨ Derives final extra xs :=
  (Derives.ref_iff (lookup_extend h)).trans Derives.alt_iff

end Abnf.Source
