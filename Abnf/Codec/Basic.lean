import Abnf

/-! Typed syntax for an ABNF expression. The public laws concern whole
words. Internally, retaining all possible suffixes makes concatenation
work even when the first successful alternative consumes too little. -/
namespace Abnf

structure Codec (g : Grammar) (e : Expr) where
  Value : Type
  render : Value → Word
  valid : ∀ v, Derives g e (render v)
  scan : Word → List (Value × Word)
  sound : ∀ {input v rest}, (v, rest) ∈ scan input → render v ++ rest = input
  complete : ∀ {w}, Derives g e w → ∀ rest, ∃ v, (v, rest) ∈ scan (w ++ rest)

namespace Codec
variable (c : Codec g e)

/-- Choose the first complete reading. This is a selection policy on
values, not a priority rule in the language of the grammar. -/
def parse (w : Word) : Option c.Value :=
  ((c.scan w).find? fun p => p.2.isEmpty).map Prod.fst

theorem render_parse {v : c.Value} (h : c.parse w = some v) : c.render v = w := by
  obtain ⟨⟨v, rest⟩, found, rfl⟩ := Option.map_eq_some_iff.mp h
  have ok := List.find?_some found
  simp at ok
  subst rest
  simpa using c.sound (List.mem_of_find?_eq_some found)

theorem parse_iff : (c.parse w).isSome = true ↔ Derives g e w := by
  constructor
  · intro h
    exact c.render_parse (Option.some_get h).symm ▸ c.valid _
  · intro h
    obtain ⟨v, hit⟩ := c.complete h []
    rw [List.append_nil] at hit
    simp only [parse, Option.isSome_map, List.find?_isSome]
    exact ⟨_, hit, rfl⟩

theorem render_iff : (∃ v, c.render v = w) ↔ Derives g e w := by
  constructor
  · rintro ⟨v, rfl⟩
    exact c.valid v
  · intro h
    exact ⟨_, c.render_parse (Option.some_get (c.parse_iff.mpr h)).symm⟩

/-- Recovering the same value needs an unambiguous spelling. -/
theorem parse_render (unique : ∀ a b, c.render a = c.render b → a = b) (v : c.Value) :
    c.parse (c.render v) = some v := by
  have p := (Option.some_get (c.parse_iff.mpr (c.valid v))).symm
  exact p.trans (congrArg some (unique _ _ (c.render_parse p)))

/-- Give syntax a more convenient representation. A left inverse suffices
to preserve every spelling selected by the original parser. -/
def recode (encode : c.Value → α) (decode : α → c.Value)
    (back : ∀ v, decode (encode v) = v) : Codec g e where
  Value := α
  render v := c.render (decode v)
  valid v := c.valid (decode v)
  scan w := (c.scan w).map fun (v, rest) => (encode v, rest)
  sound := by
    intro input v rest h
    obtain ⟨⟨x, tail⟩, mem, eq⟩ := List.mem_map.mp h
    cases eq
    rw [back]
    exact c.sound mem
  complete := by
    intro w h rest
    obtain ⟨v, mem⟩ := c.complete h rest
    exact ⟨encode v, List.mem_map.mpr ⟨_, mem, rfl⟩⟩

def empty : Codec g .empty where
  Value := Unit
  render _ := []
  valid _ := .empty
  scan xs := [((), xs)]
  sound := by simp
  complete := by intro w p; cases p; simp

abbrev Terminal (lo hi : Nat) := {n : Nat // lo ≤ n ∧ n ≤ hi}

def range (lo hi : Nat) : Codec g (.range lo hi) where
  Value := Terminal lo hi
  render v := [v.val]
  valid v := .range v.property.1 v.property.2
  scan
    | [] => []
    | x :: xs => if h : lo ≤ x ∧ x ≤ hi then [(⟨x, h⟩, xs)] else []
  sound := by
    rintro (_ | ⟨x,xs⟩) v rest h
    · contradiction
    · dsimp only at h; split at h
      · cases List.mem_singleton.mp h; rfl
      · contradiction
  complete := by
    intro w h rest
    obtain ⟨x, rfl, p, q⟩ := Derives.range_iff.mp h
    simp [p, q]

def ref (found : g.lookup name = some e) (body : Codec g e) : Codec g (.ref name) where
  Value := body.Value
  render := body.render
  valid v := .ref found (body.valid v)
  scan := body.scan
  sound := body.sound
  complete h := body.complete ((Derives.ref_iff found).mp h)

def alt (a : Codec g l) (b : Codec g r) : Codec g (.alt l r) where
  Value := Sum a.Value b.Value
  render := Sum.elim a.render b.render
  valid
    | .inl x => .left (a.valid x)
    | .inr y => .right (b.valid y)
  scan w := (a.scan w).map (fun (x, rest) => (.inl x, rest)) ++
            (b.scan w).map (fun (y, rest) => (.inr y, rest))
  sound := by
    intro input v rest h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨⟨x, _⟩, mem, eq⟩ := List.mem_map.mp h
      cases eq; exact a.sound mem
    · obtain ⟨⟨y, _⟩, mem, eq⟩ := List.mem_map.mp h
      cases eq; exact b.sound mem
  complete := by
    intro w h rest
    rcases Derives.alt_iff.mp h with h | h
    · obtain ⟨x, mem⟩ := a.complete h rest
      exact ⟨.inl x, List.mem_append_left _ (List.mem_map.mpr ⟨_, mem, rfl⟩)⟩
    · obtain ⟨y, mem⟩ := b.complete h rest
      exact ⟨.inr y, List.mem_append_right _ (List.mem_map.mpr ⟨_, mem, rfl⟩)⟩

def seq (a : Codec g l) (b : Codec g r) : Codec g (.seq l r) where
  Value := a.Value × b.Value
  render p := a.render p.1 ++ b.render p.2
  valid p := .seq (a.valid p.1) (b.valid p.2)
  scan w := (a.scan w).flatMap fun (x, tail) =>
    (b.scan tail).map fun (y, rest) => ((x, y), rest)
  sound := by
    intro input v rest h
    obtain ⟨⟨x, tail⟩, hx, h⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨y, rest⟩, hy, eq⟩ := List.mem_map.mp h
    cases eq
    exact (List.append_assoc ..).trans ((congrArg (a.render x ++ ·) (b.sound hy)).trans (a.sound hx))
  complete := by
    intro w h rest
    obtain ⟨u, v, p, q, rfl⟩ := Derives.seq_iff.mp h
    obtain ⟨x, hx⟩ := a.complete p (v ++ rest)
    obtain ⟨y, hy⟩ := b.complete q rest
    rw [List.append_assoc]
    exact ⟨(x, y), List.mem_flatMap.mpr ⟨_, hx, List.mem_map.mpr ⟨_, hy, rfl⟩⟩⟩

end Codec
end Abnf
