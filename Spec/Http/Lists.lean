import Http.Grammar

/-! RFC 9110 §§5.6.1–5.6.2. Lists are parameterized by their member
production. Use a nonempty production, e.g. a token or a quoted string.
Commas consumed inside such a production belong to the member. -/
namespace Http
open Grammar

inductive ListRole where
  | sender
  | recipient (emptyBudget : Nat)
  deriving Repr, DecidableEq

def ListRole.budget : ListRole → Nat
  | .sender => 0
  | .recipient n => n

/-- Bounds count actual members. The receiving implementation supplies
a reasonable empty-element limit separately from the field definition. -/
structure Bounds where
  minimum : Nat := 0
  maximum : Option Nat := none
  deriving Repr, DecidableEq

def Bounds.Allows (b : Bounds) (n : Nat) : Prop :=
  b.minimum ≤ n ∧ ∀ m, b.maximum = some m → n ≤ m

/-- An absent first element with no comma is the zero-member list. -/
def Grammar.slots (element : Rule α) : Rule (List (Option α)) :=
  ((opt element).pair (right comma (opt element)).many).map fun
    | (none, []) => []
    | (first, tail) => first :: tail

/-- §§5.6.1.1–2. The element must not derive the empty string.
Represent the generative and tolerant forms with different roles. -/
def ListOf (role : ListRole) (bounds : Bounds) (element : Rule α)
    (s : String) (xs : List α) : Prop :=
  ∃ parts, Reads (slots element) s parts ∧
    parts.countP Option.isNone ≤ role.budget ∧
    parts.filterMap id = xs ∧ bounds.Allows xs.length

theorem ListOf.count (h : ListOf role bounds element s xs) : bounds.Allows xs.length :=
  let ⟨_, _, _, _, ok⟩ := h
  ok

theorem ListOf.no_empty (h : ListOf .sender bounds element s xs) :
    ∃ parts, Reads (slots element) s parts ∧ parts.filterMap id = xs ∧ none ∉ parts := by
  obtain ⟨parts, read, bound, rfl, _⟩ := h
  refine ⟨parts, read, rfl, ?_⟩
  have zero : parts.countP Option.isNone = 0 := Nat.eq_zero_of_le_zero bound
  exact fun mem => by simpa using List.countP_eq_zero.mp zero none mem

theorem ListOf.receive (h : ListOf .sender bounds element s xs) (n : Nat) :
    ListOf (.recipient n) bounds element s xs := by
  obtain ⟨parts, read, limit, rest⟩ := h
  exact ⟨parts, read, Nat.le_trans limit (Nat.zero_le n), rest⟩

namespace Grammar
open Abnf.Source

private theorem atoms (test : Char → Bool) :
    Parts (fun s c => s = [c] ∧ test c) cs xs ↔ cs = xs ∧ ∀ c ∈ cs, test c := by
  constructor
  · intro h
    induction h with
    | nil => simp
    | cons _ head _ ih =>
      obtain ⟨rfl, t⟩ := head
      exact ⟨by simp [ih.1], List.forall_mem_cons.mpr ⟨t,ih.2⟩⟩
  · rintro ⟨rfl, ok⟩
    induction cs with
    | nil => exact .nil
    | cons c cs ih =>
      obtain ⟨a, b⟩ := List.forall_mem_cons.mp ok
      exact .cons (x := [c]) (by simp) ⟨rfl,a⟩ (ih b)

/-- Link the typed production used in larger grammars to the standalone
token predicate. In particular the parser cannot fold token case. -/
theorem token_iff {value : String} : Reads token s value ↔ Token s ∧ s = value := by
  rw [Reads, Form.generates_iff]
  simp only [token, plus, Form.denotes]
  constructor
  · rintro ⟨_, ⟨⟨c,cs⟩, ⟨_,_,eq,⟨rfl,tc⟩,tail⟩, rfl⟩, rfl⟩
    obtain ⟨rfl, ok⟩ := (atoms tchar).mp tail
    rename_i cs
    dsimp only [Prod.fst, Prod.snd, List.singleton_append] at eq tc ⊢
    have se : s = String.ofList (c::cs) := String.toList_injective (by simp [eq])
    exact ⟨⟨by simp [se], by rw [eq]; exact List.forall_mem_cons.mpr ⟨tc,ok⟩⟩,se⟩
  · rintro ⟨⟨ne,ok⟩,rfl⟩
    refine ⟨s.toList, ?_, String.ofList_toList⟩
    cases e : s.toList with
    | nil => exact (ne (String.toList_eq_nil_iff.mp e)).elim
    | cons c cs =>
      rw [e] at ok
      obtain ⟨a, b⟩ := List.forall_mem_cons.mp ok
      exact ⟨(c,cs),⟨[c],cs,rfl,⟨rfl,a⟩,(atoms tchar).mpr ⟨rfl,b⟩⟩,rfl⟩

end Grammar
end Http
