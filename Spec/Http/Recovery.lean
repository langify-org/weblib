import Http.Fields

/-! RFC 9110 §§5.4–5.5. Limit decisions depend on the recipient.
Every character represents a single octet, including an opaque obs-text
octet. Recovery does not grant producer conformance. -/
namespace Http

/-- Wire lengths come from the transport. The value limits apply even
when every individual field line fits. -/
structure FieldSizes where
  lines : List Nat
  values : List Nat
  total : Nat
  deriving Repr

structure Limits where
  line : Nat
  value : Nat
  total : Nat
  deriving Repr

def Limits.Fits (l : Limits) (sizes : FieldSizes) : Prop :=
  (∀ n ∈ sizes.lines, n ≤ l.line) ∧ (∀ n ∈ sizes.values, n ≤ l.value) ∧ sizes.total ≤ l.total

/-- Status generated specifically by this check. The choice of 4xx
is a server decision. No universal limit is supplied by §5.4. -/
def Limits.Server (l : Limits) (sizes : FieldSizes) (status : Option Nat) : Prop :=
  (l.Fits sizes ∧ status = none) ∨
  (¬l.Fits sizes ∧ ∃ n, status = some n ∧ 400 ≤ n ∧ n < 500)

theorem Limits.must_respond {l : Limits} (h : l.Server sizes status) (bad : ¬l.Fits sizes) :
    ∃ n, status = some n ∧ 400 ≤ n ∧ n < 500 := (h.resolve_left fun p => bad p.1).2

inductive Excess where
  | reject
  | discard
  | truncate (length : Nat)
  deriving Repr, DecidableEq

/-- A client may choose a loss only with evidence from the field
definition that framing and response semantics are both unaffected.
A present result wraps a possibly discarded line. -/
inductive ClientLimit (limit : Nat) (raw : String) (framingSafe meaningSafe : Bool)
    (action : Excess) : Option (Option String) → Prop where
  | fits : raw.length ≤ limit → ClientLimit limit raw framingSafe meaningSafe action (some (some raw))
  | discard : limit < raw.length → framingSafe → meaningSafe → action = .discard →
      ClientLimit limit raw framingSafe meaningSafe action (some none)
  | truncate : limit < raw.length → framingSafe → meaningSafe → action = .truncate n → n ≤ limit →
      ClientLimit limit raw framingSafe meaningSafe action (some (some (String.ofList (raw.toList.take n))))
  | reject : limit < raw.length → (framingSafe = false ∨ meaningSafe = false ∨ action = .reject ∨
      ∃ n, action = .truncate n ∧ limit < n) → ClientLimit limit raw framingSafe meaningSafe action none

/-- An initial run of SP/HTAB is maximal. Do not use Unicode whitespace. -/
def WithoutLeading (xs ys : List Char) : Prop :=
  ∃ pad, xs = pad ++ ys ∧ (∀ c ∈ pad, wsp c) ∧ ∀ c, ys.head? = some c → wsp c = false

def Trimmed (s value : String) : Prop :=
  ∃ mid, WithoutLeading s.toList mid ∧ WithoutLeading mid.reverse value.toList.reverse

structure Recovery where
  replaceDanger : Bool
  safeContext : Bool
  deriving Repr

/-- Only the three singled-out characters can be replaced with SP.
Other forbidden controls may be retained only in a safe context. -/
def RecoversOctet (p : Recovery) (c d : Char) : Prop :=
  (dangerous c ∧ p.replaceDanger ∧ d = ' ') ∨
  (dangerous c = false ∧ c.toNat ≤ 255 ∧ (wsp c ∨ fieldVChar c ∨ p.safeContext) ∧ d = c)

theorem RecoversOctet.safe (h : RecoversOctet p c d) : dangerous d = false := by
  rcases h with ⟨_,_,rfl⟩ | ⟨ok,_,_,rfl⟩
  · decide +kernel
  · exact ok

/-- Pointwise interpretation with exactly one output per input, in order. -/
inductive Each (r : α → β → Prop) : List α → List β → Prop where
  | nil : Each r [] []
  | cons : r x y → Each r xs ys → Each r (x :: xs) (y :: ys)

/-- All offending octets must be handled before interpretation. No
successful run decodes, combines or drops a non-ASCII byte. -/
def Recovers (p : Recovery) (raw value : String) : Prop :=
  ∃ clean, Each (RecoversOctet p) raw.toList clean ∧ Trimmed (.ofList clean) value

theorem RecoversOctet.opaque (h : RecoversOctet p c d) (hi : 128 ≤ c.toNat) : d = c := by
  rcases h with ⟨bad,_,_⟩ | ⟨_,_,_,rfl⟩
  · simp [dangerous] at bad
    rcases bad with (rfl|rfl)|rfl <;> exfalso <;> revert hi <;> decide +kernel
  · rfl

theorem Recovers.safe (h : Recovers p raw value) (mem : c ∈ value.toList) :
    dangerous c = false := by
  obtain ⟨clean, pairs, mid, ⟨a,e,_,_⟩, b,d,_,_⟩ := h
  have m : c ∈ clean := by
    rw [String.toList_ofList] at e
    rw [e, List.mem_append]
    right
    rw [← List.mem_reverse, d, List.mem_append]
    exact .inr (List.mem_reverse.mpr mem)
  suffices ∀ xs ys, Each (RecoversOctet p) xs ys → c ∈ ys → dangerous c = false from
    this _ _ pairs m
  intro xs ys rel
  induction rel with
  | nil => simp
  | cons head _ ih =>
    intro n
    rcases List.mem_cons.mp n with rfl | t
    · exact head.safe
    · exact ih t

end Http
