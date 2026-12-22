import Http.Value
import Http.Span

/-!
# Whole values and delimited tokens
RFC 9110 §§5.1, 5.5–5.6.3. Test the alphabet and endpoints without
enumerating partitions of field-content.
-/

namespace Http

def isToken (s : Octets) : Bool := !s.isEmpty && s.all tchar

theorem isToken_iff : isToken s ↔ Token s := by simp [isToken, Token]

def isFieldValue (s : Octets) : Bool :=
  s.head?.all fieldVChar && s.all fieldOctet && s.getLast?.all fieldVChar

theorem isFieldValue_iff : isFieldValue s ↔ FieldValue s := by
  simp [isFieldValue, FieldValue, Option.all_eq_true, and_assoc, and_left_comm]

def Space.check (k : Space) (s : Octets) : Bool :=
  s.all wsp && (k != .required || !s.isEmpty)

theorem Space.check_iff {k : Space} : k.check s ↔ k.Reads s := by
  cases k <;> simp [check, Reads, RWS, OWS, and_comm]

def Space.normalize (k : Space) (s : Octets) : Option Octets :=
  if k.check s then some (if k = .bad then [] else [32]) else none

theorem Space.normalize_iff {k : Space} : k.normalize s = some t ↔ k.Interprets s t := by
  unfold normalize Interprets
  rw [← check_iff]
  split <;> simp_all [eq_comm (a := t)]

/-- A maximal token with its unconsumed suffix. No implicit OWS. -/
def scanToken (s : Octets) : Option (Octets × Octets) :=
  let t := s.takeWhile tchar
  if t.isEmpty then none else some (t, s.dropWhile tchar)

theorem scanToken_iff : scanToken s = some (t, rest) ↔
    Token t ∧ Stops tchar rest ∧ s = t ++ rest := by
  constructor
  · intro h
    unfold scanToken at h
    dsimp only at h
    split at h
    · contradiction
    · rename_i ne
      cases h
      exact ⟨⟨by simpa using ne, List.all_eq_true.mp List.all_takeWhile⟩,
        .drop _ _, List.takeWhile_append_dropWhile.symm⟩
  · rintro ⟨ok, stop, rfl⟩
    obtain ⟨take, drop⟩ := ok.split stop
    simp [scanToken, take, drop, ok.1]

/-- Require a particular delimiter immediately after the token. -/
def tokenBefore (d : UInt8) (s : Octets) : Option (Octets × Octets) := do
  let (name, b :: tail) ← scanToken s | none
  if b = d then some (name, tail) else none

theorem tokenBefore_iff (h : tchar d = false) :
    tokenBefore d s = some (t, rest) ↔ Token t ∧ s = t ++ d :: rest := by
  simp [tokenBefore, Option.bind_eq_some_iff, scanToken_iff]
  constructor
  · rintro ⟨a, _ | ⟨b, bs⟩, ⟨ht, _, rfl⟩, eq⟩
    · contradiction
    · simp at eq
      obtain ⟨rfl, rfl, rfl⟩ := eq
      exact ⟨ht, rfl⟩
  · rintro ⟨ht, rfl⟩
    exact ⟨t, d :: rest, ⟨ht, .cons h, rfl⟩, by simp⟩

end Http
