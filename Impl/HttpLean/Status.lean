import Http.Status
import HttpLean.Expect
import HttpLean.Upgrade
import HttpLean.References

/-! RFC 9110 §§15–15.2.2. Response class, processing number, heuristic
eligibility and recognition of complete status sequences. -/
namespace Http.Status

def parse (s : String) := Grammar.parse (Grammar.decimal 3) s

theorem parse_iff : n ∈ parse s ↔ Wire s n := Grammar.parse_iff

def valid (n : Nat) := 100 ≤ n && n < 600

theorem valid_iff : valid n ↔ Valid n := by simp [valid, Valid]

def classify (n : Nat) : Option Class :=
  let d := n / 100
  if d == 1 then some .informational
  else if d == 2 then some .successful
  else if d == 3 then some .redirection
  else if d == 4 then some .clientError
  else if d == 5 then some .serverError
  else none

theorem classify_iff : classify n = some c ↔ Classifies n c := by
  unfold classify
  dsimp only
  simp only [beq_iff_eq]
  repeat' split
  all_goals cases c <;> simp [Classifies, Class.digit] <;> omega

def interpret (known : Nat → Bool) (status : Nat × Option String) :=
  checked (valid status.1) (if known status.1 then status.1 else status.1 / 100 * 100)

private theorem defaultClass (v : Valid n) :
    (∃ c, Classifies n c ∧ x = c.digit * 100) ↔ x = n / 100 * 100 := by
  constructor
  · rintro ⟨c,h,rfl⟩
    unfold Classifies at h
    omega
  · intro eq
    have h := v
    unfold Valid at h
    have ex : ∃ c : Class, c.digit = n / 100 := by
      have : n / 100 = 1 ∨ n / 100 = 2 ∨ n / 100 = 3 ∨ n / 100 = 4 ∨ n / 100 = 5 := by omega
      rcases this with h|h|h|h|h <;> rw [h]
      · exact ⟨.informational,rfl⟩
      · exact ⟨.successful,rfl⟩
      · exact ⟨.redirection,rfl⟩
      · exact ⟨.clientError,rfl⟩
      · exact ⟨.serverError,rfl⟩
    obtain ⟨c,d⟩ := ex
    exact ⟨c,by unfold Classifies; omega,by omega⟩

theorem interpret_iff : interpret k s = some n ↔ Interprets k s n := by
  rw [interpret, checked_iff, valid_iff, Interprets]
  refine and_congr_right fun h => ?_
  rw [defaultClass h]
  cases k s.1 <;> simp [eq_comm]

theorem interpret_reason (k : Nat → Bool) (n : Nat) (a b : Option String) :
    interpret k (n,a) = interpret k (n,b) := rfl

def recovery (n use : Nat) := !valid n && classify use == some .serverError

theorem recovery_iff : recovery n u ↔ Recovery n u := by
  simp [recovery, Recovery, ← valid_iff, classify_iff]

def designation (n : Nat) : Option Use :=
  if standard.contains n then some .defined
  else if [306,402,418].contains n then some .reserved
  else if n == 305 then some .deprecated
  else checked (valid n) .extension

theorem designation_iff : designation n = some u ↔ Designation n u := by
  have free : ∀ k ∈ [305,306,402,418], k ∉ standard := by decide +kernel
  by_cases h : n ∈ standard
  · have other : n ∉ [305,306,402,418] := fun m => free n m h
    cases u <;> simp [designation, Designation, h] <;> simp at other <;> grind
  · cases u <;> simp [designation, Designation, h, checked, ← valid_iff] <;> grind

def heuristic (code : Nat) :=
  [200,203,204,206,300,301,308,404,405,410,414,501].contains code

theorem heuristic_iff : heuristic n ↔ Heuristic n := by simp [heuristic, Heuristic]

def mayEstimate (n : Nat) (extension allowed override : Bool) :=
  finalStatus n && allowed && !override &&
  (heuristic n || (designation n == some .extension && extension))

theorem mayEstimate_iff : mayEstimate n e a o ↔ MayEstimate n e a o := by
  simp [mayEstimate, MayEstimate, heuristic_iff, designation_iff, finalStatus_iff, and_assoc]

def finish (codes : List Nat) : Option Nat :=
  match codes.reverse with
  | [] => none
  | code :: prior => checked (finalStatus code && prior.all interim) code

theorem finish_iff : finish codes = some last ↔ Finishes codes last := by
  have rev (xs : List Nat) : codes = xs ++ [last] ↔ codes.reverse = last :: xs.reverse := by
    rw [← List.reverse_inj (xs := codes)]
    simp
  simp only [finish, Finishes, rev]
  cases h : codes.reverse with
  | nil => simp
  | cons n xs =>
    have eq (ys : List Nat) : xs = ys.reverse ↔ xs.reverse = ys := by
      rw [← List.reverse_inj (xs := xs)]
      simp
    simp [checked_iff, finalStatus_iff, interim_iff, eq]
    grind

def endsAtHeaders (n : Nat) := interim n || n == 204 || n == 304

theorem endsAtHeaders_iff : endsAtHeaders n ↔ EndsAtHeaders n := by
  simp [endsAtHeaders, EndsAtHeaders, interim_iff, or_assoc]

def body (m : String) (n : Nat) (content : Option Octets) (ts : Fields) :=
  responseContent m n content && (!endsAtHeaders n || ts.isEmpty)

theorem body_iff : body m n c ts ↔ Body m n c ts := by
  simp [body, Body, responseContent_iff, ← endsAtHeaders_iff]
  grind

namespace InterimResponse

def producer (client : Version) (code : Nat) := !interim code || client != ⟨1,0⟩

theorem producer_iff : producer v n ↔ Producer v n := by
  simp [producer, Producer, ← interim_iff]
  grind

def forward (requested : List Nat) (n : Nat) (sent : Bool) :=
  !interim n || requested.contains n || sent

theorem forward_iff : forward r n s ↔ Forward r n s := by
  simp [forward, Forward, ← interim_iff]
  grind

def mayIgnore (expected : List Nat) (n : Nat) := interim n && !expected.contains n

theorem mayIgnore_iff : mayIgnore e n ↔ MayIgnore e n := by
  simp [mayIgnore, MayIgnore, interim_iff]

def keepSending (asked finished discarded sending : Bool) :=
  discarded && (!asked || finished || sending)

theorem keepSending_iff : keepSending a f d s ↔ Continue a f d s := by
  simp [keepSending, Continue]
  grind

def switching (response : Nat) (actual : List Protocol) (field : Option (List Protocol)) :=
  response != 101 || (!actual.isEmpty && field == some actual)

theorem switching_iff : switching n a f ↔ Switching n a f := by
  simp [switching, Switching]
  grind

end InterimResponse
end Http.Status
