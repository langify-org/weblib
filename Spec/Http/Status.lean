import Http.Expect
import Http.References
import Http.Upgrade

/-!
# Status classes and interim responses (RFC 9110, June 2022, §§15–15.2.2)

A wire number can be three digits without being a valid HTTP status.
Keep the number received, the understood semantics and an optional
recovery policy distinct. Heuristic expiration here is eligibility,
subject to method restrictions and the separate cache protocol.
-/
namespace Http.Status

def Wire (s : String) (n : Nat) : Prop := Grammar.Reads (Grammar.decimal 3) s n

def Valid (n : Nat) : Prop := 100 ≤ n ∧ n < 600

inductive Class where
  | informational | successful | redirection | clientError | serverError
  deriving Repr, DecidableEq

def Class.digit : Class → Nat
  | .informational => 1
  | .successful => 2
  | .redirection => 3
  | .clientError => 4
  | .serverError => 5

def Classifies (code : Nat) (kind : Class) : Prop :=
  kind.digit * 100 ≤ code ∧ code < (kind.digit+1) * 100

theorem Classifies.valid (h : Classifies code kind) : Valid code := by
  cases kind <;> simp [Classifies, Class.digit, Valid] at * <;> omega

theorem Classifies.unique (h : Classifies n c) (k : Classifies n d) : c = d := by
  have eq : c.digit = d.digit := by unfold Classifies at *; omega
  cases c <;> cases d <;> simp_all [Class.digit]

/-- Reason text is localizable and may be absent. The same client
vocabulary is used to interpret every phrase for the same code. -/
def Interprets (known : Nat → Bool) (status : Nat × Option String) (use : Nat) : Prop :=
  Valid status.1 ∧
    ((known status.1 ∧ use = status.1) ∨
    (known status.1 = false ∧ ∃ c, Classifies status.1 c ∧ use = c.digit * 100))

def Recovery (code use : Nat) : Prop := ¬Valid code ∧ Classifies use .serverError

/-- Codes with defined response semantics here. Reserved or deprecated
slots are identified separately, not treated as extension assignments. -/
def standard : List Nat :=
  [100,101,200,201,202,203,204,205,206,300,301,302,303,304,307,308,
   400,401,403,404,405,406,407,408,409,410,411,412,413,414,415,416,417,
   421,422,426,500,501,502,503,504,505]

inductive Use where
  | defined | reserved | deprecated | extension
  deriving Repr, DecidableEq

def Designation (n : Nat) : Use → Prop
  | .defined => n ∈ standard
  | .reserved => n ∈ [306,402,418]
  | .deprecated => n = 305
  | .extension => Valid n ∧ n ∉ standard ∧ n ∉ [305,306,402,418]

def Heuristic (code : Nat) : Prop :=
  code ∈ [200,203,204,206,300,301,308,404,405,410,414,501]

def MayEstimate (code : Nat) (extension methodAllowed explicitOverride : Bool) : Prop :=
  FinalStatus code ∧ methodAllowed ∧ explicitOverride = false ∧
    (Heuristic code ∨ (Designation code .extension ∧ extension))

/-- A complete response sequence contains exactly one final response,
last. A prefix from a still-active exchange need not be complete. -/
def Finishes (codes : List Nat) (last : Nat) : Prop :=
  ∃ prior, codes = prior ++ [last] ∧ (∀ c ∈ prior, Interim c) ∧ FinalStatus last

theorem Finishes.only_final (h : Finishes codes last) (m : n ∈ codes)
    (f : FinalStatus n) : n = last := by
  obtain ⟨prior,rfl,ok,_⟩ := h
  rcases List.mem_append.mp m with a|b
  · have := (ok n a).2
    exact False.elim (Nat.not_le_of_lt this f.1)
  · exact List.mem_singleton.mp b

theorem Finishes.unique (x : Finishes codes a) (y : Finishes codes b) : a = b := by
  obtain ⟨_,rfl,_,f⟩ := x
  exact y.only_final (by simp) f

/-- Includes the statuses terminated at the header section. A 205 is
a distinct case with no generated data and ordinary delimitation. -/
def EndsAtHeaders (status : Nat) : Prop := Interim status ∨ status = 204 ∨ status = 304

def Body (method : String) (status : Nat) (content : Option Octets) (trailers : Fields) : Prop :=
  ResponseContent method status content ∧ (EndsAtHeaders status → trailers = [])

namespace InterimResponse

def Producer (client : Version) (status : Nat) : Prop :=
  Interim status → client ≠ ⟨1,0⟩

def Forward (requestedHere : List Nat) (code : Nat) (sent : Bool) : Prop :=
  Interim code → code ∉ requestedHere → sent

def MayIgnore (expected : List Nat) (code : Nat) : Prop :=
  Interim code ∧ code ∉ expected

/-- Recommended treatment of a 100. Ignore the interim result itself
and continue sending if requested and not already finished. -/
def Continue (asked finished discarded sending : Bool) : Prop :=
  discarded ∧ (asked → finished = false → sending)

def Switching (response : Nat) (actual : List Protocol) (field : Option (List Protocol)) : Prop :=
  response = 101 → actual ≠ [] ∧ field = some actual

end InterimResponse
end Http.Status
