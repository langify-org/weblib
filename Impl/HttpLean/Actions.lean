import Http.Actions
import HttpLean.Method

/-! RFC 9110 §§6.4.1, 9.3.1–5. Keep conditions on a completed action
separate from advice on how to respond. -/
namespace Http

namespace Retrieval

def unchanged [DecidableEq α] (method : String) (before : α) (accepted : Option α) :=
  !["GET","HEAD","DELETE"].contains method || accepted.all (· == before)

theorem unchanged_iff [DecidableEq α] {x : α} : unchanged m x y ↔ Unchanged m x y := by
  simp [unchanged, Unchanged, Option.all_eq_true]
  grind

def contentAdvice (method : String) (content direct prior : Bool) :=
  !["GET","HEAD","DELETE"].contains method || !content || (direct && prior)

theorem contentAdvice_iff : contentAdvice m c d p ↔ ContentAdvice m c d p := by
  simp [contentAdvice, ContentAdvice]
  grind

def privateAdvice (method : String) (relies : Bool) :=
  !(["GET","HEAD","DELETE"].contains method && relies)

theorem privateAdvice_iff : privateAdvice m r ↔ PrivateAdvice m r := by
  simp [privateAdvice, PrivateAdvice]
  grind

def complete (method : String) (selected : Representation) : Option (Option Octets) :=
  if method == "GET" then some (some selected.data) else checked (method == "HEAD") none

theorem complete_iff : complete m r = some c ↔ Complete m r c := by
  unfold complete
  split <;> simp_all [Complete, checked_iff] <;> grind

def headAdvice (late : String → Bool) (get head : Fields) :=
  (get ++ head).all fun f =>
    let ys := values f.name head
    ys == values f.name get || (late f.name.toLower && ys.isEmpty)

theorem headAdvice_iff : headAdvice late a b ↔ HeadAdvice late a b := by
  simp [headAdvice, HeadAdvice, ← values_iff]
  grind

end Retrieval

namespace Post

def status (n : Nat) := 100 ≤ n && n < 600 && ![206,304,416].contains n

theorem status_iff : status n ↔ Status n := by simp [status, Status, and_assoc]

def creationAdvice (created : List Uri.Components) (status : Nat)
    (location : Option Uri.Components) (report : Option (List Uri.Components)) :=
  created.head?.all fun primary =>
    status == 201 && location == some primary && report.any fun links => created.all links.contains

theorem creationAdvice_iff : creationAdvice xs s l r ↔ CreationAdvice xs s l r := by
  cases xs <;> simp [creationAdvice, CreationAdvice, Option.any_eq_true, and_assoc]

def seeOther (equivalent : List Uri.Components) (alternative : Option (Nat × Uri.Components)) :=
  alternative.all fun (s,u) => s == 303 && equivalent.contains u

theorem seeOther_iff : seeOther xs a ↔ SeeOther xs a := by
  rcases a with _ | ⟨n,u⟩ <;> simp [seeOther, SeeOther, and_comm]
  grind

end Post

namespace Put

def completed (existed : Bool) (status : Nat) :=
  if existed then status == 200 || status == 204 else status == 201

theorem completed_iff : completed existsBefore s ↔ Completed existsBefore s := by
  cases existsBefore <;> simp [completed, Completed]

def constraintAdvice (accepts : Representation → Bool) (verified : Bool)
    (input : Representation) (resolution : Resolution) :=
  verified && match resolution with
    | .consistent => accepts input
    | .transform stored => accepts stored
    | .reconfigure new => new input
    | .error s explains => 400 ≤ s && s < 600 && explains

theorem constraintAdvice_iff : constraintAdvice a v i r ↔ ConstraintAdvice a v i r := by
  cases r <;> simp [constraintAdvice, ConstraintAdvice, and_assoc]

def errorSuggestion (typeConstraint : Bool) (status : Nat) :=
  status == 409 || (status == 415 && typeConstraint)

theorem errorSuggestion_iff : errorSuggestion c s ↔ ErrorSuggestion c s := by
  simp [errorSuggestion, ErrorSuggestion, and_comm]

def storageAdvice (recognized : String → Bool) (stored : Sections) :=
  stored.headers.all (fun f => recognized f.name.toLower) &&
    stored.trailers.all (fun f => recognized f.name.toLower)

theorem storageAdvice_iff : storageAdvice f s ↔ StorageAdvice f s := by
  simp [storageAdvice, StorageAdvice]
  grind

def validators (input : Octets) (saved : Representation) (transformed : Bool)
    (reflects : Representation → Field → Bool) (sent : Fields) :=
  sent.isEmpty || (!transformed && saved.data == input && sent.all (reflects saved))

theorem validators_iff : validators i s t f vs ↔ Validators i s t f vs := by
  cases vs <;> simp [validators, Validators, and_assoc] <;> grind

def targetAdvice (serverSelects : Bool) (method : String) := !serverSelects || method == "POST"

theorem targetAdvice_iff : targetAdvice s m ↔ TargetAdvice s m := by
  cases s <;> simp [targetAdvice, TargetAdvice]

def redirect (different : Bool) (appropriate : Nat → Bool) (status : Nat) :=
  !different || (status / 100 == 3 && appropriate status)

theorem redirect_iff : redirect d a s ↔ Redirect d a s := by
  cases d <;> simp [redirect, Redirect]
  grind

end Put

def Delete.advice : Delete.Outcome → Nat
  | .pending => 202
  | .done => 204
  | .report => 200

theorem Delete.advice_iff : Delete.advice o = n ↔ Delete.Advice o n := by
  cases o <;> simp [advice, Advice, eq_comm]

end Http
