import Http.Expect
import HttpLean.Routing

/-! RFC 9110 §10.1.1. Validate proposals at receipt of a request head,
then check the terminal trace independently. -/
namespace Http

def finalStatus (n : Nat) := 200 ≤ n && n < 600

theorem finalStatus_iff : finalStatus n ↔ FinalStatus n := by simp [finalStatus, FinalStatus]

namespace Expect

def parse (role : ListRole) (s : String) := parseList role {} Grammar.expectation s

theorem parse_iff : xs ∈ parse role s ↔ Syntax role s xs := parseList_iff

def isContinue (e : Expectation) := sameName e.name "100-continue" && e.arguments.isNone

theorem isContinue_iff : isContinue e ↔ Continue e := by
  simp [isContinue, Continue, sameName_iff]

def asked (xs : List Expectation) := xs.any isContinue
def unknown (xs : List Expectation) := xs.any (!isContinue ·)

theorem asked_iff : asked xs ↔ Asked xs := by simp [asked, Asked, isContinue_iff]

theorem unknown_iff : unknown xs ↔ Unknown xs := by
  simp [unknown, Unknown, ← isContinue_iff]

def client (content : Bool) (xs : List Expectation) (w : Wait) :=
  if asked xs then content else w == .immediately

theorem client_iff : client c xs w ↔ Client c xs w := by
  by_cases h : Asked xs <;> simp [client, Client, asked_iff, h]

def bounded (w : Wait) := w != .indefinitely

theorem bounded_iff : bounded w ↔ Bounded w := bne_iff_ne

def repeats (xs : List Expectation) (code : Nat) (next : Option (List Expectation)) :=
  code != 417 || !asked xs || next.any (!asked ·)

theorem repeats_iff : repeats xs code next ↔ Repeat xs code next := by
  cases next <;> simp [repeats, Repeat, ← asked_iff] <;> grind

def effective (v : Version) (xs : List Expectation) := !v.before ⟨1,1⟩ && asked xs

theorem effective_iff : effective v xs ↔ Effective v xs := by
  simp [effective, Effective, asked_iff, ← Version.before_iff]

def Head.triggered (h : Head) :=
  h.complete && effective h.version h.expectations && h.indicatesContent

theorem Head.triggered_iff : Head.triggered h ↔ Head.Triggered h := by
  simp [triggered, Triggered, effective_iff, and_assoc]

def Head.omission (h : Head) := !h.indicatesContent || h.someReceived

theorem Head.omission_iff : Head.omission h ↔ Head.Omission h := by
  simp [omission, Omission, or_comm]

def Head.origin (h : Head) (s : OriginStep) : Bool :=
  !h.triggered || match s with
    | .send100 => true
    | .sendFinal n => h.determined == some n && finalStatus n
    | .omit100 => h.omission
    | .waitForContent => false

theorem Head.origin_iff : Head.origin h s ↔ Head.Origin h s := by
  cases s <;> simp [origin, Origin, ← triggered_iff, omission_iff, finalStatus_iff] <;> grind

def Head.proxy (h : Head) (legacy : Bool) (s : ProxyStep) : Bool :=
  !h.triggered || match s with
    | .sendFinal n => h.determined == some n && finalStatus n
    | .forward extra => !extra || legacy
    | .waitForContent => false

theorem Head.proxy_iff : Head.proxy h legacy s ↔ Head.Proxy h legacy s := by
  cases s <;> simp [proxy, Proxy, ← triggered_iff, finalStatus_iff] <;> grind

def completion (previous : List Nat) (processed premature : Bool) (final : Option Nat) :=
  !previous.contains 100 || !processed || premature || final.any finalStatus

theorem completion_iff : completion p done closed f ↔ Completion p done closed f := by
  cases f <;> simp [completion, Completion, finalStatus_iff] <;> grind

def earlyAdvice (code : Nat) (read : Bool) (notice : Option Intent) :=
  !finalStatus code || read || notice.isSome

theorem earlyAdvice_iff : earlyAdvice n r i ↔ EarlyAdvice n r i := by
  simp [earlyAdvice, EarlyAdvice, ← finalStatus_iff]
  grind

end Expect
end Http
