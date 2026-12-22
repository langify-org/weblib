import Http.Via
import HttpLean.Connection

/-! RFC 9110 §§7.6.3, 7.8. Via processing at one forwarding hop. -/
namespace Http

def Protocol.matchesName (p q : Protocol) :=
  sameName p.name q.name && p.version == q.version

theorem Protocol.matchesName_iff : Protocol.matchesName p q ↔ Protocol.Matches p q := by
  simp [matchesName, Matches, sameName_iff]

namespace Via

def parse (role : ListRole) (s : String) := parseList role {} Grammar.via s

theorem parse_iff : xs ∈ parse role s ↔ Syntax role s xs := parseList_iff

def records (h : Hop) (v : Via) :=
  v.received.protocol.matchesName h.upstream &&
    (v.byName == h.real || (h.sensitive && h.alias == some v.byName)) &&
    (v.port.isNone || v.port == h.port)

theorem records_iff : records h v ↔ Records h v := by
  simp [records, Records, Protocol.matchesName_iff, and_assoc]

def portMeaning (fallback : Option Nat) (infer : Bool) : Option String → Option (Option Nat)
  | none => some (if infer then fallback else none)
  | some s => if s.isEmpty then some none else (Abnf.Decimal.parse s).map some

theorem portMeaning_iff : portMeaning f i p = some n ↔ PortMeaning f i p n := by
  cases p with
  | none => simp [portMeaning, PortMeaning, eq_comm]
  | some s =>
    by_cases h : s = ""
    · subst s
      simp [portMeaning, PortMeaning, Abnf.Decimal.Represents]
      exact eq_comm
    · simp [portMeaning, PortMeaning, h, Option.map_eq_some_iff, Abnf.Decimal.parse_iff]
      grind

def push (agent : Agent) (hop : Hop) (history : List Via) : Option Via → Option (List Via)
  | none => checked (agent == .gatewayResponse) history
  | some v => checked (records hop v) (history ++ [v])

theorem push_iff : push a hop history added = some out ↔ Appends a hop history added out := by
  cases added <;> simp [push, checked_iff, Appends, records_iff] <;> grind

def removesComment (v w : Via) := w == v || w == {v with comment := none}

theorem removesComment_iff : removesComment v w ↔ RemovesComment v w := by
  simp [removesComment, RemovesComment]

def protect (enabled : Bool) (alias : String → Option String) (v : Via) :=
  if enabled then v
  else match alias v.byName with
    | none => v
    | some n => {v with byName := n, port := none}

theorem protect_iff : protect b a v = w ↔ Protects b a v w := by
  cases b <;> cases h : a v.byName <;> simp [protect, Protects, h, eq_comm]

def Selection.collapse (s : Selection) (r : Via) : Option (List Via) :=
  checked (r.received == s.first.value.received && s.rest.any Prod.snd &&
      s.rest.all fun (e,sel) => !sel || e.value.received == s.first.value.received)
    (s.prior ++ r :: ((s.rest.filter (fun x => !x.2)).map (·.1.value)))

private theorem retain (xs : List (Entry × Bool)) :
    (xs.filter (fun x => !x.2)).map (·.1.value) =
    xs.filterMap (fun (e,selected) => if selected then none else some e.value) := by
  induction xs with
  | nil => rfl
  | cons p _ ih => rcases p with ⟨e,_|_⟩ <;> simp [ih]

theorem Selection.collapse_iff : Selection.collapse s r = some out ↔ s.Collapses r out := by
  simp [collapse, Collapses, checked_iff, retain, List.any_eq_true, List.all_eq_true,
    Compatible]
  grind

def Selection.advised (s : Selection) :=
  s.rest.all fun (e,sel) =>
    !sel || (e.organization == s.first.organization && e.pseudonym && s.first.pseudonym)

theorem Selection.advised_iff : Selection.advised s ↔ s.Advised := by
  simp [advised, Advised, Recommended]
  grind

end Via
end Http
