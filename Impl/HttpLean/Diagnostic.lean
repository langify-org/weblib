import Http.Diagnostic
import HttpLean.Tunnel

/-! RFC 9110 §§7.6.2, 9.3.6–8 and 10.2.1. Diagnose the current
hop, leaving serialization of the report to the transport. -/
namespace Http
namespace Allow

def parse (role : ListRole) (raw : String) := parseList role {} Grammar.token raw

theorem parse_iff : ms ∈ parse r s ↔ Syntax r s ms := parseList_iff

def advertises (now : List String) (fs : Fields) :=
  match combine (fun _ => true) true " " "allow" fs with
  | some (.combined raw) => (parse .sender raw).any fun sent =>
    sent.all now.contains && now.all sent.contains
  | _ => false

theorem advertises_iff : advertises now fs ↔ Advertises now fs := by
  simp only [advertises, Advertises, ← combine_iff]
  rcases combine (fun _ => true) true " " "allow" fs with _ | ⟨_|raw|vs|vs⟩ <;> simp [parse_iff]
  grind

def response (now : List String) (status : Nat) (fs : Fields) :=
  (status != 405 && (values "allow" fs).isEmpty) || advertises now fs

theorem response_iff : response now s fs ↔ Response now s fs := by
  simp [response, Response, advertises_iff, ← values_iff]

def forwards (received sent : Fields) := values "allow" received == values "allow" sent

theorem forwards_iff : forwards a b ↔ Forwards a b := by
  simp [forwards, Forwards, ← values_iff]
  exact ⟨fun h vs => by rw [h], fun h => (h _).mpr rfl⟩

end Allow

namespace MaxForwards

def parse (s : String) := Abnf.Decimal.parse s

theorem parse_iff : parse s = some n ↔ Syntax s n := Abnf.Decimal.parse_iff

def advance (method : String) (limit : Nat) (input : Option Nat) : Step :=
  if ["OPTIONS","TRACE"].contains method then
    match input with
    | none => .pass none
    | some 0 => .respond
    | some (n+1) => .pass (some (min n limit))
  else .pass input

theorem advance_iff : advance m limit i = out ↔ Advances m limit i out := by
  rcases i with _ | ⟨_|n⟩ <;> simp [advance, Advances] <;> grind

end MaxForwards

def optionsTarget : RequestTarget → Option OptionsScope
  | .server => some .server
  | .ordinary u => checked (RequestTarget.allowed "OPTIONS" (.ordinary u)) (.resource u)
  | .tunnel _ => none

theorem optionsTarget_iff : optionsTarget t = some x ↔ OptionsTarget t x := by
  cases t <;> cases x <;> simp [optionsTarget, OptionsTarget, checked_iff, RequestTarget.allowed_iff,
    and_comm]

def optionsAdvice (applicable : List String) (fs : Fields) :=
  applicable.all fun name => fs.any (fun f => sameName name f.name)

theorem optionsAdvice_iff : optionsAdvice names fs ↔ OptionsAdvice names fs := by
  simp [optionsAdvice, OptionsAdvice, sameName_iff]

def requestContent (method : String) (data : Option Octets) (intended : Option MediaType)
    (r : ParameterRules) (fs : Fields) :=
  (!["CONNECT","TRACE"].contains method || data.isNone) &&
    (method != "OPTIONS" || data.isNone || (intended.isSome && sendsType r true intended fs))

theorem requestContent_iff : requestContent m d t r fs ↔ RequestContent m d t r fs := by
  cases d <;> simp [requestContent, RequestContent, sendsType_iff] <;> grind

namespace Trace

def final (origin : Bool) (n : Option Nat) := origin || n == some 0

theorem final_iff : final o n ↔ Final o n := by simp [final, Final]

def producer (sensitive : Field → Bool) (m : Message) :=
  m.content.isNone && !(m.sections.headers ++ m.sections.trailers).any sensitive

theorem producer_iff : producer s m ↔ Producer s m := by
  simp [producer, Producer]
  grind

def reflect (likely : Field → Bool) (m : Message) : Nat × Message :=
  let keep := fun f => !likely f
  (200,{m with sections := ⟨m.sections.headers.filter keep,m.sections.trailers.filter keep⟩})

theorem reflect_iff : reflect likely i = (s,o) ↔ Reflects likely i s o := by
  obtain ⟨_,_,⟨_,_⟩,_⟩ := o
  simp [reflect, Reflects, eq_comm]
  grind

end Trace
end Http
