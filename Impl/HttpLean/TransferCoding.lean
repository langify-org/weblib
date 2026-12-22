import Http.TransferCoding
import HttpLean.Quality
import HttpLean.Connection
import HttpLean.Recovery

/-! RFC 9110 §10.1.4. Remove BWS, decode parameter values, then
disambiguate TE capability advertisements. -/
namespace Http

def TransferParameter.interpret (p : TransferParameter) :=
  checked (Space.check .bad p.before && Space.check .bad p.after) (p.name.toLower,p.value.text)

theorem TransferParameter.interpret_iff :
    TransferParameter.interpret p = some x ↔ TransferParameter.Interprets p x := by
  simp [interpret, Interprets, checked_iff, Space.check_iff, Space.Interprets]
  grind

def TransferCoding.interpret (c : TransferCoding) : Option TransferCoding.Value :=
  (c.parameters.mapM TransferParameter.interpret).map (fun ps => ⟨c.name.toLower,ps⟩)

theorem TransferCoding.interpret_iff :
    TransferCoding.interpret c = some v ↔ TransferCoding.Interprets c v := by
  cases v
  simp [interpret, Interprets, Option.map_eq_some_iff, mapM_iff TransferParameter.interpret_iff]
  grind

def TransferCoding.producer (c : TransferCoding) : Bool :=
  c.parameters.all fun p => p.before.isEmpty && p.after.isEmpty

theorem TransferCoding.producer_iff : TransferCoding.producer c ↔ TransferCoding.Producer c := by
  simp [producer, Producer]

namespace TE

def parse (role : ListRole) (s : String) := parseList role {} Grammar.teMember s

theorem parse_iff : xs ∈ parse role s ↔ Syntax role s xs := parseList_iff

def Member.interpret : Member → Option Capability
  | .trailers => some .trailers
  | .coding c w => do
    let v ← c.interpret
    let q ← match w with
      | some raw => raw.read
      | none => some (1000 : Quality)
    checked (v.name != "trailers" && !v.parameters.any (fun p => p.1 == "q")) (.accepts v q)

theorem Member.interpret_iff :
    Member.interpret m = some y ↔ Member.Interprets m y := by
  cases m with
  | trailers => cases y <;> simp [interpret, Interprets]
  | coding c w =>
    cases y <;> cases w <;>
      simp [interpret, Interprets, Option.bind_eq_some_iff, checked_iff,
        TransferCoding.interpret_iff, Quality.Wire.read_iff] <;> grind

def read (role : ListRole) (s : String) :=
  (parse role s).filterMap (fun xs => xs.mapM Member.interpret)

theorem read_iff : cs ∈ read role s ↔ Reads role s cs := by
  simp [read, Reads, parse_iff, mapM_iff Member.interpret_iff]

def producer (options : List String) (xs : List Member) :=
  names "te" options && xs.all fun
    | .trailers => true
    | .coding c _ => c.producer

theorem producer_iff : producer opts xs ↔ Producer opts xs := by
  simp [producer, Producer, names_iff, ← TransferCoding.producer_iff]
  intro _
  exact ⟨fun h c w m => h (.coding c w) m, fun h => fun
    | .trailers,_ => rfl
    | .coding c w,m => h c w m⟩

def retains (caps : List Capability) := caps.contains .trailers

theorem retains_iff : retains caps ↔ Retains caps := by simp [retains, Retains]

end TE
end Http
