import Http.Connection
import HttpLean.Message

/-! RFC 9110 §§6.2, 7.6–7.6.1. Resolve a list header and project the
two sections before generating fresh options for the next connection. -/
namespace Http

def listHeader (role : ListRole) (bounds : Bounds) (element : Grammar.Rule α)
    (name : String) (fs : Fields) : List (Option (List α)) :=
  let missing := if (values name fs).isEmpty then [none] else []
  missing ++ match combine (fun _ => true) true " " name fs with
    | some (.combined raw) => (parseList role bounds element raw).map some
    | _ => []

theorem listHeader_iff :
    out ∈ listHeader role b e n fs ↔ ListHeader role b e n fs out := by
  cases out <;> simp only [listHeader, ListHeader, ← combine_iff, ← values_iff]
  all_goals rcases combine (fun _ => true) true " " n fs with _ | ⟨_|raw|vs|vs⟩ <;>
    split <;> simp_all [parseList_iff]

def names (needle : String) (ns : List String) := ns.any (fun n => sameName n needle)

theorem names_iff : names n ns ↔ Names n ns := by simp [names, Names, sameName_iff]

namespace Connection

def options (role : ListRole) (fs : Fields) :=
  listHeader role {} Grammar.token "connection" fs

theorem options_iff : out ∈ options r fs ↔ Options r fs out := listHeader_iff

def Rules.producer (r : Rules) (s : Sections) :=
  (options .sender s.headers).any fun opt =>
    (opt.isNone || r.enabled) &&
      (s.headers ++ s.trailers).all (fun f =>
        sameName f.name "connection" || !r.localControl f.name.toLower || names f.name (opt.getD [])) &&
      !(opt.getD []).any (fun n => r.endToEnd n.toLower)

theorem Rules.producer_iff : Rules.producer r s ↔ Rules.Producer r s := by
  simp only [producer, Producer, List.any_eq_true, options_iff]
  apply exists_congr
  intro opt
  cases opt <;> simp [sameName_iff, ← names_iff]
  all_goals grind

def Rules.ignore (r : Rules) (options : List String) (f : Field) :=
  r.localControl f.name.toLower && !names f.name options

theorem Rules.ignore_iff : Rules.ignore r opts f ↔ Rules.Ignore r opts f := by
  simp [ignore, Ignore, ← names_iff]

def reserve (hasField : Bool) (name : String) (registered : List String) :=
  hasField || names name registered

theorem reserve_iff : reserve h n reg ↔ Reserve h n reg := by
  cases h <;> simp [reserve, Reserve, names_iff]

def strip (advice : Bool) (opts : List String) (s : Sections) : Sections :=
  let p := removal advice opts
  ⟨p.forward s.headers,p.forward s.trailers⟩

theorem strip_iff : strip advice opts s = out ↔ Strips advice opts s out := by
  cases out
  simp [strip, Strips, Proxy.forward_iff]

def forward (budget : Nat) (advice : Bool) (next : Version) (m : Message) : List Message :=
  (options (.recipient budget) m.sections.headers).map fun opt =>
    {m with version := next, sections := strip advice (opt.getD []) m.sections}

theorem forward_iff : out ∈ forward budget advice next m ↔ Forwards budget advice next m out := by
  cases out
  simp only [forward, Forwards, List.mem_map, options_iff, Message.mk.injEq, strip_iff]
  apply exists_congr
  intro opt
  simp only [← strip_iff]
  grind

end Connection
end Http
