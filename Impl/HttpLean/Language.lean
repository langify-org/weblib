import Http.Language
import HttpLean.Date

/-! RFC 9110 §§8.5–8.5.1. Validate individual tags before using
the sequence to describe the intended audience. -/
namespace Http.Language

def tag (text : String) :=
  (Grammar.parse Grammar.languageTag text).contains () || irregular.contains text.toLower

theorem tag_iff : tag s ↔ Tag s := by simp [tag, Tag, Grammar.parse_iff]

def same (a b : String) := tag a && tag b && a.toLower == b.toLower

theorem same_iff : same a b ↔ Same a b := by simp [same, Same, tag_iff, and_assoc]

def parse (role : ListRole) (raw : String) :=
  (parseList role {} Grammar.token raw).filter fun names => names.all tag

theorem parse_iff : xs ∈ parse r s ↔ Syntax r s xs := by
  simp [parse, Syntax, parseList_iff, tag_iff]

def audience (role : ListRole) (fs : Fields) :=
  let missing := if (values "content-language" fs).isEmpty then [Audience.all] else []
  missing ++ match combine (fun _ => true) true " " "content-language" fs with
    | some (.combined raw) => (parse role raw).map Audience.named
    | _ => []

theorem audience_iff : a ∈ audience role fs ↔ Describes role fs a := by
  cases a <;> simp only [audience, Describes, ← combine_iff, ← values_iff]
  all_goals rcases combine (fun _ => true) true " " "content-language" fs with _ | ⟨_|raw|vs|vs⟩ <;>
    split <;> simp_all [parse_iff]

end Http.Language
