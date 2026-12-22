import Http.Lists

/-! RFC 9110 §§5.5–5.6.6. The generic scanner returns all complete
interpretations. Never accept a prefix or impose priority on alternatives. -/
namespace Http

def isToken (s : String) := !s.isEmpty && s.toList.all tchar

theorem isToken_iff : isToken s ↔ Token s := by simp [isToken, Token]

def isFieldValue (s : String) : Bool :=
  s.toList.all (fun c => fieldVChar c || wsp c) &&
    s.toList.head?.all fieldVChar && s.toList.getLast?.all fieldVChar

theorem isFieldValue_iff : isFieldValue s ↔ FieldValue s := by
  simp [isFieldValue, FieldValue, Option.all_eq_true, and_assoc]

def newFieldValue (s : String) := isFieldValue s && s.toList.all (·.toNat < 128)

theorem newFieldValue_iff : newFieldValue s ↔ NewFieldValue s := by
  simp [newFieldValue, NewFieldValue, isFieldValue_iff]

def Space.check (kind : Space) (s : String) : Bool :=
  s.toList.all wsp && (kind != .required || !s.isEmpty)

theorem Space.check_iff : Space.check kind s ↔ Space.Syntax kind s := by
  cases kind <;> simp [check, Syntax]

def Space.generate (kind : Space) (s : String) : Bool :=
  kind.check s && (kind != .bad || s.isEmpty)

theorem Space.generate_iff : Space.generate kind s ↔ Space.Producer kind s := by
  cases kind <;> simp [generate, Producer, check_iff]

def Space.preferred (kind : Space) (readable overwrite : Bool) (s : String) : Bool :=
  kind.generate s && match kind with
    | .required => s == " "
    | .optional => if readable then s == " " else s.isEmpty || overwrite
    | .bad => s.isEmpty

theorem Space.preferred_iff : Space.preferred kind r o s ↔ Space.Preferred kind r o s := by
  cases kind <;> cases r <;> simp [preferred, Preferred, generate_iff]

def Space.normalize (kind : Space) (s : String) : Option String :=
  if kind.check s then some (if kind == .bad then "" else " ") else none

theorem Space.normalize_iff :
    Space.normalize kind s = some v ↔ Space.Interprets kind s v := by
  unfold normalize Interprets
  split <;> cases kind <;> simp_all only [check_iff, Option.some.injEq] <;> simp_all <;> grind

namespace Grammar

def parse (p : Rule α) (s : String) : List α :=
  Abnf.Source.Form.readings commentBody p s.toList

/-- Exact for any typed rule, including the recursive comment production. -/
theorem parse_iff : x ∈ parse p s ↔ Reads p s x := Abnf.Source.Form.mem_readings

def accepts (p : Rule α) (s : String) : Bool := !(parse p s).isEmpty

theorem accepts_iff : accepts p s ↔ ∃ x, Reads p s x := by
  simp [accepts, ← parse_iff]
  cases parse p s <;> simp

end Grammar

def unquote (s : String) := (Grammar.parse Grammar.quoted s).map Quoted.text

theorem unquote_iff : text ∈ unquote s ↔ Unquotes s text := by
  simp [unquote, Unquotes, Grammar.parse_iff]

def Quoted.preferred (xs : Quoted) : Bool :=
  xs.all fun p => !p.escaped || p.octet == '"' || p.octet == '\\'

theorem Quoted.preferred_iff : Quoted.preferred xs ↔ Quoted.Preferred xs := by
  simp [preferred, Preferred]
  grind

def parseComment (allowed : Bool) (s : String) :=
  if allowed then Grammar.parse Grammar.comment s else []

theorem parseComment_iff : good ∈ parseComment allowed s ↔ Comment allowed s good := by
  cases allowed <;> simp [parseComment, Comment, Grammar.parse_iff]

def parseParameters (s : String) := Grammar.parse Grammar.parameters s

theorem parseParameters_iff : ps ∈ parseParameters s ↔ ReadsParameters s ps :=
  Grammar.parse_iff

def Bounds.check (b : Bounds) (n : Nat) : Bool :=
  b.minimum ≤ n && b.maximum.all (n ≤ ·)

theorem Bounds.check_iff : Bounds.check b n ↔ Bounds.Allows b n := by
  simp [check, Allows, Option.all_eq_true]

def parseList (role : ListRole) (b : Bounds) (element : Grammar.Rule α)
    (s : String) : List (List α) :=
  (Grammar.parse (Grammar.slots element) s).filterMap fun parts =>
    let xs := parts.filterMap id
    if parts.countP Option.isNone ≤ role.budget && b.check xs.length then some xs else none

theorem parseList_iff :
    xs ∈ parseList role b element s ↔ ListOf role b element s xs := by
  simp [parseList, List.mem_filterMap, Grammar.parse_iff, Bounds.check_iff, ListOf, and_assoc]
  grind

end Http
