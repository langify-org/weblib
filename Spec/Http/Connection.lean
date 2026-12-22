import Http.Message

/-!
# Connection options (RFC 9110, June 2022, §§6.2, 7.6–7.6.1)

Separate the received connection, the residual end-to-end fields and
the next sender's own options. A transform can add new local fields
only after applying and stripping those associated with the first hop.
-/
namespace Http

/-- Combine one list-valued header in order. Absent, present empty
and unparseable have three different outcomes. -/
def ListHeader (role : ListRole) (bounds : Bounds) (element : Grammar.Rule α)
    (name : String) (fs : Fields) : Option (List α) → Prop
  | none => Selects name fs []
  | some xs => ∃ raw, Combines (fun _ => true) true " " name fs (.combined raw) ∧
      ListOf role bounds element raw xs

def Names (needle : String) (names : List String) : Prop :=
  ∃ n ∈ names, SameName n needle

namespace Connection

def Options (role : ListRole) (fs : Fields) (out : Option (List String)) :=
  ListHeader role {} Grammar.token "connection" fs out

/-- The caller supplies the version and field definition classifications.
A bare option need not have a corresponding actual field. -/
structure Rules where
  enabled : Bool
  localControl : String → Bool
  endToEnd : String → Bool

def Rules.Producer (r : Rules) (s : Sections) : Prop :=
  ∃ opt, Options .sender s.headers opt ∧
    (opt.isSome → r.enabled) ∧
    (∀ f ∈ s.headers ++ s.trailers, ¬SameName f.name "connection" →
      r.localControl f.name.toLower → Names f.name (opt.getD [])) ∧
    ∀ n ∈ opt.getD [], r.endToEnd n.toLower = false

def Rules.Ignore (r : Rules) (options : List String) (f : Field) : Prop :=
  r.localControl f.name.toLower ∧ ¬Names f.name options

def Reserve (hasField : Bool) (name : String) (registered : List String) : Prop :=
  hasField = false → Names name registered

def conventional :=
  ["proxy-connection","keep-alive","te","transfer-encoding","upgrade"]

/-- These extra fields are advisory removals. A protocol-specific
replacement is a fresh addition, never blind forwarding. -/
def removal (recommendations : Bool) (options : List String) : Proxy :=
  {nominated := "connection" :: options ++ if recommendations then conventional else []}

def Strips (recommendations : Bool) (options : List String) (input output : Sections) : Prop :=
  let p := removal recommendations options
  p.Projects input.headers output.headers ∧ p.Projects input.trailers output.trailers

/-- A non-tunneling intermediary parses first. A tunnel has no HTTP
forwarding operation. Invalid input yields no such projection. -/
def Forwards (budget : Nat) (advice : Bool) (next : Version) (input output : Message) : Prop :=
  ∃ opt, Options (.recipient budget) input.sections.headers opt ∧
    Strips advice (opt.getD []) input.sections output.sections ∧ output.version = next ∧
    output.control = input.control ∧ output.content = input.content

theorem removed {p : Proxy} (h : p.Projects fs gs) (mem : f ∈ gs)
    (nom : n ∈ p.nominated) : ¬SameName n f.name := by
  induction h with
  | nil => simp at mem
  | pass ok _ ih =>
    rcases List.mem_cons.mp mem with rfl | m
    · exact ok.1 n nom
    · exact ih m
  | skip _ _ ih => exact ih mem

theorem Strips.no_leak (h : Strips recs opts input output)
    (mem : f ∈ output.headers ++ output.trailers)
    (named : n = "connection" ∨ n ∈ opts) : ¬SameName n f.name := by
  have nom : n ∈ (removal recs opts).nominated := by simp [removal]; grind
  rcases List.mem_append.mp mem with m | m
  · exact removed h.1 m nom
  · exact removed h.2 m nom

end Connection
end Http
