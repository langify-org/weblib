import Http.Trailers
import HttpLean.Message

/-! RFC 9110 §§6.5–6.6.2, 10.1.4. Validate senders and process
trailer lines in order under a field-specific recipient policy. -/
namespace Http
namespace TrailerRules

def defined (r : TrailerRules) (n : String) := !r.repeated n.toLower || canCombine r.lists n

theorem defined_iff : defined r n ↔ Defined r n := by
  simp [defined, Defined]
  grind

def allowed (r : TrailerRules) (n : String) :=
  r.understands n.toLower && r.permitted n.toLower && !r.early n.toLower

theorem allowed_iff : allowed r n ↔ Allowed r n := by simp [allowed, Allowed, and_assoc]

def producer (r : TrailerRules) (supported framed : Bool) (ts : Option Fields) :=
  ts.all fun fs =>
    supported && framed && fs.all fun f =>
      r.allowed f.name && r.defined f.name && f.check &&
      ((values f.name fs).length ≤ 1 || r.repeated f.name.toLower)

theorem producer_iff : producer r s e ts ↔ Producer r s e ts := by
  simp [producer, Producer, Option.all_eq_true, allowed_iff, defined_iff, Field.check_iff,
    ← values_iff, and_assoc]
  grind

def preferred (r : TrailerRules) (ts : Fields) := !ts.any (fun f => r.essential f.name.toLower)

theorem preferred_iff : preferred r ts ↔ Preferred r ts := by simp [preferred, Preferred]

def applyLine (r : TrailerRules) (s : Sections) (f : Field) : Action → Option Sections
  | .discard => some s
  | .retain => some {s with trailers := s.trailers ++ [f]}
  | .merge => do
    let combine ← r.merge f.name.toLower
    checked (r.allowed f.name) {s with headers := combine s.headers f}

theorem applyLine_iff : applyLine r s f a = some out ↔ Applies r s f a out := by
  constructor
  · cases a
    · intro eq; cases eq; exact .discard
    · intro eq; cases eq; exact .retain
    · simp only [applyLine, bind, Option.bind_eq_some_iff, checked_iff, allowed_iff]
      rintro ⟨_,defn,ok,rfl⟩
      exact .merge ok defn
  · intro h
    cases h with
    | discard | retain => rfl
    | merge ok defn => simp [applyLine,defn,checked_iff,allowed_iff,ok]

def process (r : TrailerRules) (choose : Field → Action) (s : Sections) (ts : Fields) :=
  ts.foldlM (fun a f => r.applyLine a f (choose f)) s

theorem process_iff : process r choose s ts = some out ↔ Processes r choose s ts out := by
  induction ts generalizing s with
  | nil =>
    constructor
    · intro eq; cases eq; exact .nil
    · intro h; cases h; rfl
  | cons f fs ih =>
    change (r.applyLine s f (choose f) >>= fun a => process r choose a fs) = some out ↔ _
    simp only [bind, Option.bind_eq_some_iff]
    simp only [applyLine_iff, ih]
    constructor
    · rintro ⟨a,h,p⟩
      exact .cons h p
    · intro h; cases h with | cons one rest => exact ⟨_,one,rest⟩

end TrailerRules

def trailerNames (role : ListRole) (raw : String) := parseList role {} Grammar.token raw

theorem trailerNames_iff : ns ∈ trailerNames role raw ↔ TrailerNames role raw ns := parseList_iff

def advertises (fs : Fields) (planned : List String) :=
  planned.isEmpty ||
    match combine (fun _ => true) true " " "trailer" fs with
    | some (.combined raw) =>
      (parseList .sender {} Grammar.token raw).any fun names =>
        planned.all fun n => names.any (fun k => sameName k n)
    | _ => false

theorem advertises_iff : advertises fs planned ↔ Advertises fs planned := by
  simp only [advertises, Advertises, ← combine_iff]
  cases planned with
  | nil => simp
  | cons x xs =>
    rcases combine (fun _ => true) true " " "trailer" fs with _ | ⟨_|raw|vs|vs⟩ <;>
      simp [parseList_iff, sameName_iff]

def acceptsTrailers (advertised here : Bool) (downstream : List Bool) :=
  !advertised || (here && downstream.all id)

theorem acceptsTrailers_iff : acceptsTrailers a h ds ↔ AcceptsTrailers a h ds := by
  cases a <;> simp [acceptsTrailers, AcceptsTrailers]

end Http
