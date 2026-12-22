import Http.Representation
import HttpLean.Length
import HttpLean.Media

/-! RFC 9110 §§3.2, 8.1–2, 8.4. Retain equally preferred candidates.
Use the supplied media transform once, followed by the coding stack. -/
namespace Http
namespace Representation

def select (rank : Representation → Option Nat) (available : List Representation) :=
  available.filter fun x =>
    (rank x).any fun n => available.all fun y => (rank y).all (· ≤ n)

theorem select_iff : r ∈ select f rs ↔ Selected f rs r := by
  simp [select, Selected, Option.any_eq_true, Option.all_eq_true]

def metadataSource (method : String) (response : Bool) (content : Option Octets)
    (selected : Octets) : Option Source :=
  if response && method == "HEAD" then checked content.isNone (.forHead selected)
  else some (content.elim (.referenced selected) .enclosed)

theorem metadataSource_iff : metadataSource m r c s = some x ↔ Metadata m r c s x := by
  cases x <;> cases c <;> unfold metadataSource <;> split <;>
    simp_all [Metadata, checked_iff] <;> grind

end Representation

namespace Coding

def parse (role : ListRole) (raw : String) := parseList role {} Grammar.token raw

theorem parse_iff : xs ∈ parse role s ↔ Syntax role s xs := parseList_iff

def same (a b : String) := a.toLower == b.toLower

theorem same_iff : same a b ↔ Same a b := by simp [same, Same]

theorem folded_iff : xs.map String.toLower = ys.map String.toLower ↔ Each Same xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨fun _ => .nil, fun _ => rfl⟩
    | cons => exact ⟨by simp, fun h => by cases h⟩
  | cons a xs ih =>
    cases ys with
    | nil => exact ⟨by simp, fun h => by cases h⟩
    | cons b ys =>
      simp only [List.map_cons, List.cons.injEq, ih]
      constructor
      · exact fun h => .cons h.1 h.2
      · intro h; cases h with | cons one rest => exact ⟨one,rest⟩

def declares (applied : List String) (fs : Fields) :=
  (applied.isEmpty && (values "content-encoding" fs).isEmpty) ||
    match combine (fun _ => true) true " " "content-encoding" fs with
    | some (.combined raw) =>
      (parse .sender raw).any (fun xs => applied.map String.toLower == xs.map String.toLower)
    | _ => false

theorem declares_iff : declares cs fs ↔ Declares cs fs := by
  simp only [declares, Declares, ← combine_iff, ← values_iff]
  rcases combine (fun _ => true) true " " "content-encoding" fs with _ | ⟨_|raw|vs|vs⟩ <;>
    simp [parse_iff, folded_iff]

def preferred (registered : String → Bool) (names : List String) :=
  names.all fun n => registered n.toLower && !same n "identity"

theorem preferred_iff : preferred r cs ↔ Preferred r cs := by
  simp [preferred, Preferred, ← same_iff]

def unsupported (accept : String → Bool) (names : List String) :=
  names.any fun n => !accept n.toLower

theorem unsupported_iff : unsupported a cs ↔ Unsupported a cs := by
  simp [unsupported, Unsupported]

def codingRejection (accept : String → Bool) (names : List String) (status : Option Nat) :=
  status.isNone || (status == some 415 && unsupported accept names)

theorem codingRejection_iff : codingRejection a cs s ↔ CodingRejection a cs s := by
  simp [codingRejection, CodingRejection, unsupported_iff, and_comm]

def recognize (aliases : Bool) (name : String) : Kind :=
  if same name "compress" || (aliases && same name "x-compress") then .compress
  else if same name "deflate" then .deflate
  else if same name "gzip" || (aliases && same name "x-gzip") then .gzip
  else .extension name.toLower

theorem recognize_iff : recognize a name = k ↔ Recognizes a name k := by
  simp [recognize, Recognizes, same_iff]
  repeat' split
  all_goals simp_all [eq_comm]

def conforms (k : Kind) (format : Format) := format == match k with
  | .compress => .adaptiveLzw
  | .deflate => .deflate true
  | .gzip => .gzip true
  | .extension n => .extension n

theorem conforms_iff : conforms k f ↔ Conforms k f := by cases k <;> simp [conforms, Conforms]

def applyAll (step : Transform) (cs : List Kind) (bytes : Octets) :=
  cs.foldlM (fun x c => step c x) bytes

theorem applyAll_iff : applyAll step cs x = some y ↔ Applies step cs x y := by
  induction cs generalizing x with
  | nil =>
    constructor
    · intro h; cases h; exact .nil
    · intro h; cases h; rfl
  | cons c cs ih =>
    change (step c x).bind (applyAll step cs) = some y ↔ _
    simp only [Option.bind_eq_some_iff, ih]
    constructor
    · rintro ⟨_,p,q⟩
      exact .cons p q
    · intro h; cases h with | cons p q => exact ⟨_,p,q⟩

def encode (media : MediaType → α → Option Octets) (step : Transform)
    (m : MediaType) (cs : List Kind) (data : α) :=
  (media m data).bind (applyAll step cs)

theorem encode_iff : encode media step m cs x = some y ↔ Encodes media step m cs x y := by
  simp [encode, Encodes, Option.bind_eq_some_iff, applyAll_iff]

def decode (step : Transform) (cs : List Kind) := applyAll step cs.reverse

theorem decode_iff : decode step cs y = some x ↔ Decodes step cs y x := applyAll_iff

theorem roundtrip {enc dec : Transform} (lossless : Lossless enc dec)
    (ok : applyAll enc cs x = some y) : decode dec cs y = some x :=
  decode_iff.mpr ((applyAll_iff.mp ok).inverse lossless)

end Coding
end Http
