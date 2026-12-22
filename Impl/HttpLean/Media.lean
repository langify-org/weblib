import Http.Media
import HttpLean.Fields

/-! RFC 9110 §§5.6.6 and 8.3. Compare the media value separately from
the singleton header and receiver fallback. -/
namespace Http

def parseMedia (s : String) : List MediaType := Grammar.parse Grammar.mediaType s

theorem parseMedia_iff : m ∈ parseMedia s ↔ MediaType.Syntax s m := Grammar.parse_iff

def MediaType.normalize (r : ParameterRules) (m : MediaType) : MediaKey :=
  let ps := (m.parameters.filterMap id).map r.meaning
  ⟨m.type.toLower, m.subtype.toLower, ps.filter (fun p => r.significant p.name)⟩

theorem MediaType.normalize_iff : MediaType.normalize r m = key ↔ MediaType.Normalizes r m key := by
  cases key
  simp [normalize, Normalizes, eq_comm]

def MediaType.equivalent (r : ParameterRules) (a b : MediaType) : Bool :=
  let x := normalize r a
  let y := normalize r b
  x.type == y.type && x.subtype == y.subtype && sameOrder x.parameters y.parameters

theorem MediaType.equivalent_iff :
    MediaType.equivalent r a b ↔ MediaType.Equivalent r a b := by
  simp [equivalent, Equivalent, ← normalize_iff, sameOrder_iff, and_assoc]

def charsetMatches (a b : String) := isToken a && isToken b && sameName a b

theorem charsetMatches_iff : charsetMatches a b ↔ CharsetMatches a b := by
  simp [charsetMatches, CharsetMatches, isToken_iff, sameName, and_assoc]

def Registry.charsetsRegistered (r : Registry) (m : MediaType) : Bool :=
  (m.parameters.filterMap id).all fun p =>
    !sameName p.name "charset" || r.charset p.value.text.toLower

theorem Registry.charsetsRegistered_iff :
    Registry.charsetsRegistered r m ↔ Registry.CharsetsRegistered r m := by
  simp only [charsetsRegistered, CharsetsRegistered, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', ← sameName_iff]
  grind

def Registry.recommended (r : Registry) (name : String) (m : MediaType) : Bool :=
  r.field name.toLower && r.media m.essence && r.charsetsRegistered m

theorem Registry.recommended_iff : Registry.recommended r name m ↔ Registry.Recommended r name m := by
  simp [recommended, Recommended, FieldRegistered, MediaRegistered, charsetsRegistered_iff, and_assoc]

def describes (enclosed : Bool) (remaining : List String) : Option Association :=
  if remaining.isEmpty then some (if enclosed then .enclosed else .selected) else none

theorem describes_iff : describes e cs = some target ↔ Describes e cs target := by
  cases e <;> simp [describes, Describes, eq_comm (a := target)]

def sendsType (r : ParameterRules) (content : Bool) (intended : Option MediaType) (fs : Fields) :=
  match content, intended with
  | true, some m =>
    match values "content-type" fs with
    | [s] => (parseMedia s).any (MediaType.equivalent r m)
    | _ => false
  | _, _ => true

theorem sendsType_iff : sendsType r c t fs ↔ SendsType r c t fs := by
  cases c <;> cases t <;> simp [sendsType, SendsType, ← values_iff]
  rcases values "content-type" fs with _ | ⟨x, _ | ⟨y,ys⟩⟩ <;>
    simp [parseMedia_iff, MediaType.equivalent_iff]

def TypeDecision.resolve (examined : Option MediaType) : TypeDecision → Option MediaType
  | .declared m => some m
  | .octetStream => some ⟨"application", "octet-stream", []⟩
  | .examine => examined

theorem TypeDecision.resolve_iff :
    TypeDecision.resolve seen d = some m ↔ TypeDecision.Resolves d seen m := by
  cases d <;> simp [resolve, Resolves, eq_comm]

def contentTypes (fs : Fields) : List TypeDecision :=
  match values "content-type" fs with
  | [] => [.octetStream, .examine]
  | [s] => (parseMedia s).map .declared
  | _ => []

theorem contentTypes_iff : d ∈ contentTypes fs ↔ ContentType fs d := by
  constructor
  · unfold contentTypes
    split
    · rename_i h
      intro mem
      rcases List.mem_cons.mp mem with rfl | tail
      · exact .defaultType (values_iff.mp h)
      · cases List.mem_singleton.mp tail
        exact .inspect (values_iff.mp h)
    · rename_i h
      intro mem
      obtain ⟨_,reading,rfl⟩ := List.mem_map.mp mem
      exact .declared (values_iff.mp h) (parseMedia_iff.mp reading)
    · simp
  · intro h
    cases h with
    | declared one p => simp [contentTypes, values_iff.mpr one, parseMedia_iff, p]
    | defaultType absent | inspect absent => simp [contentTypes, values_iff.mpr absent]

def chooseType (inspect : Bool) (fs : Fields) :=
  (contentTypes fs).filter fun
    | .declared _ => true
    | .octetStream => !inspect
    | .examine => inspect

theorem chooseType_iff : d ∈ chooseType inspect fs ↔ ChosenType inspect fs d := by
  cases d <;> simp [chooseType, ChosenType, contentTypes_iff]

def multipart (m : MediaType) (boundary : String) (breaks : List String) : Bool :=
  m.type.toLower == "multipart" && !boundary.isEmpty &&
    (m.parameters.filterMap id).any (fun p =>
      sameName p.name "boundary" && p.value.text == boundary) &&
    breaks.all (· == "\r\n")

theorem multipart_iff : multipart m boundary breaks ↔ Multipart m boundary breaks := by
  simp only [multipart, Multipart, List.any_eq_true, List.all_eq_true, Bool.and_eq_true,
    beq_iff_eq, sameName_iff, and_assoc]
  simp

end Http
