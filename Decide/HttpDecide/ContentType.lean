import Http.Send
import HttpDecide.Boundary
import HttpDecide.Fields

/-!
# Content-Type operations for actual sections
RFC 9110 §8.3. The inspection API exposes the inputs to an application's
error policy. The presentation API declines to guess on malformed or
repeated declarations, including duplicate parameter names and invalid multipart boundaries.
-/

namespace Http.ContentType

def parseValue (s : Octets) : Option Media :=
  if isFieldValue s then parseMedia s else none

theorem parseValue_iff : parseValue s = some m ↔ Value s m := by
  by_cases valid : FieldValue s <;>
    simp [parseValue, isFieldValue_iff, valid, Value, parseMedia_iff]

def observe (s : Section) : Observation :=
  match lookupAll name s with
  | [] => .absent
  | [raw] => match parseValue raw with
    | none => .malformed raw
    | some m => .single m
  | a :: b :: rest => .repeated a b rest

theorem observe_iff : observe s = o ↔ Observes s o := by
  have sound : Observes s (observe s) := by
    unfold observe
    cases eq : lookupAll name s with
    | nil => exact lookupAll_iff.mp eq
    | cons a rest =>
      cases rest with
      | cons => exact lookupAll_iff.mp eq
      | nil =>
        dsimp only
        cases p : parseValue a with
        | some m => exact ⟨a, lookupAll_iff.mp eq, parseValue_iff.mp p⟩
        | none => exact ⟨lookupAll_iff.mp eq, by simp [← parseValue_iff, p]⟩
  exact ⟨fun eq => eq ▸ sound, sound.unique⟩

theorem observe_single : observe s = .single m ↔ Indicates s m := observe_iff

/-- Outer failure reports a misplaced, repeated or malformed field,
or failed parameter checks. Inner none means clean absence. -/
def generated (fs : Fields) : Option (Option Media) := do
  guard (lookupAll name fs.trailers).isEmpty
  match observe fs.headers with
  | .absent => return none
  | .single m => guard m.commonParameters
                 return some m
  | _ => none

theorem generated_iff : generated fs = some result ↔ Generated fs result := by
  have absent : Selects name fs.headers [] ↔ observe fs.headers = .absent :=
    (observe_iff (o := .absent)).symm
  cases result <;>
    simp only [generated, Generated, absent, ← observe_single, List.isEmpty_iff] <;>
    cases observe fs.headers <;>
    simp [guard, lookupAll_iff, Media.commonParameters_iff, Option.bind_eq_some_iff]
  all_goals grind

/-- Add a single well-formed declaration without replacing any line
or moving a trailer into the headers. -/
def insert (m : Media) (fs : Fields) : Option Fields := do
  guard ((lookupAll name fs.trailers).isEmpty && (lookupAll name fs.headers).isEmpty)
  guard m.commonParameters
  let v ← m.render
  return {fs with headers := ⟨name, v⟩ :: fs.headers}

theorem insert_iff : insert m fs = some gs ↔ Inserts m fs gs := by
  simp [insert, guard, inserts_iff, Generated, lookupAll_iff, Media.commonParameters_iff,
    Option.bind_eq_some_iff, Media.render_iff]
  grind

def recommended (subject : Subject) (intended : Option Media) (headers : Section) : Bool :=
  match subject, intended with
  | .enclosed _, some _ => match observe headers with
    | .single _ => true
    | _ => false
  | _, _ => true

theorem recommended_iff : recommended subject intended headers ↔
    Recommended subject intended headers := by
  cases subject <;> cases intended <;> simp [recommended, Recommended, ← observe_single]
  cases observe headers <;> simp

def describes (r : ParameterRules) (intended : Media) (headers : Section) : Bool :=
  match observe headers with
  | .single m => Media.equivalent r m intended
  | _ => false

theorem describes_iff : describes r intended headers ↔ Describes r intended headers := by
  simp only [describes, Describes, ← observe_single]
  cases observe headers <;> simp [Media.equivalent_iff]

inductive Fallback where
  | decline
  | binary
  | examine
  deriving DecidableEq, Repr

def choose (onMissing : Fallback) (inspect : Octets → Option Media)
    (s : Section) (data : Option Octets) : Option Choice :=
  match observe s with
  | .single m => if m.commonParameters then some (.declared m) else none
  | .absent => match onMissing with
    | .decline => none
    | .binary => some .binary
    | .examine =>
      ((data.bind inspect).filter fun m => m.encodable && m.commonParameters).map .examined
  | _ => none

/-- Which source may be used for the type when this application has
selected a particular missing-field policy? A declaration is independent
of that setting. -/
def Fallback.Permits (f : Fallback) : Choice → Prop
  | .declared _ => True
  | .binary => f = .binary
  | .examined _ => f = .examine

theorem choose_iff :
    choose fallback inspect s data = some c ↔
      Chooses (fun d m => inspect d = some m) s data c ∧ fallback.Permits c := by
  have missing : Selects name s [] ↔ observe s = .absent := (observe_iff (o := .absent)).symm
  cases c <;> simp only [choose, Chooses, missing, ← observe_single] <;>
    cases observe s <;> cases fallback <;>
    simp [Media.commonParameters_iff, Media.encodable_iff_valid, Option.map_eq_some_iff,
      Option.filter_eq_some_iff, Option.bind_eq_some_iff, Fallback.Permits]
  all_goals grind

theorem choose_possible :
    (∃ fallback, choose fallback inspect s data = some c) ↔
      Chooses (fun d m => inspect d = some m) s data c := by
  simp only [choose_iff, exists_and_left]
  refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
  cases c
  · exact ⟨.decline, trivial⟩
  · exact ⟨.binary, rfl⟩
  · exact ⟨.examine, rfl⟩

/-- `none` indicates an error or a deliberate refusal to supply a
default. Call `observe` for the field diagnosis independent of decoding. -/
def present (onMissing : Fallback) (decode : Section → Octets → Option Octets)
    (inspect : Octets → Option Media) (s : Section) (subject : Subject) :
    Option Presentation := do
  let data ← match subject with
    | .enclosed coded => (decode s coded).map some
    | .selected => some none
  return ⟨← choose onMissing inspect s data, data⟩

theorem present_iff :
    present fallback decode inspect s subject = some p ↔
      Presents (fun hs x d => decode hs x = some d) (fun d m => inspect d = some m) s subject p ∧
      fallback.Permits p.choice := by
  rcases p with ⟨c, data⟩
  cases subject with
  | selected =>
    cases data <;> simp [present, Presents, choose_iff, Option.bind_eq_some_iff]
  | enclosed coded =>
    cases e : decode s coded <;> cases data <;>
      simp [present, Presents, e, choose_iff, Option.bind_eq_some_iff]
    grind

/-- Across all three policies the implementation realizes every
specified choice of source for this decoder and inspector. -/
theorem present_possible :
    (∃ fallback, present fallback decode inspect s subject = some p) ↔
      Presents (fun hs x d => decode hs x = some d) (fun d m => inspect d = some m) s subject p := by
  simp only [present_iff, exists_and_left]
  refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
  cases p.choice
  · exact ⟨.decline, trivial⟩
  · exact ⟨.binary, rfl⟩
  · exact ⟨.examine, rfl⟩

/-- Compact a field value under the supplied rules. This operation
fails on repeated names or invalid multipart boundaries. The parser
remains available for diagnostics on such inputs. -/
def rewrite (r : ParameterRules) (s : Octets) : Option Octets := do
  let m ← parseValue s
  guard m.commonParameters
  return (m.normalize r).encode.spell

theorem rewrite_iff : rewrite r src = some dst ↔ Rewrites r src dst := by
  simp [rewrite, guard, Option.bind_eq_some_iff, parseValue_iff, Media.commonParameters_iff,
    Rewrites, eq_comm (a := dst)]

theorem rewrite_idempotent (h : rewrite r src = some dst) : rewrite r dst = some dst :=
  rewrite_iff.mpr (rewrite_iff.mp h).idempotent

end Http.ContentType
