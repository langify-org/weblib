import Http.ContentType

/-!
# Delivering an associated representation to an application
RFC 9110 §§8.1–8.3.2. These are the ordinary, non-recovery paths.
A caller supplies the content coding relation and, if used, evidence
for the result of examining decoded data. The latter is not a proof of
the sender's intention. Metadata for a selected representation has no
enclosed bytes, even when a zero-length body could have been decoded.
-/

namespace Http.ContentType

def octetStream : Media := ⟨⟨bytes "application", bytes "octet-stream"⟩, []⟩

inductive Choice where
  | declared (media : Media)
  | binary
  | examined (media : Media)
  deriving DecidableEq, Repr

def Choice.media : Choice → Media
  | .declared m | .examined m => m
  | .binary => octetStream

/-- A strict profile requires distinct parameter names and checks the
boundary of multipart declarations. Both alternatives authorized for
an absent field remain available. No rule silently selects the last
syntactically valid member of a repetition. -/
def Chooses (inspect : Octets → Media → Prop) (s : Section) (data : Option Octets) :
    Choice → Prop
  | .declared m => Indicates s m ∧ m.CommonParameters
  | .binary => Selects name s []
  | .examined m => Selects name s [] ∧ m.Encodable ∧ m.CommonParameters ∧
      ∃ d, data = some d ∧ inspect d m

/-- Even a locally inferred type must be expressible and include a
delimiter for multipart. A caller can always re-encode this view. -/
theorem Chooses.media (h : Chooses inspect s data c) :
    c.media.Encodable ∧ c.media.CommonParameters := by
  cases c with
  | declared =>
    obtain ⟨⟨_, _, _, read⟩, valid⟩ := h
    exact ⟨Media.encodable_iff.mpr ⟨_, read⟩, valid⟩
  | binary =>
    simp [Choice.media, octetStream, Media.Encodable, Essence.Valid, Token,
      Media.CommonParameters, Media.UniqueNames,
      show foldCase (bytes "application") ≠ bytes "multipart" by decide +kernel]
    decide +kernel
  | examined => exact ⟨h.2.1, h.2.2.1⟩

theorem Chooses.no_override (ok : Chooses inspect s data c) (sent : Indicates s m) :
    c = .declared m := by
  cases c with
  | declared => exact congrArg _ (Indicates.unique ok.1 sent)
  | binary | examined =>
    obtain ⟨_, sel, _⟩ := sent
    simp only [Chooses] at ok
    have no : Selects name s [] := by first | exact ok | exact ok.1
    cases sel.unique no

theorem Chooses.no_repetition (ok : Chooses inspect s data c) :
    (values name s).length ≤ 1 := by
  cases c with
  | declared =>
    obtain ⟨_, sel, _⟩ := ok.1
    simp [values_iff.mpr sel]
  | binary => simp [values_iff.mpr ok]
  | examined => simp [values_iff.mpr ok.1]

structure Presentation where
  choice : Choice
  data : Option Octets
  deriving DecidableEq, Repr

/-- The caller's decoder sees the actual headers, including any
Content-Encoding. An enclosed representation has to pass through it
before either inspection or processing. -/
def Presents (decode : Section → Octets → Octets → Prop) (inspect : Octets → Media → Prop)
    (s : Section) (subject : Subject) (p : Presentation) : Prop :=
  Chooses inspect s p.data p.choice ∧
  match subject, p.data with
  | .enclosed coded, some decoded => decode s coded decoded
  | .selected, none => True
  | _, _ => False

theorem Presents.accurate (h : Presents decode inspect s subject p)
    (truth : Describes r intended s) : Media.Equivalent r p.choice.media intended := by
  obtain ⟨m, sent, eq⟩ := truth
  rw [Chooses.no_override h.1 sent]
  exact eq

theorem Presents.enclosed (h : Presents decode inspect s (.enclosed coded) p) :
    ∃ data, p.data = some data ∧ decode s coded data := by
  obtain ⟨_, ok⟩ := h
  cases e : p.data <;> simp_all

theorem Presents.selected (h : Presents decode inspect s .selected p) :
    p.data = none ∧ ∀ m, p.choice ≠ .examined m := by
  obtain ⟨choice, ok⟩ := h
  cases e : p.data <;> simp_all
  rintro m eq
  simp [eq, Chooses] at choice

end Http.ContentType
