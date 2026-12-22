import Http.Fields

/-!
# HTTP media types (RFC 9110, June 2022, §§5.6.6 and 8.3–8.3.3)

Retain case, duplicate names and quoting in syntax. Type-specific
parameter semantics and the choice on missing Content-Type are explicit.
MIME body parsing and registration services are external inputs.
-/
namespace Http

structure MediaType where
  type : String
  subtype : String
  parameters : Parameters := []
  deriving DecidableEq, Repr

def Grammar.mediaType : Grammar.Rule MediaType :=
  let essence := (left token (char '/')).pair token
  (essence.pair parameters).map fun ((t,s),ps) => ⟨t,s,ps⟩

def MediaType.Syntax (s : String) (m : MediaType) : Prop :=
  Grammar.Reads Grammar.mediaType s m

/-- Rules supplied by the media type definition, applied to lowercase
names. By default all parameters matter and only charset ignores case. -/
structure ParameterRules where
  significant : String → Bool := fun _ => true
  insensitive : String → Bool := fun _ => false

def ParameterRules.meaning (r : ParameterRules) (p : Parameter) : Field :=
  let name := p.name.toLower
  let text := p.value.text
  ⟨name, if name == "charset" || r.insensitive name then text.toLower else text⟩

/-- The decoded octets have the same meaning in either spelling.
Token syntax remains a separate premise for transmitting the plain form. -/
theorem ParameterRules.quoted_token (r : ParameterRules) (name : String)
    (h : Unquotes raw text) :
    ∃ xs, Grammar.Reads Grammar.quoted raw xs ∧
      r.meaning ⟨name, .quoted xs⟩ = r.meaning ⟨name, .token text⟩ := by
  obtain ⟨xs,reading,rfl⟩ := h
  exact ⟨xs,reading,rfl⟩

theorem ParameterRules.transmit_token (r : ParameterRules) (name : String)
    (h : Unquotes raw text) (token : Token text) :
    Grammar.Reads Grammar.token text text ∧
    ∃ xs, Grammar.Reads Grammar.quoted raw xs ∧
      r.meaning ⟨name, .quoted xs⟩ = r.meaning ⟨name, .token text⟩ :=
  ⟨Grammar.token_iff.mpr ⟨token,rfl⟩, r.quoted_token name h⟩

structure MediaKey where
  type : String
  subtype : String
  parameters : Fields
  deriving DecidableEq, Repr

def MediaType.essence (m : MediaType) := m.type.toLower ++ "/" ++ m.subtype.toLower

def MediaType.Normalizes (r : ParameterRules) (m : MediaType) (key : MediaKey) : Prop :=
  key.type = m.type.toLower ∧ key.subtype = m.subtype.toLower ∧
  key.parameters = (((m.parameters.filterMap id).map r.meaning).filter
    fun f => r.significant f.name)

/-- Compare decoded parameters without privileging the first occurrence.
Independent parameter names commute. Repeated values keep their order
in this comparison profile, even if a recipient later rejects duplicates. -/
def MediaType.Equivalent (r : ParameterRules) (a b : MediaType) : Prop :=
  ∃ x y, MediaType.Normalizes r a x ∧ MediaType.Normalizes r b y ∧
    x.type = y.type ∧ x.subtype = y.subtype ∧ SameOrder x.parameters y.parameters

theorem MediaType.Normalizes.unique (x : Normalizes r m a) (y : Normalizes r m b) : a = b := by
  cases a
  cases b
  simp [Normalizes] at *
  grind

theorem MediaType.Equivalent.refl (r : ParameterRules) (m : MediaType) : Equivalent r m m := by
  let a : MediaKey := ⟨m.type.toLower, m.subtype.toLower,
    ((m.parameters.filterMap id).map r.meaning).filter fun f => r.significant f.name⟩
  have h : Normalizes r m a := ⟨rfl,rfl,rfl⟩
  exact ⟨a,a,h,h,rfl,rfl,fun _ _ => Iff.rfl⟩

theorem MediaType.Equivalent.symm (h : Equivalent r a b) : Equivalent r b a := by
  obtain ⟨x,y,hx,hy,t,s,o⟩ := h
  exact ⟨y,x,hy,hx,t.symm,s.symm,fun n vs => (o n vs).symm⟩

theorem MediaType.Equivalent.trans (ab : Equivalent r a b) (bc : Equivalent r b c) :
    Equivalent r a c := by
  obtain ⟨x,y,hx,hy,t,s,o⟩ := ab
  obtain ⟨y',z,hy',hz,t',s',o'⟩ := bc
  cases hy.unique hy'
  exact ⟨x,z,hx,hz,t.trans t',s.trans s',fun n vs => (o n vs).trans (o' n vs)⟩

def CharsetMatches (a b : String) : Prop := Token a ∧ Token b ∧ a.toLower = b.toLower

structure Registry where
  field : String → Bool
  media : String → Bool
  charset : String → Bool

/-- Registration advice does not restrict token syntax. -/
def Registry.FieldRegistered (r : Registry) (name : String) : Prop := r.field name.toLower

def Registry.MediaRegistered (r : Registry) (m : MediaType) : Prop := r.media m.essence

def Registry.CharsetsRegistered (r : Registry) (m : MediaType) : Prop :=
  ∀ p ∈ m.parameters.filterMap id, SameName p.name "charset" → r.charset p.value.text.toLower

def Registry.Recommended (r : Registry) (name : String) (m : MediaType) : Prop :=
  r.FieldRegistered name ∧ r.MediaRegistered m ∧ r.CharsetsRegistered m

/-- §8.3. The interpretation applies to the decoded representation.
Whether the representation is enclosed is determined by message semantics. -/
inductive Association where
  | enclosed | selected
  deriving Repr, DecidableEq

def Describes (enclosed : Bool) (remainingCodings : List String) (target : Association) : Prop :=
  remainingCodings = [] ∧
    ((enclosed ∧ target = .enclosed) ∨ (enclosed = false ∧ target = .selected))

def SendsType (r : ParameterRules) (content : Bool) (intended : Option MediaType) (fs : Fields) : Prop :=
  content → ∀ m, intended = some m →
    ∃ raw actual, Selects "content-type" fs [raw] ∧ MediaType.Syntax raw actual ∧
      MediaType.Equivalent r m actual

inductive TypeDecision where
  | declared (media : MediaType)
  | octetStream
  | examine
  deriving Repr, DecidableEq

/-- The inspection alternative asks the calling application for a result.
The default never consults the payload. -/
def TypeDecision.Resolves (decision : TypeDecision) (examined : Option MediaType)
    (m : MediaType) : Prop :=
  decision = .declared m ∨ (decision = .examine ∧ examined = some m) ∨
  (decision = .octetStream ∧ m = ⟨"application", "octet-stream", []⟩)

/-- Missing metadata permits either fallback. A strictly parsed singleton
has one field line. A malformed or repeated declaration has no reading. -/
inductive ContentType (fs : Fields) : TypeDecision → Prop where
  | declared : Selects "content-type" fs [raw] → MediaType.Syntax raw m →
      ContentType fs (.declared m)
  | defaultType : Selects "content-type" fs [] → ContentType fs .octetStream
  | inspect : Selects "content-type" fs [] → ContentType fs .examine

theorem ContentType.no_duplicates (h : ContentType fs d)
    (dup : Selects "content-type" fs (x :: y :: xs)) : False := by
  cases h with
  | declared one _ | defaultType one | inspect one => cases one.unique dup

/-- A receiver can choose strict fallback, disabling inspection. -/
def ChosenType (inspect : Bool) (fs : Fields) (d : TypeDecision) : Prop :=
  ContentType fs d ∧ (d = .examine → inspect) ∧ (d = .octetStream → inspect = false)

/-- §8.3.3. The enclosing multipart media type requires a boundary.
The MIME layer supplies the actual inter-part breaks, separate from
payload octets. They play no part in HTTP message length. -/
def Multipart (m : MediaType) (boundary : String) (breaks : List String) : Prop :=
  m.type.toLower = "multipart" ∧ boundary ≠ "" ∧
  (∃ p ∈ m.parameters.filterMap id, SameName p.name "boundary" ∧ p.value.text = boundary) ∧
  ∀ b ∈ breaks, b = "\r\n"

end Http
