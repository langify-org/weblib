import Http.Length
import Http.Media

/-!
# Representation selection and coding (RFC 9110, June 2022, §§3.2, 8.1–2, 8.4)

A representation is a finite observation of metadata and a data stream.
Selection is parametric in the resource's preferences for this request.
External media encoders and named content codecs supply byte transforms.
No assumption of successful decoding of arbitrary bytes is made.
-/
namespace Http

namespace Representation

/-- A resource supplies eligible candidates with application ranks.
Ties preserve all choices rather than imposing an HTTP tie-break. -/
def Selected (rank : Representation → Option Nat) (available : List Representation)
    (r : Representation) : Prop :=
  r ∈ available ∧ ∃ n, rank r = some n ∧
    ∀ s ∈ available, ∀ k, rank s = some k → k ≤ n

theorem Selected.same_rank (x : Selected f rs a) (y : Selected f rs b) : f a = f b := by
  obtain ⟨ha,n,p,h⟩ := x
  obtain ⟨hb,m,q,g⟩ := y
  rw [p,q,Nat.le_antisymm (g a ha n p) (h b hb m q)]

/-- Given representation metadata, identify the data it describes.
For a response to HEAD the supplied counterpart is the GET data.
For partial content, the caller supplies the selected data separately. -/
inductive Source where
  | enclosed (bytes : Octets)
  | forHead (wouldSend : Octets)
  | referenced (selected : Octets)
  deriving Repr, DecidableEq

def Metadata (method : String) (response : Bool) (content : Option Octets)
    (selected : Octets) : Source → Prop
  | .enclosed bytes => content = some bytes ∧ ¬(response ∧ method = "HEAD")
  | .forHead bytes => content = none ∧ response ∧ method = "HEAD" ∧ bytes = selected
  | .referenced bytes => content = none ∧ ¬(response ∧ method = "HEAD") ∧ bytes = selected

end Representation

namespace Coding

def Syntax (role : ListRole) (raw : String) (names : List String) :=
  ListOf role {} Grammar.token raw names

def Same (a b : String) : Prop := a.toLower = b.toLower

instance : Decidable (Same a b) := by unfold Same; infer_instance

/-- The applied sequence starts *after* the media type's own encoding.
An absent field is allowed only for an empty sequence. -/
def Declares (applied : List String) (fs : Fields) : Prop :=
  (applied = [] ∧ Selects "content-encoding" fs []) ∨
  ∃ raw names, Combines (fun _ => true) true " " "content-encoding" fs (.combined raw) ∧
    Syntax .sender raw names ∧ Each Same applied names

def Preferred (registered : String → Bool) (names : List String) : Prop :=
  ∀ n ∈ names, registered n.toLower ∧ ¬Same n "identity"

def Unsupported (accept : String → Bool) (names : List String) : Prop :=
  ∃ n ∈ names, accept n.toLower = false

/-- A 415 specifically on account of content coding is an option
when at least one applied coding is unacceptable. -/
def CodingRejection (accept : String → Bool) (names : List String) (status : Option Nat) : Prop :=
  status = none ∨ (Unsupported accept names ∧ status = some 415)

/-- A recipient may apply the two historical aliases. Unknown extension
names remain distinct and folded for lookup. -/
inductive Kind where
  | compress
  | deflate
  | gzip
  | extension (name : String)
  deriving Repr, DecidableEq

def Recognizes (aliases : Bool) (name : String) (k : Kind) : Prop :=
  if Same name "compress" ∨ (aliases ∧ Same name "x-compress") then k = .compress
  else if Same name "deflate" then k = .deflate
  else if Same name "gzip" ∨ (aliases ∧ Same name "x-gzip") then k = .gzip
  else k = .extension name.toLower

/-- Facts about an encoded stream are supplied by the corresponding
compression library. Raw DEFLATE lacks the required zlib wrapper. -/
inductive Format where
  | adaptiveLzw
  | deflate (zlib : Bool)
  | gzip (crc32 : Bool)
  | extension (name : String)
  deriving Repr, DecidableEq

def Conforms : Kind → Format → Prop
  | .compress, f => f = .adaptiveLzw
  | .deflate, f => f = .deflate true
  | .gzip, f => f = .gzip true
  | .extension n, f => f = .extension n

theorem deflate_wrapped (h : Conforms .deflate (.deflate wrapped)) : wrapped = true := by
  cases h; rfl

abbrev Transform := Kind → Octets → Option Octets

/-- The order in the list is application order. -/
inductive Applies (step : Transform) : List Kind → Octets → Octets → Prop where
  | nil : Applies step [] x x
  | cons : step c x = some mid → Applies step cs mid y → Applies step (c :: cs) x y

theorem Applies.append (a : Applies step cs x y) (b : Applies step ds y z) :
    Applies step (cs ++ ds) x z := by
  induction a with
  | nil => exact b
  | cons one _ ih => exact .cons one (ih b)

def Encodes (media : MediaType → α → Option Octets) (step : Transform)
    (m : MediaType) (cs : List Kind) (data : α) (coded : Octets) : Prop :=
  ∃ bytes, media m data = some bytes ∧ Applies step cs bytes coded

def Decodes (step : Transform) (cs : List Kind) (coded bytes : Octets) : Prop :=
  Applies step cs.reverse coded bytes

/-- The hypothesis is the codec contract on *encoded* data, not a
claim that HTTP verifies the compression algorithms themselves. -/
def Lossless (encode decode : Transform) : Prop :=
  ∀ c x y, encode c x = some y → decode c y = some x

theorem Applies.inverse (inv : Lossless encode decode) (h : Applies encode cs x y) :
    Decodes decode cs y x := by
  unfold Decodes
  induction h with
  | nil => exact .nil
  | cons one _ ih =>
    rw [List.reverse_cons]
    exact ih.append (.cons (inv _ _ _ one) .nil)

end Coding
end Http
