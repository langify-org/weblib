import Http.Success

/-!
# Redirection (RFC 9110, June 2022, §§15.4–15.4.9)

Resolve before rebuilding a request. User-agent safety, sensitive
caller fields and cycle intervention are distinct from whether the
status permits an automatic change of method.
-/
namespace Http.Redirect

inductive Kind where
  | choices | permanent | temporary | indirect | stored | other
  deriving Repr, DecidableEq

def Classifies (code : Nat) : Kind → Prop
  | .choices => code = 300
  | .permanent => code = 301 ∨ code = 308
  | .temporary => code = 302 ∨ code = 307
  | .indirect => code = 303
  | .stored => code = 304
  | .other => Redirection code ∧ code ∉ [300,301,302,303,304,307,308]

def MayFollow (code : Nat) (resolved : Option Uri.Components) : Prop :=
  Redirection code ∧ resolved.isSome

/-- Following a 303 by retrieval and the historical POST-to-GET
exception. Unknown redirects have no implicit method change. -/
def Method (code : Nat) (old next : String) : Prop :=
  (code = 303 ∧ (next = "GET" ∨ next = "HEAD")) ∨
  (code ≠ 303 ∧ (next = old ∨
    ((code = 301 ∨ code = 302) ∧ old = "POST" ∧ next = "GET")))

theorem Method.preserve (h : Method n a b) (strict : n = 307 ∨ n = 308) : b = a := by
  unfold Method at h
  grind

def Cautious (knownSafe reviewed : Bool) : Prop := knownSafe = false → reviewed

def AvoidCycle (past : List Uri.Components) (next : Uri.Components) (intervene : Bool) : Prop :=
  next ∈ past → intervene

/-- Header provenance survives equal spelling and repeated names. -/
inductive Source where
  | connection | proxy | origin | cache | resource | automatic | caller
  deriving Repr, DecidableEq

structure Item where
  source : Source
  field : Field
  sensitive : Bool := false
  reviewed : Bool := false
  remove : Bool := false
  deriving Repr, DecidableEq

def contentFields := ["content-encoding","content-language","content-location",
  "content-type","content-length","digest","last-modified"]

def SwitchToRetrieval (old next : String) : Prop :=
  old ≠ next ∧ (next = "GET" ∨ next = "HEAD")

instance : Decidable (SwitchToRetrieval a b) := by
  unfold SwitchToRetrieval
  infer_instance

/-- The caller can mark extension fields as specific to the content. -/
def Retained (extension : String → Bool) (old next : String) (i : Item) : Prop :=
  i.source = .caller ∧ i.remove = false ∧
    (SwitchToRetrieval old next →
      ¬Names i.field.name contentFields ∧ extension i.field.name.toLower = false)

def Reviewed (items : List Item) : Prop :=
  ∀ i ∈ items, i.source = .caller →
    (i.sensitive ∨ Names i.field.name ["authorization","cookie"]) → i.reviewed

/-- Produce the residual request *before* regenerating automatic
fields according to the new host, proxy, cache and credentials. -/
inductive Retains (extension : String → Bool) (old next : String) : List Item → Fields → Prop where
  | nil : Retains extension old next [] []
  | keep : Retained extension old next i → Retains extension old next is fs →
      Retains extension old next (i::is) (i.field::fs)
  | drop : ¬Retained extension old next i → Retains extension old next is fs →
      Retains extension old next (i::is) fs

theorem Retains.no_content (h : Retains ext old next is fs)
    (changed : SwitchToRetrieval old next) (m : f ∈ fs) : ¬Names f.name contentFields := by
  induction h with
  | nil => cases m
  | drop _ _ ih => exact ih m
  | keep ok _ ih =>
    rcases List.mem_cons.mp m with rfl|m
    · exact (ok.2.2 changed).1
    · exact ih m

structure Request where
  target : Uri.Components
  method : String
  headers : Fields
  content : Option Octets
  deriving Repr, DecidableEq

structure Plan where
  base : String
  location : String
  status : Nat
  oldMethod : String
  nextMethod : String
  items : List Item
  content : Option Octets
  deriving Repr, DecidableEq

/-- Location fragment inheritance concerns navigation. A request
target never contains the navigation fragment. -/
def Plan.Rebuilds (p : Plan) (extension : String → Bool) (out : Request) : Prop :=
  Redirection p.status ∧ TargetUri p.base p.location out.target ∧
  Method p.status p.oldMethod p.nextMethod ∧ out.method = p.nextMethod ∧
  Retains extension p.oldMethod p.nextMethod p.items out.headers ∧
  (if SwitchToRetrieval p.oldMethod p.nextMethod then out.content = none else out.content = p.content)

theorem Plan.Rebuilds.no_fragment (h : Plan.Rebuilds p ext out) :
    out.target.fragment = none := h.2.1.no_fragment

/-- Permanent and temporary relocations recommend different future
reference policies. An editor may impose additional trust conditions. -/
def Future (kind : Kind) (target : Uri.Components) (new : List Uri.Components)
    (reference : Uri.Components) : Prop :=
  (kind = .permanent → reference ∈ new) ∧ (kind = .temporary → reference = target)

def Edit (editing secure trusted : Bool) (kind : Kind) : Prop :=
  kind = .permanent ∧ editing ∧ secure ∧ trusted

def LocationAdvice (code : Nat) (preferred location : Option Uri.Components) : Prop :=
  (code = 300 → preferred.isSome → location = preferred) ∧
  (code ∈ [301,302,307,308] → location.isSome) ∧
  ((code = 301 ∨ code = 308) → preferred.isSome → location = preferred)

structure Alternative where
  identifier : Uri.Components
  metadata : Fields
  deriving Repr, DecidableEq

/-- This also models the alternatives list recommended on 406. -/
def Listed (method : String) (available : List Alternative)
    (listed : Option (List Alternative)) : Prop :=
  method ≠ "HEAD" → ∃ choices, listed = some choices ∧ choices.Perm available

def Multiple (xs : List Alternative) : Prop :=
  1 < xs.length ∧ (xs.map Alternative.identifier).Nodup

def Selects (understands : Bool) (xs : List Alternative) (selected : Uri.Components) : Prop :=
  understands ∧ ∃ a ∈ xs, a.identifier = selected

def Indirect (method : String) (hasTransferable equivalent descriptive : Bool) : Prop :=
  equivalent = false ∧ (method = "GET" → hasTransferable = false ∧ descriptive)

def Note (method : String) (location : Uri.Components) (links : List Uri.Components) : Prop :=
  method ≠ "HEAD" → location ∈ links

def NotModified (method : String) (otherwise : Nat) (conditional passed : Bool) : Prop :=
  (method = "GET" ∨ method = "HEAD") ∧ otherwise = 200 ∧ conditional ∧ passed = false

def Reuse (stored used : Representation) (effective : Nat) : Prop :=
  used = stored ∧ effective = 200

def Forward304 (outboundCondition sent : Bool) : Prop := outboundCondition → sent

end Http.Redirect
