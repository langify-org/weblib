import Http.Via

/-!
# Upgrades (RFC 9110, June 2022, §7.8)

An advertisement can be absent. A switch on an existing connection
retains the outstanding request. Preferences and protocol-layer order
are distinct. Protocol support, semantic capability and OS connection
identities must be supplied by the caller.
-/
namespace Http.Upgrade

def Syntax (role : ListRole) (s : String) := ListOf role {} Grammar.protocol s

def Producer (options : List String) (field : Option (List Protocol)) : Prop :=
  field.isSome → Names "upgrade" options

def Preference (rank : Protocol → Nat) (ps : List Protocol) : Prop :=
  ps.Pairwise fun p q => rank q ≤ rank p

def Invitation (version : Version) (field : Option (List Protocol)) (offers : List Protocol) : Prop :=
  (version = ⟨1,0⟩ ∧ offers = []) ∨
  (version ≠ ⟨1,0⟩ ∧ offers = field.getD [])

/-- A name is matched insensitively by recommendation. Version spelling
is left opaque. This profile makes no guesses about absent versions. -/
def Offered (offers : List Protocol) (p : Protocol) : Prop :=
  ∃ q ∈ offers, p.Matches q

def Layers (depth : Protocol → Nat) (offers stack : List Protocol) : Prop :=
  stack ≠ [] ∧ (∀ p ∈ stack, Offered offers p) ∧
  stack.Pairwise (fun p q => depth p < depth q)

/-- In a 101, the field records the actual new stack. In a 426 it lists
the acceptable protocols. Other advertisements are optional. -/
def Advertises (rank depth : Protocol → Nat) (supported : Protocol → Bool)
    (offers : List Protocol) (status : Nat) (field : Option (List Protocol)) : Prop :=
  (∀ p ∈ field.getD [], supported p) ∧
  (status = 101 → ∃ ps, field = some ps ∧ Layers depth offers ps) ∧
  (status = 426 → field.getD [] ≠ []) ∧
  (status ≠ 101 → Preference rank (field.getD []))

theorem Advertises.no_unsolicited (h : Advertises rank depth supported offers 101 field)
    (mem : p ∈ field.getD []) : Offered offers p := by
  obtain ⟨ps,rfl,_,all,_⟩ := h.2.1 rfl
  exact all p mem

/-- Transport and connection are independent dimensions. E.g. two
TCP connections never license moving a switch between them. -/
structure Link where
  transport : String
  connection : Nat
  deriving Repr, DecidableEq

structure Exchange where
  link : Link
  method : String
  target : RequestTarget
  expectsContinue : Bool
  deriving Repr, DecidableEq

/-- The preceding list contains interim statuses *before* the 101.
Method semantics, including the meaning of content, are a parameter. -/
def Switch (x : Exchange) (next : Link) (canHonor : Bool) (preceding : List Nat) : Prop :=
  next = x.link ∧ (x.method = "OPTIONS" ∨ canHonor) ∧
  (x.expectsContinue → 100 ∈ preceding)

/-- Continuation expected of the upgraded protocol. -/
def Resumes (x : Exchange) (method : String) (target : RequestTarget)
    (repeated : Bool) : Prop :=
  method = x.method ∧ target = x.target ∧ repeated = false

def ClientStart (sawSwitch : Bool) (sent total : Nat) : Prop :=
  sawSwitch ∧ sent = total

theorem Switch.same_transport (h : Switch x next honors preceding) :
    next.transport = x.link.transport := congrArg Link.transport h.1

end Http.Upgrade
