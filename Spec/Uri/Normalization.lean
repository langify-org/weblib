import Uri.Base
import Uri.Octets

/-! RFC 3986 §§3.2.3, 6.2.2–3. Syntax normalization has no knowledge of
a service's default port or of its rules for empty paths and hosts.
Scheme rules are selected by the lowercase name. They cannot change
fragments. Keep components separate even if dot removal exposes a
leading double slash in a path without an authority. -/
namespace Uri

/-- Defaults and additional path equivalences licensed by a scheme.
Use canonical host spellings. A missing profile means syntax only. -/
structure Profile where
  defaultPort : Option Nat := none
  defaultHost : Option String := none
  slash : Bool := true
  pathKey : String → String := id

abbrev Profiles := String → Option Profile

def generic : Profiles := fun _ => none

def Elide (p : Option Profile) (port : String) : Prop :=
  ∃ scheme, p = some scheme ∧
    (port = "" ∨ ∃ n, Abnf.Decimal.Represents port n ∧ scheme.defaultPort = some n)

def PortKey (p : Option Profile) (input output : Option String) : Prop :=
  (output = none ∧ (input = none ∨ ∃ s, input = some s ∧ Elide p s)) ∨
  ∃ s, input = some s ∧ ¬ Elide p s ∧ output = some s

/-- Elide a default authority as a whole. With credentials or a port
present, give the default host explicitly. -/
def hostKey (p : Option Profile) (h : String) (u port : Option String) : String :=
  match p.bind Profile.defaultHost with
  | none => h
  | some name =>
    if u.isNone && port.isNone then (if h = name then "" else h)
    else if h.isEmpty then name else h

def AuthorityKey (p : Option Profile) (s t : String) : Prop :=
  ∃ a, Authority.Describes s a ∧
  ∃ u, Option.Rel (Percent.Rewrites false) a.user u ∧
  ∃ h, Percent.Rewrites true a.host h ∧
  ∃ port, PortKey p a.port port ∧
    t = Authority.render ⟨u,hostKey p h u port,port⟩

def pathKey (p : Option Profile) (hasAuthority : Bool) (path : String) : String :=
  let clean := Path.removeDots path
  match p with
  | none => clean
  | some rule => rule.pathKey (if hasAuthority && clean.isEmpty && rule.slash then "/" else clean)

def profileFor (rules : Profiles) (c : Components) : Option Profile :=
  c.scheme.bind (rules ∘ String.toLower)

/-- Independent constraints on each component of a comparison key. -/
structure NormalForm (rules : Profiles) (c k : Components) : Prop where
  scheme : k.scheme = c.scheme.map String.toLower
  authority : Option.Rel (AuthorityKey (profileFor rules c)) c.authority k.authority
  path : ∃ s, Percent.Rewrites false c.path s ∧
    k.path = pathKey (profileFor rules c) c.authority.isSome s
  query : Option.Rel (Percent.Rewrites false) c.query k.query
  fragment : Option.Rel (Percent.Rewrites false) c.fragment k.fragment

def Normalizes (rules : Profiles) (s : String) (k : Components) : Prop :=
  Syntax s ∧ NormalForm rules (split s) k

theorem NormalForm.presence (h : NormalForm rules c k) :
    k.authority.isSome = c.authority.isSome ∧ k.query.isSome = c.query.isSome ∧
    k.fragment.isSome = c.fragment.isSome :=
  let lift {R : String → String → Prop} {x y} (r : Option.Rel R x y) :
      y.isSome = x.isSome := by cases r <;> rfl
  ⟨lift h.authority,lift h.query,lift h.fragment⟩

theorem NormalForm.fragment_bytes (h : NormalForm rules c k) :
    (c.fragment.bind fun s => Percent.bytes s.toList) =
    (k.fragment.bind fun s => Percent.bytes s.toList) := by
  generalize a : c.fragment = x, b : k.fragment = y
  have r := h.fragment
  rw [a,b] at r
  cases r with
  | none => rfl
  | some proof => exact proof.same_bytes

theorem NormalForm.generic_path (h : NormalForm generic c k) : Path.Normal k.path := by
  obtain ⟨s,_,eq⟩ := h.path
  rw [eq]
  have : profileFor generic c = none := by unfold profileFor; cases c.scheme <;> rfl
  rw [this]
  exact Path.normal _

end Uri
