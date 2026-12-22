import Http.ContentLocation

/-!
# Referer and Location (RFC 9110, June 2022, §§10.1.3, 10.2.2)

The target is fragment-free. The reference originally followed by the
user agent is not. Keep both in the interface. Origin comparison uses
the caller's resolved and normalized identifiers.
-/
namespace Http

namespace Referer

def Syntax (raw : String) : Prop := ContentLocation.Syntax raw

def Resolves (target raw : String) (uri : Uri.Components) : Prop :=
  Syntax raw ∧ Uri.Resolves target raw uri

/-- Reject even an empty userinfo before an at sign. -/
def Clean (raw : String) : Prop :=
  Syntax raw ∧ ∀ a, (Uri.split raw).authority = some a → ∃ host, Host a host

structure Context where
  hasSource : Bool
  sourceSecure : Bool
  targetSecure : Bool
  targetHttp : Bool
  sourceAllows : Bool
  sameOrigin : Bool
  deriving Repr, DecidableEq

def Context.Producer (c : Context) (field : Option String) : Prop :=
  ∀ s, field = some s → Clean s ∧
    (c.hasSource = false → s = "about:blank") ∧
    (c.sourceSecure → c.targetHttp → c.targetSecure)

theorem Context.Producer.no_downgrade (p : Context.Producer c f)
    (sec : c.sourceSecure) (http : c.targetHttp) (unsecured : c.targetSecure = false) :
    f = none := by
  cases f with
  | none => rfl
  | some s => have := (p s rfl).2.2 sec http; grind

def Context.Advice (c : Context) (field : Option String) : Prop :=
  c.sourceSecure → c.sameOrigin = false → c.sourceAllows = false → field = none

/-- One possible truncation profile on already resolved URI components.
The query can be removed or shortened independently of the path. -/
def Truncates (source sent : Uri.Components) (a b : Origin) : Prop :=
  a = b ∧ sent.fragment = none ∧ sent.path.toList <+: source.path.toList ∧
    ∀ q, sent.query = some q → ∃ r, source.query = some r ∧ q.toList <+: r.toList

/-- The intermediary advice tests scheme and host, even if ports differ. -/
def Forwards (source target : Origin) (before after : Option String) : Prop :=
  source.scheme = target.scheme → source.host = target.host → after = before

end Referer

def Redirection (code : Nat) : Prop := 300 ≤ code ∧ code < 400

namespace Location

def Syntax (s : String) : Prop := Uri.Reference s

/-- Exactly one occurrence. Commas are data. A recovery policy for
multiple or invalid field lines does not change this definition. -/
def Field (fs : Fields) (s : String) : Prop := Selects "location" fs [s] ∧ Syntax s

def Inherits (status : Nat) (original : Option String) (u v : Uri.Components) : Prop :=
  (Redirection status ∧ u.fragment = none ∧ v = {u with fragment := original}) ∨
  ((¬ Redirection status ∨ u.fragment ≠ none) ∧ v = u)

def Resolves (base : String) (original : Option String) (status : Nat) (raw : String)
    (v : Uri.Components) : Prop :=
  ∃ u, Uri.Resolves base raw u ∧ Inherits status original u v

theorem Resolves.unique (a : Resolves base frag n raw x) (b : Resolves base frag n raw y) :
    x = y := by
  obtain ⟨u,ru,h⟩ := a
  obtain ⟨v,rv,k⟩ := b
  obtain rfl := ru.unique rv
  unfold Inherits at *
  grind

theorem Inherits.explicit (h : Inherits code original u v)
    (present : u.fragment = some fragment) : v = u := by
  unfold Inherits at h
  grind

inductive Relation where
  | created | preferredTarget | other
  deriving Repr, DecidableEq

def Interprets (status : Nat) : Relation → Prop
  | .created => status = 201
  | .preferredTarget => Redirection status
  | .other => status ≠ 201 ∧ ¬ Redirection status

def Specific (status : Nat) (uri : Uri.Components) : Prop :=
  status = 201 → uri.fragment = none

end Location
end Http
