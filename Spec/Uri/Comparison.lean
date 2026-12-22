import Uri.Normalization

/-! RFC 3986 §§4.4, 6. These judgments concern comparison for a purpose.
A negative answer never asserts that two resources are distinct. -/
namespace Uri

def SameText (x y : String) : Prop := x.toList = y.toList

inductive Purpose where
  | identifier
  | retrieval

def Purpose.view : Purpose → Components → Components
  | .identifier => id
  | .retrieval => Components.withoutFragment

/-- Both observations refer to the actual pair of fragment-free keys.
They must be supplied by the protocol user. -/
structure Evidence where
  observed : Components → Components → Bool
  licensed : Components → Components → Bool

inductive Method where
  | exact
  | syntaxOnly
  | scheme (rules : Profiles)
  | protocol (rules : Profiles) (evidence : Evidence)

def ComparisonKey : Method → Components → Components → Prop
  | .exact => Eq
  | .syntaxOnly => NormalForm generic
  | .scheme rules | .protocol rules _ => NormalForm rules

def Alias (m : Method) (x y : Components) : Prop :=
  match m with
  | .protocol _ evidence =>
    x.scheme = y.scheme ∧ x.fragment = y.fragment ∧
    evidence.observed x.withoutFragment y.withoutFragment ∧
    evidence.licensed x.withoutFragment y.withoutFragment
  | _ => False

def Compares (p : Purpose) (m : Method) (x y : Components) (answer : Bool) : Prop :=
  ∃ a, ComparisonKey m (p.view x) a ∧
  ∃ b, ComparisonKey m (p.view y) b ∧ (answer = true ↔ a = b ∨ Alias m a b)

structure RelativeTo where
  base : String
  ref : String

/-- Each input is resolved in its own context, even if the texts agree. -/
def ComparesRefs (p : Purpose) (m : Method) (x y : RelativeTo) (answer : Bool) : Prop :=
  ∃ a, Resolves x.base x.ref a ∧ ∃ b, Resolves y.base y.ref b ∧ Compares p m a b answer

def SameDocument (base ref : String) : Prop :=
  ∃ c, Resolves base ref c ∧ c.withoutFragment = (split base).withoutFragment

theorem SameDocument.fragment (b : Absolute base) (h : Fragment payload) :
    SameDocument base ("#" ++ payload) := ⟨_,Resolves.fragment b h,rfl⟩

/-- §4.4. A local action has no retrieval target. A remote action
passes only the primary URI to the protocol. -/
inductive Retrieval (base ref : String) : Option Components → Prop where
  | localRef : SameDocument base ref → Retrieval base ref none
  | remote : Resolves base ref c → c.withoutFragment ≠ (split base).withoutFragment →
      Retrieval base ref (some c.withoutFragment)

theorem Retrieval.no_fragment (h : Retrieval base ref (some c)) : c.fragment = none := by
  cases h
  rfl

theorem Retrieval.local_only (h : Retrieval base ref out) (same : SameDocument base ref) :
    out = none := by
  cases h with
  | localRef => rfl
  | remote r ne =>
    obtain ⟨_,r',eq⟩ := same
    exact (ne (r.unique r' ▸ eq)).elim

end Uri
