import Uri.Normalization
import UriDecide.Octets
import UriDecide.Parse

namespace Uri

theorem mapM_iff {f : α → Option β} {R : α → β → Prop}
    (h : ∀ {a b}, f a = some b ↔ R a b) :
    Option.mapM f x = some y ↔ Option.Rel R x y := by
  cases x <;> cases y <;> simp [Option.map_eq_some_iff, h]

def portKey (p : Option Profile) (port : Option String) : Option String :=
  match p, port with
  | some rule, some s =>
    if s.isEmpty || ((Abnf.Decimal.parse s).isSome && Abnf.Decimal.parse s == rule.defaultPort) then none else port
  | _, _ => port

theorem portKey_iff : portKey p x = y ↔ PortKey p x y := by
  cases p <;> cases x <;> cases y <;> simp [portKey, PortKey, Elide, ← Abnf.Decimal.parse_iff]
  all_goals grind [Option.isSome_iff_exists]

def authorityKey (p : Option Profile) (s : String) : Option String := do
  let a ← parseAuthority s
  let u ← Option.mapM (Percent.normalize false) a.user
  let h ← Percent.normalize true a.host
  let port := portKey p a.port
  return Authority.render ⟨u,hostKey p h u port,port⟩

theorem authorityKey_iff : authorityKey p s = some t ↔ AuthorityKey p s t := by
  simp only [authorityKey, AuthorityKey, bind, Option.bind_eq_some_iff, parseAuthority_iff,
    mapM_iff Percent.normalize_iff, Percent.normalize_iff, ← portKey_iff]
  simp [eq_comm (a := t)]

def key (rules : Profiles) (c : Components) : Option Components := do
  let p := profileFor rules c
  let authority ← Option.mapM (authorityKey p) c.authority
  let path ← Percent.normalize false c.path
  let query ← Option.mapM (Percent.normalize false) c.query
  let fragment ← Option.mapM (Percent.normalize false) c.fragment
  return ⟨c.scheme.map String.toLower,authority,pathKey p c.authority.isSome path,query,fragment⟩

theorem key_iff : key rules c = some k ↔ NormalForm rules c k := by
  simp only [key, bind, Option.bind_eq_some_iff, mapM_iff authorityKey_iff,
    mapM_iff Percent.normalize_iff, Percent.normalize_iff]
  constructor
  · rintro ⟨_,a,_,p,_,q,_,f,e⟩
    cases e
    exact ⟨rfl,a,⟨_,p,rfl⟩,q,f⟩
  · rintro ⟨sch,a,⟨_,p,eq⟩,q,f⟩
    exact ⟨_,a,_,p,_,q,_,f,congrArg some (Components.ext sch.symm rfl eq.symm rfl rfl)⟩

def normalize (rules : Profiles) (s : String) : Option Components :=
  if isUri s then key rules (split s) else none

theorem normalize_iff : normalize rules s = some k ↔ Normalizes rules s k := by
  simp [normalize, Normalizes, isUri_iff, key_iff]

theorem NormalForm.unique (a : NormalForm rules c k) (b : NormalForm rules c l) : k = l :=
  Option.some.inj ((key_iff.mpr a).symm.trans (key_iff.mpr b))

end Uri
