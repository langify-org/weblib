import Uri.Grammar
import Uri.Components
import Abnf.Characters

/-!
# Component boundaries in RFC 3986 §§3–4

The contract below uses derivations of individual ABNF rules. It makes
no reference to a splitting procedure. In particular the path language
depends on both the scheme and the presence of an authority.
-/
namespace Uri
open Abnf

def Spells (e : Expr) (s : String) : Prop := Matches grammar e s.toList

def Part (name : String) := Spells (.ref name)

def Optional (name : String) : Option String → Prop
  | none => True
  | some value => Part name value

def Hierarchy (hasScheme : Bool) (auth : Option String) (path : String) : Prop :=
  match auth with
  | some a => Part "authority" a ∧ Part "path-abempty" path
  | none => Part "path-absolute" path ∨
      Part (if hasScheme then "path-rootless" else "path-noscheme") path ∨
      Part "path-empty" path

structure Layout (c : Components) : Prop where
  scheme : Optional "scheme" c.scheme
  hier : Hierarchy c.scheme.isSome c.authority c.path
  query : Optional "query" c.query
  fragment : Optional "fragment" c.fragment

def Partition (s : String) (c : Components) : Prop := Layout c ∧ c.render = s

namespace Spells

theorem rule (h : grammar.lookup name = some body) :
    Part name s ↔ Spells body s := Derives.ref_iff h

theorem choice : Spells (.alt a b) s ↔ Spells a s ∨ Spells b s := Derives.alt_iff

theorem seq : Spells (.seq a b) s ↔
    ∃ u v, Spells a u ∧ Spells b v ∧ u ++ v = s := by
  unfold Spells
  rw [Matches.seq_iff]
  constructor
  · rintro ⟨u,v,hu,hv,h⟩
    exact ⟨.ofList u,.ofList v, by simpa, by simpa, by rw [← String.ofList_append,h]; simp⟩
  · rintro ⟨u,v,hu,hv,rfl⟩
    exact ⟨_, _, hu, hv, String.toList_append.symm⟩

theorem char (c : Char) : Spells (.range c.toNat c.toNat) s ↔ s = String.singleton c := by
  rw [Spells, Matches.char_iff, ← String.toList_inj (s₁ := s)]
  simp

theorem opt : Spells (.rep 0 (some 1) e) s ↔ s = "" ∨ Spells e s := by
  unfold Spells Matches
  rw [Derives.rep_iff]
  constructor
  · rintro ⟨parts, _, hi, all, eq⟩
    have len := hi 1 rfl
    rcases parts with _ | ⟨x, _|⟨y,ys⟩⟩
    · left
      simpa using eq.symm
    · right
      simp at eq
      exact eq ▸ all _ List.mem_cons_self
    · simp at len
  · rintro (rfl | h)
    · exact ⟨[], by simp, by simp, by simp, rfl⟩
    · exact ⟨[_], by simp, by simp, by simpa using h, by simp⟩

theorem flagged (c : Char) :
    Spells (.rep 0 (some 1) (.seq (.range c.toNat c.toNat) (.ref key))) s ↔
    ∃ x, Optional key x ∧ marked (String.singleton c) x = s := by
  rw [opt, seq]
  constructor
  · rintro (rfl | ⟨_,v,h,hv,rfl⟩)
    · exact ⟨none, trivial, rfl⟩
    · obtain rfl := (char c).mp h
      exact ⟨some v, hv, rfl⟩
  · rintro ⟨_|v,h,rfl⟩
    · exact .inl rfl
    · exact .inr ⟨_,_, (char c).mpr rfl,h,rfl⟩

theorem excludesChar {c : Char} {name : String} {s : String}
    (cert : excludes grammar c.toNat 64 (.ref name) = true) (h : Part name s) : c ∉ s.toList :=
  fun mem => excludes_sound cert h (List.mem_map_of_mem mem)

end Spells

namespace Layout

private abbrev slash : Expr := .range 47 47
private abbrev optMark (n : Nat) (key : String) : Expr :=
  .rep 0 (some 1) (.seq (.range n n) (.ref key))

private theorem network_iff : Part "network" s ↔
    ∃ a p, Part "authority" a ∧ Part "path-abempty" p ∧ "//" ++ a ++ p = s := by
  rw [Spells.rule (body := .seq (.seq slash slash) (.seq (.ref "authority") (.ref "path-abempty")))
        (by rfl), Spells.seq]
  constructor
  · rintro ⟨u,v,hu,hv,rfl⟩
    obtain ⟨_,_,h,k,rfl⟩ := Spells.seq.mp hu
    obtain ⟨a,p,ha,hp,rfl⟩ := Spells.seq.mp hv
    obtain rfl := (Spells.char '/').mp h
    obtain rfl := (Spells.char '/').mp k
    exact ⟨a,p,ha,hp, String.append_assoc⟩
  · rintro ⟨a,p,ha,hp,rfl⟩
    rw [String.append_assoc]
    have h : Spells slash "/" := (Spells.char '/').mpr rfl
    exact ⟨"//",_,Spells.seq.mpr ⟨"/","/",h,h,rfl⟩, Spells.seq.mpr ⟨_,_,ha,hp,rfl⟩,rfl⟩

private theorem hier_iff (absolute : Bool) :
    Part (if absolute then "hier-part" else "relative-part") s ↔
    ∃ a p, Hierarchy absolute a p ∧ marked "//" a ++ p = s := by
  have defn : grammar.lookup (if absolute then "hier-part" else "relative-part") =
      some (.alt (.alt (.alt (.ref "network") (.ref "path-absolute"))
        (.ref (if absolute then "path-rootless" else "path-noscheme"))) (.ref "path-empty")) := by
    cases absolute <;> rfl
  rw [Spells.rule defn, Spells.choice, Spells.choice, Spells.choice]
  constructor
  · rintro (((net | p) | p) | p)
    · obtain ⟨a,p,h,k,rfl⟩ := network_iff.mp net
      exact ⟨some a,p,⟨h,k⟩,rfl⟩
    · exact ⟨none,s,.inl p, String.empty_append⟩
    · exact ⟨none,s,.inr (.inl p), String.empty_append⟩
    · exact ⟨none,s,.inr (.inr p), String.empty_append⟩
  · rintro ⟨_|a,p,h,rfl⟩
    · simp only [marked, String.empty_append]
      rcases h with a|b|c
      · exact .inl (.inl (.inr a))
      · exact .inl (.inr b)
      · exact .inr c
    · exact .inl (.inl (.inl (network_iff.mpr ⟨a,p,h.1,h.2,rfl⟩)))

private theorem question : Spells (optMark 63 "query") s ↔
    ∃ q, Optional "query" q ∧ marked "?" q = s := Spells.flagged '?'

private theorem hash : Spells (optMark 35 "fragment") s ↔
    ∃ f, Optional "fragment" f ∧ marked "#" f = s := Spells.flagged '#'

private theorem absolute_iff : Absolute s ↔
    ∃ sch a p q, Part "scheme" sch ∧ Hierarchy true a p ∧ Optional "query" q ∧
      sch ++ ":" ++ (marked "//" a ++ p) ++ marked "?" q = s := by
  change Part "absolute-uri" s ↔ _
  rw [Spells.rule (body := .seq (.ref "scheme") (.seq (.range 58 58)
    (.seq (.ref "hier-part") (optMark 63 "query")))) (by rfl), Spells.seq]
  constructor
  · rintro ⟨sch,_,hs,rest,rfl⟩
    obtain ⟨_,_,colon,tail,rfl⟩ := Spells.seq.mp rest
    obtain rfl := (Spells.char ':').mp colon
    obtain ⟨_,_,h,k,rfl⟩ := Spells.seq.mp tail
    obtain ⟨a,p,hap,rfl⟩ := (hier_iff true).mp h
    obtain ⟨q,hq,rfl⟩ := question.mp k
    exact ⟨sch,a,p,q,hs,hap,hq,by simp [String.append_assoc]⟩
  · rintro ⟨sch,a,p,q,hs,hap,hq,rfl⟩
    refine ⟨sch, ":" ++ ((marked "//" a ++ p) ++ marked "?" q), hs, Spells.seq.mpr
      ⟨":",_,(Spells.char ':').mpr rfl, Spells.seq.mpr
      ⟨_,_,(hier_iff true).mpr ⟨a,p,hap,rfl⟩, question.mpr ⟨q,hq,rfl⟩,rfl⟩,rfl⟩,?_⟩
    simp [String.append_assoc]

theorem syntax_iff : Syntax s ↔ ∃ c, Partition s c ∧ c.scheme.isSome := by
  change Part "uri" s ↔ _
  rw [Spells.rule (body := .seq (.ref "absolute-uri") (optMark 35 "fragment")) (by rfl), Spells.seq]
  constructor
  · rintro ⟨_,_,main,frag,rfl⟩
    obtain ⟨sch,a,p,q,hs,hap,hq,rfl⟩ := absolute_iff.mp main
    obtain ⟨f,hf,rfl⟩ := hash.mp frag
    exact ⟨⟨some sch,a,p,q,f⟩, ⟨⟨hs,hap,hq,hf⟩,rfl⟩,rfl⟩
  · rintro ⟨⟨_|sch,a,p,q,f⟩,⟨⟨hs,hap,hq,hf⟩,rfl⟩,present⟩
    · contradiction
    exact ⟨_,_,absolute_iff.mpr ⟨sch,a,p,q,hs,hap,hq,rfl⟩, hash.mpr ⟨f,hf,rfl⟩,rfl⟩

theorem relative_iff : Part "relative-ref" s ↔ ∃ c, Partition s c ∧ c.scheme = none := by
  rw [Spells.rule (body := .seq (.ref "relative-part")
    (.seq (optMark 63 "query") (optMark 35 "fragment"))) (by rfl), Spells.seq]
  constructor
  · rintro ⟨_,_,h,tail,rfl⟩
    obtain ⟨a,p,hap,rfl⟩ := (hier_iff false).mp h
    obtain ⟨_,_,query,frag,rfl⟩ := Spells.seq.mp tail
    obtain ⟨q,hq,rfl⟩ := question.mp query
    obtain ⟨f,hf,rfl⟩ := hash.mp frag
    exact ⟨⟨none,a,p,q,f⟩, ⟨⟨trivial,hap,hq,hf⟩,
      by simp [Components.render, schemePart, String.append_assoc]⟩,rfl⟩
  · rintro ⟨⟨sch,a,p,q,f⟩,⟨⟨_,hap,hq,hf⟩,rfl⟩,eq⟩
    change sch = none at eq
    subst sch
    exact ⟨_,_,(hier_iff false).mpr ⟨a,p,hap,rfl⟩,
      Spells.seq.mpr ⟨_,_,question.mpr ⟨q,hq,rfl⟩, hash.mpr ⟨f,hf,rfl⟩,rfl⟩,
      by simp [Components.render, schemePart, String.append_assoc]⟩

theorem reference_iff : Reference s ↔ ∃ c, Partition s c := by
  change Part "uri-reference" s ↔ _
  rw [Spells.rule (body := .alt (.ref "uri") (.ref "relative-ref")) (by rfl), Spells.choice]
  change Syntax s ∨ Part "relative-ref" s ↔ _
  rw [syntax_iff, relative_iff]
  constructor
  · rintro (⟨c,h,_⟩|⟨c,h,_⟩) <;> exact ⟨c,h⟩
  · rintro ⟨c,h⟩
    cases eq : c.scheme with
    | none => exact .inr ⟨c,h,eq⟩
    | some => exact .inl ⟨c,h,by simp [eq]⟩

theorem absolute_layout : Absolute s ↔ ∃ c, Partition s c ∧ c.scheme.isSome ∧ c.fragment = none := by
  rw [absolute_iff]
  constructor
  · rintro ⟨sch,a,p,q,hs,hap,hq,rfl⟩
    exact ⟨⟨some sch,a,p,q,none⟩, ⟨⟨hs,hap,hq,trivial⟩, by simp [Components.render, schemePart, marked]⟩,
      rfl,rfl⟩
  · rintro ⟨⟨_|sch,a,p,q,f⟩,⟨⟨hs,hap,hq,_⟩,rfl⟩,present,eq⟩
    · contradiction
    change f = none at eq
    subst f
    exact ⟨sch,a,p,q,hs,hap,hq,by simp [Components.render, schemePart, marked]⟩

private theorem hierarchy_part (h : Hierarchy b a p) :
    Part (if b then "hier-part" else "relative-part") (marked "//" a ++ p) :=
  (hier_iff b).mpr ⟨a,p,h,rfl⟩

theorem hier_no_mark (h : Hierarchy b a p) :
    '#' ∉ (marked "//" a ++ p).toList ∧ '?' ∉ (marked "//" a ++ p).toList := by
  have hp := hierarchy_part h
  cases b <;> constructor <;> refine Spells.excludesChar ?_ hp <;> decide +kernel

end Layout
end Uri
