import Uri.Layout
import Abnf.Decimal

/-! RFC 3986 §3.2. Port text is unbounded and may be present but empty.
An IP literal includes brackets, even when there is no port. -/
namespace Uri
open Abnf

/-- The grammar permits an empty port. Any other spelling gives a
decimal value independently of the transport's port range. -/
theorem port_iff : Part "port" s ↔ s = "" ∨ ∃ n, Decimal.Represents s n := by
  unfold Part Spells Matches
  rw [Derives.ref_iff (e := .rep 0 none (.ref "digit")) (by rfl)]
  exact Decimal.star_iff (by rfl)

structure Authority where
  user : Option String
  host : String
  port : Option String
  deriving Repr, DecidableEq

namespace Authority

def userPart : Option String → String
  | none => ""
  | some x => x ++ "@"

def render (a : Authority) : String := userPart a.user ++ (a.host ++ marked ":" a.port)

structure Fields (a : Authority) : Prop where
  user : Optional "userinfo" a.user
  host : Part "host" a.host
  port : Optional "port" a.port

def Describes (s : String) (a : Authority) := Fields a ∧ a.render = s

private abbrev userExpr : Expr := .rep 0 (some 1) (.seq (.ref "userinfo") (.range 64 64))

private theorem user_iff : Spells userExpr s ↔ ∃ u, Optional "userinfo" u ∧ userPart u = s := by
  rw [Spells.opt, Spells.seq]
  constructor
  · rintro (rfl | ⟨x,_,hx,atSign,rfl⟩)
    · exact ⟨none,trivial,rfl⟩
    · obtain rfl := (Spells.char '@').mp atSign
      exact ⟨some x,hx,rfl⟩
  · rintro ⟨_|u,h,rfl⟩
    · exact .inl rfl
    · exact .inr ⟨u,"@",h,(Spells.char '@').mpr rfl,rfl⟩

theorem grammar_iff : Part "authority" s ↔ ∃ a, Describes s a := by
  rw [Spells.rule (body := .seq userExpr (.seq (.ref "host")
        (.rep 0 (some 1) (.seq (.range 58 58) (.ref "port"))))) (by rfl), Spells.seq]
  constructor
  · rintro ⟨_,_,user,tail,rfl⟩
    obtain ⟨u,hu,rfl⟩ := user_iff.mp user
    obtain ⟨host,_,hh,port,rfl⟩ := Spells.seq.mp tail
    obtain ⟨p,hp,rfl⟩ := (Spells.flagged ':').mp port
    exact ⟨⟨u,host,p⟩,⟨hu,hh,hp⟩,rfl⟩
  · rintro ⟨⟨u,h,p⟩,⟨hu,hh,hp⟩,rfl⟩
    exact ⟨_,_,user_iff.mpr ⟨u,hu,rfl⟩,
      Spells.seq.mpr ⟨h,_,hh,(Spells.flagged ':').mpr ⟨p,hp,rfl⟩,rfl⟩,rfl⟩

theorem literal_iff : Part "ip-literal" s ↔
    ∃ t, (Part "ipv6address" t ∨ Part "ipvfuture" t) ∧ s = "[" ++ t ++ "]" := by
  rw [Spells.rule (body := .seq (.range 91 91) (.seq (.alt (.ref "ipv6address")
      (.ref "ipvfuture")) (.range 93 93))) (by rfl), Spells.seq]
  constructor
  · rintro ⟨_,_,start,tail,rfl⟩
    obtain ⟨t,_,h,stop,rfl⟩ := Spells.seq.mp tail
    obtain rfl := (Spells.char '[').mp start
    obtain rfl := (Spells.char ']').mp stop
    exact ⟨t, Spells.choice.mp h, String.append_assoc.symm⟩
  · rintro ⟨t,h,rfl⟩
    exact ⟨"[",t ++ "]",(Spells.char '[').mpr rfl,
      Spells.seq.mpr ⟨_,"]",Spells.choice.mpr h,(Spells.char ']').mpr rfl,rfl⟩,String.append_assoc.symm⟩

theorem host_iff : Part "host" s ↔
    (Part "ip-literal" s ∨ Part "ipv4address" s) ∨ Part "reg-name" s := by
  rw [Spells.rule (body := .alt (.alt (.ref "ip-literal") (.ref "ipv4address"))
    (.ref "reg-name")) (by rfl), Spells.choice, Spells.choice]
  rfl

/-- The first literal '@' ends user information. A colon in brackets is
part of the host. Only the tail after the closing bracket may name a port. -/
private def hostPort (s : String) : String × Option String :=
  match cut ']' s with
  | (_,none) => cut ':' s
  | (left,some tail) => (left ++ "]", (cut ':' tail).2)

def split (s : String) : Authority :=
  let (front, back) := cut '@' s
  let (host, port) := hostPort (back.getD front)
  ⟨if back.isSome then some front else none, host, port⟩

private theorem plain {h : String} (colon : ':' ∉ h.toList) (bracket : ']' ∉ h.toList)
    (hp : Optional "port" p) : hostPort (h ++ marked ":" p) = (h,p) := by
  have no : ']' ∉ (h ++ marked ":" p).toList := by
    cases p with
    | none => simpa [marked]
    | some x =>
      have hx : ']' ∉ x.toList := Spells.excludesChar (name := "port") (by decide +kernel) hp
      simp [marked,bracket,hx]
  rw [hostPort, cut_absent no]
  exact cut_marked colon p

private theorem host_port (hh : Part "host" h) (hp : Optional "port" p) :
    hostPort (h ++ marked ":" p) = (h,p) := by
  rcases host_iff.mp hh with (lit | ip) | reg
  · obtain ⟨t,hv,rfl⟩ := literal_iff.mp lit
    have no : ']' ∉ t.toList := by
      rcases hv with v|v <;> refine Spells.excludesChar ?_ v <;> decide +kernel
    have close : ']' ∉ ("[" ++ t).toList := by simp [no]
    have rest : cut ':' (marked ":" p) = ("",p) := by
      simpa only [String.empty_append, show String.singleton ':' = ":" from rfl] using cut_marked (d := ':') (x := "") (by decide) p
    rw [hostPort, show "]" = String.singleton ']' from rfl, cut_mark close]
    simp [rest]
  · exact plain (Spells.excludesChar (by decide +kernel) ip)
      (Spells.excludesChar (by decide +kernel) ip) hp
  · exact plain (Spells.excludesChar (by decide +kernel) reg)
      (Spells.excludesChar (by decide +kernel) reg) hp

theorem Fields.split_render (ha : Fields a) : split a.render = a := by
  obtain ⟨u,h,p⟩ := a
  obtain ⟨hu,hh,hp⟩ := ha
  dsimp only at hu hh hp
  have tail := host_port hh hp
  cases u with
  | none =>
    have no : '@' ∉ (h ++ marked ":" p).toList := by
      have x : '@' ∉ h.toList := Spells.excludesChar (by decide +kernel) hh
      cases p with
      | none => simpa [marked]
      | some v =>
        have y : '@' ∉ v.toList := Spells.excludesChar (name := "port") (by decide +kernel) hp
        simp [marked,x,y]
    simp [split, render, userPart, cut_absent no, tail]
  | some u =>
    have x : '@' ∉ u.toList := Spells.excludesChar (name := "userinfo") (by decide +kernel) hu
    have mark := cut_mark x (h ++ marked ":" p)
    simp only [split,render,userPart,show "@" = String.singleton '@' from rfl,mark]
    simp [tail]

theorem split_iff (h : Part "authority" s) : split s = a ↔ Describes s a := by
  constructor
  · rintro rfl
    obtain ⟨b,hb,rfl⟩ := grammar_iff.mp h
    rw [hb.split_render]
    exact ⟨hb,rfl⟩
  · rintro ⟨ha,rfl⟩
    exact ha.split_render

end Authority

inductive HostKind where
  | ipv4 | ipv6 | future | name
  deriving DecidableEq, Repr

def literalBody (host : String) := String.ofList (host.toList.drop 1).dropLast

theorem literalBody_brackets (t : String) : literalBody ("[" ++ t ++ "]") = t := by
  simp [literalBody]

/-- §3.2.2. Dotted decimal takes precedence even when it would also
satisfy reg-name. Only bracketed literals can select an IP version. -/
def Classifies (s : String) : HostKind → Prop
  | .ipv4 => Part "ipv4address" s
  | .ipv6 => Part "ip-literal" s ∧ Part "ipv6address" (literalBody s)
  | .future => Part "ip-literal" s ∧ ¬ Part "ipv6address" (literalBody s)
  | .name => Part "reg-name" s ∧ ¬ Part "ipv4address" s

theorem Classifies.future (h : Classifies s .future) : Part "ipvfuture" (literalBody s) := by
  obtain ⟨t,v,rfl⟩ := Authority.literal_iff.mp h.1
  rw [literalBody_brackets]
  exact v.resolve_left (by simpa only [literalBody_brackets] using h.2)

theorem literal_disjoint (h : Part "ip-literal" s) :
    ¬ Part "ipv4address" s ∧ ¬ Part "reg-name" s := by
  obtain ⟨t,_,rfl⟩ := Authority.literal_iff.mp h
  have openBracket : '[' ∈ ("[" ++ t ++ "]").toList := by simp
  constructor <;> intro other <;>
    exact Spells.excludesChar (c := '[') (by decide +kernel) other openBracket

end Uri
