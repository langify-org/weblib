import Http.References
import HttpLean.ContentLocation

/-! RFC 9110 §§10.1.3, 10.2.2. Check source disclosure or resolve
a single Location against the effective target. -/
namespace Http

namespace Referer

def valid := ContentLocation.valid

theorem valid_iff : valid s ↔ Syntax s := ContentLocation.valid_iff

def resolve := ContentLocation.resolve

theorem resolve_iff : resolve t raw = some u ↔ Resolves t raw u := ContentLocation.resolve_iff

def clean (raw : String) :=
  valid raw && (Uri.split raw).authority.all fun a => (parseHost a).isSome

theorem clean_iff : clean s ↔ Clean s := by
  simp [clean, Clean, valid_iff, Option.all_eq_true, Option.isSome_iff_exists, parseHost_iff]

def Context.producer (c : Context) (field : Option String) :=
  field.all fun s =>
    clean s && (c.hasSource || s == "about:blank") &&
      !(c.sourceSecure && c.targetHttp && !c.targetSecure)

theorem Context.producer_iff : Context.producer c f ↔ Context.Producer c f := by
  cases f <;> simp [producer, Producer, clean_iff]
  grind

def Context.advice (c : Context) (field : Option String) :=
  field.isNone || !c.sourceSecure || c.sameOrigin || c.sourceAllows

theorem Context.advice_iff : Context.advice c f ↔ Context.Advice c f := by
  simp [advice, Advice]
  grind

def truncates (source sent : Uri.Components) (a b : Origin) :=
  a == b && sent.fragment.isNone && decide (sent.path.toList <+: source.path.toList) &&
  sent.query.all (fun q => source.query.any fun r => decide (q.toList <+: r.toList))

theorem truncates_iff : truncates s t a b ↔ Truncates s t a b := by
  cases h : t.query <;> cases k : s.query <;> simp [truncates, Truncates, h, k, and_assoc]

def forwards (source target : Origin) (before after : Option String) :=
  source.scheme != target.scheme || source.host != target.host || before == after

theorem forwards_iff : forwards a b x y ↔ Forwards a b x y := by
  simp [forwards, Forwards]
  grind

end Referer

def redirection (n : Nat) := 300 ≤ n && n < 400

theorem redirection_iff : redirection n ↔ Redirection n := by simp [redirection, Redirection]

namespace Location

def valid := Uri.isReference

theorem valid_iff : valid s ↔ Syntax s := Uri.isReference_iff

def field (fs : Fields) :=
  match values "location" fs with
  | [s] => checked (valid s) s
  | _ => none

theorem field_iff : field fs = some s ↔ Field fs s := by
  simp only [Field, ← values_iff, field]
  split <;> simp_all [checked_iff, valid_iff] <;> grind

def inheritFragment (status : Nat) (original : Option String) (uri : Uri.Components) :=
  if redirection status && uri.fragment.isNone then {uri with fragment := original} else uri

theorem inheritFragment_iff : inheritFragment n f u = v ↔ Inherits n f u v := by
  by_cases h : Redirection n <;> cases k : u.fragment <;>
    simp [inheritFragment, Inherits, redirection_iff, h, k] <;> exact eq_comm

def resolve (base : String) (original : Option String) (status : Nat) (raw : String) :=
  (Uri.resolve base raw).map (inheritFragment status original)

theorem resolve_iff : resolve b f n s = some v ↔ Resolves b f n s v := by
  simp [resolve, Resolves, Option.map_eq_some_iff, Uri.resolve_iff, inheritFragment_iff]

def interpret (status : Nat) : Relation :=
  if status == 201 then .created else if redirection status then .preferredTarget else .other

theorem interpret_iff : interpret n = r ↔ Interprets n r := by
  cases r <;> simp [interpret, Interprets, redirection_iff, Redirection] <;> grind

def specific (status : Nat) (uri : Uri.Components) := status != 201 || uri.fragment.isNone

theorem specific_iff : specific n u ↔ Specific n u := by
  simp [specific, Specific]
  grind

end Location
end Http
