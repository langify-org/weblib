import Uri.Names
import UriDecide.Parse
import UriDecide.Octets

namespace Uri

def schemeName (s : String) : Bool :=
  Abnf.check grammar "scheme" 64 (by decide +kernel) (s.toList.map Char.toNat) && s.toLower == s

theorem schemeName_iff : schemeName s ↔ SchemeName s := by
  simp only [schemeName, Bool.and_eq_true, beq_iff_eq, Abnf.check_iff]
  rfl

def checkScheme (registry : Registry) (raw : String) : Option Components := do
  guard (isUri raw)
  let c := split raw
  let name ← c.scheme
  let t := {c.withoutFragment with scheme := some name.toLower}
  guard (schemeName name.toLower && isAbsolute t.render)
  let accept ← registry name.toLower
  guard (accept t)
  return t

theorem checkScheme_iff : checkScheme r raw = some t ↔ Admitted r raw t := by
  simp [checkScheme, Admitted, guard, Option.bind_eq_some_iff, isUri_iff,
    schemeName_iff, isAbsolute_iff, and_assoc]
  grind

def completeSuffix (ctx : Hint) (raw : String) : Option String := do
  guard (ctx.base.isNone && !ctx.durable)
  guard (Abnf.check grammar "relative-ref" 64 (by decide +kernel) (raw.toList.map Char.toNat))
  let c := split raw
  guard (c.authority.isNone && !c.path.isEmpty && c.path.toList.head? != some '/')
  let result ← ctx.guess raw
  guard (isUri result)
  return result

theorem completeSuffix_iff : completeSuffix ctx raw = some result ↔ Completes ctx raw result := by
  simp [completeSuffix, Completes, guard, Option.bind_eq_some_iff, Abnf.check_iff,
    isUri_iff, and_assoc]
  intros; rfl

def agreed (xs : List String) : Option String :=
  match xs with
  | [] => none
  | x :: rest => if rest.all (· == x) then some x else none

theorem agreed_iff : agreed xs = some x ↔ x ∈ xs ∧ ∀ y ∈ xs, y = x := by
  cases xs <;> simp [agreed] <;> grind

def meaning (media : Interpret) (types : List String) (frag : String) : Option String :=
  if isFragment frag then agreed (types.filterMap (fun t => media t frag)) else none

theorem meaning_iff : meaning media ts f = some x ↔ Meaning media ts f x := by
  simp [meaning, Meaning, isFragment_iff, agreed_iff, List.mem_filterMap]
  grind

def labelOk (s : String) : Bool :=
  let good := fun c : Char => c.isAlpha || c.isDigit
  s.toList.head?.any good && s.toList.getLast?.any good &&
    s.toList.all fun c => good c || c == '-'

theorem labelOk_iff : labelOk s ↔ Label s := by
  simp [labelOk, Label, AlphaNum, Option.any_eq_true, and_assoc]

def dnsName (s : String) : Bool :=
  s.length ≤ 255 && !(labels s).isEmpty && (labels s).all labelOk

theorem dnsName_iff : dnsName s ↔ DnsName s := by
  simp [dnsName, DnsName, labelOk_iff, and_assoc]

def forDns (idna : Idna) (raw : String) : Option Destination := do
  match ← classify raw with
  | .ipv4 => return .v4 raw
  | .ipv6 => return .v6 (literalBody raw).toLower
  | .future => return .unsupported
  | .name =>
    let ascii ← idna (← Percent.decode raw)
    guard (dnsName ascii)
    return .dns ascii

private theorem kinds {P : HostKind → Prop} :
    (∃ k, P k) ↔ P .ipv4 ∨ P .ipv6 ∨ P .future ∨ P .name := by
  constructor
  · rintro ⟨(_|_|_|_),h⟩ <;> simp [h]
  · rintro (h|h|h|h) <;> exact ⟨_,h⟩

theorem forDns_iff : forDns idna raw = some d ↔ ForDns idna raw d := by
  cases d <;> simp [forDns, ForDns, guard, Option.bind_eq_some_iff, classify_iff, kinds,
    dnsName_iff, RegisteredText, Percent.decode_iff]

end Uri
