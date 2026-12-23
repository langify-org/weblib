import Uri.Partition
import Uri.Authority

/-! Parse and construct a generic URI reference. Construction rejects
layouts which could serialize to a different partition, such as a
scheme-less first path segment containing a colon. -/
namespace Uri

def parse (s : String) : Option Components := if isReference s then some (split s) else none

theorem parse_iff : parse s = some c ↔ Partition s c := by
  unfold parse
  split
  · rename_i h
    rw [Option.some.injEq]; exact split_iff (isReference_iff.mp h)
  · rename_i h
    exact iff_of_false (by simp) (fun p => h (isReference_iff.mpr p.reference))

def build (c : Components) : Option String :=
  if parse c.render = some c then some c.render else none

theorem build_iff : build c = some s ↔ Partition s c := by
  simp [build, parse_iff, Partition]

theorem parse_build (h : build c = some s) : parse s = some c := parse_iff.mpr (build_iff.mp h)

theorem build_parse (h : parse s = some c) : build c = some s := build_iff.mpr (parse_iff.mp h)

def parseAuthority (s : String) : Option Authority :=
  if Abnf.check grammar "authority" 64 (by decide +kernel) (s.toList.map Char.toNat)
  then some (Authority.split s) else none

theorem parseAuthority_iff : parseAuthority s = some a ↔ Authority.Describes s a := by
  unfold parseAuthority
  split
  · rename_i h
    rw [Option.some.injEq]
    exact Authority.split_iff (Abnf.check_iff.mp h)
  · rename_i h
    exact iff_of_false (by simp) (fun p => h (Abnf.check_iff.mpr (Authority.grammar_iff.mpr ⟨_,p⟩)))

open Abnf in
def classify (s : String) : Option HostKind :=
  let codes := s.toList.map Char.toNat
  if check grammar "ipv4address" 64 (by decide +kernel) codes then some .ipv4
  else if check grammar "ip-literal" 64 (by decide +kernel) codes then
    if check grammar "ipv6address" 64 (by decide +kernel) ((literalBody s).toList.map Char.toNat)
    then some .ipv6 else some .future
  else if check grammar "reg-name" 64 (by decide +kernel) codes then some .name
  else none

private theorem part_iff {s : String} {cert : Abnf.Covered grammar name n} :
    Abnf.check grammar name n cert (s.toList.map Char.toNat) ↔ Part (Abnf.canonical name) s :=
  Abnf.check_iff

theorem classify_iff : classify s = some k ↔ Classifies s k := by
  have disjoint := @literal_disjoint s
  unfold classify
  dsimp only
  repeat' split
  all_goals
    simp only [part_iff, show Abnf.canonical "ipv4address" = "ipv4address" from rfl,
      show Abnf.canonical "ip-literal" = "ip-literal" from rfl,
      show Abnf.canonical "ipv6address" = "ipv6address" from rfl,
      show Abnf.canonical "reg-name" = "reg-name" from rfl] at *
    cases k <;> simp only [Classifies] <;> grind

end Uri
