import Http.Grammar
import Std.Data.TreeSet.Lemmas

/-! Detect duplicate keys without quadratic rescanning, for both
field lines (§5.3) and parameters (§8.3.1). -/

namespace Http

private def fresh (seen : Std.TreeSet Octets) : List Octets → Bool
  | [] => true
  | k :: ks => if seen.contains k then false else fresh (seen.insert k) ks

private theorem fresh_iff (seen : Std.TreeSet Octets) (keys : List Octets) :
    fresh seen keys ↔ keys.Nodup ∧ ∀ k ∈ keys, k ∉ seen := by
  induction keys generalizing seen with
  | nil => simp [fresh]
  | cons k ks ih =>
    rw [fresh]
    split <;> simp_all [Std.TreeSet.contains_iff_mem, Std.TreeSet.mem_insert]
    grind

def distinctNames (keys : List Octets) := fresh ∅ keys

theorem distinctNames_iff : distinctNames keys ↔ keys.Nodup := by
  simp [distinctNames, fresh_iff]

end Http
