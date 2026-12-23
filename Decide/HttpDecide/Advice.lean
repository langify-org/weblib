import HttpDecide.Lexical
import HttpDecide.Quoted
import HttpDecide.Comment

/-!
# Sender checks for the common productions
RFC 9110 §§5.6.3–5.6.5. A valid recipient spelling need not be a
conforming sender spelling. The preferred style is more restrictive
still. Run these checks only at the corresponding grammar positions.
-/

namespace Http

def Space.canSend (k : Space) (s : Octets) : Bool :=
  k.check s && (k != .bad || s.isEmpty)

theorem Space.canSend_iff {k : Space} : k.canSend s ↔ k.Sends s := by
  cases k <;> simp [canSend, Sends, check_iff]

def Space.preferred (site : Space.Site) (k : Space) (s : Octets) : Bool :=
  k.canSend s && match k, site with
    | .bad, _ => true
    | .required, _ | .optional, .readable => s == [32]
    | .optional, .compact => s.isEmpty
    | .optional, .overwrite old => s.isEmpty || s.length == old.length

theorem Space.preferred_iff : Space.preferred site k s ↔ Space.Preferred site k s := by
  cases k <;> cases site <;> simp [preferred, Preferred, canSend_iff]

private def preferredText (text : UInt8 → Bool) : Fragment → Bool
  | .plain b => text b
  | .pair b => fieldOctet b && !text b

private theorem preferredText_iff {f : Fragment} :
    preferredText text f ↔ f.Preferred text := by
  cases f <;> simp [preferredText, Fragment.Preferred, Fragment.Valid]

/-- Test syntax and the recommendation to avoid unnecessary escaping. -/
def Quoted.preferred (s : Octets) : Bool :=
  (parseQuoted s).any (·.all (preferredText qdtext))

theorem Quoted.preferred_iff : Quoted.preferred s ↔ ∃ q, Reads s q ∧ Preferred q := by
  simp [preferred, Option.any_eq_true, parseQuoted_iff, preferredText_iff, Preferred]

def Comment.preferred (s : Octets) : Bool :=
  (parse s).any fun events => events.all fun
    | .text f => preferredText ctext f
    | _ => true

theorem Comment.preferred_iff : Comment.preferred s ↔ ∃ es, Reads s es ∧ Preferred es := by
  simp only [preferred, Option.any_eq_true, parse_iff, List.all_eq_true]
  apply exists_congr
  intro es
  apply and_congr_right
  intro _
  exact ⟨fun h f m => preferredText_iff.mp (h _ m), by
    rintro h (_ | _ | f) m
    · rfl
    · rfl
    · exact preferredText_iff.mpr (h f m)⟩

end Http
