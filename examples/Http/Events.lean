import Http.Agreement
import Sse

/-!
# When may an application feed bytes to an SSE parser?

A client accepts only declared event streams. The contract below uses
RFC 9110 §8.3 for the indication and content decoding, then HTML
§§9.2.5–6 for the resulting stream. Neither parser is imported.
-/

namespace EventClient
open Http Http.ContentType

/-- The two token components are ASCII. Only the essence crosses the
String API of Sse. The event bytes remain untouched. -/
def eventStream (e : Essence) : Prop :=
  Sse.MediaType (String.ofList ((e.type ++ 47 :: e.subtype).map fun b => Char.ofNat b.toNat))

abbrev Decode := Section → Octets → Octets → Prop

def Dispatches (decode : Decode) (origin : String) (s : Section)
    (subject : Subject) (trace : Sse.Trace) : Prop :=
  ∃ m data, Presents decode (fun _ _ => False) s subject ⟨.declared m, some data⟩ ∧
    eventStream m.toEssence.fold ∧ Sse.Interprets origin ⟨data.toArray⟩ trace

/-- A declared stream requires an actual body. Even an empty body has
a representation here, unlike metadata in a HEAD response. -/
theorem no_selected : ¬ Dispatches decode origin s .selected trace := by
  rintro ⟨_, _, h, _⟩
  cases h.selected.1

theorem no_repeated (dup : Selects name s (a :: b :: more)) :
    ¬ Dispatches decode origin s subject trace := by
  rintro ⟨_, _, h, _⟩
  exact repeated_not_indicated dup h.1.1

/-- State the result solely in terms of intended type, decoded data
and SSE interpretation. The server's indication must be truthful and
meet this client's parameter requirements. No property of a sniffer or
of the transport can substitute for either premise. -/
theorem dispatches_iff (truth : Describes rules intended s)
    (checked : ∀ m, Indicates s m → m.CommonParameters) :
    Dispatches decode origin s (.enclosed coded) trace ↔
    eventStream intended.toEssence.fold ∧
      ∃ data, decode s coded data ∧ Sse.Interprets origin ⟨data.toArray⟩ trace := by
  constructor
  · rintro ⟨m, data, h, kind, run⟩
    have eq : m.toEssence.fold = intended.toEssence.fold := (h.accurate truth).1
    exact ⟨eq ▸ kind, data, h.2, run⟩
  · rintro ⟨kind, data, decoded, run⟩
    obtain ⟨m, indication, eq⟩ := truth
    exact ⟨m, data, ⟨⟨indication, checked _ indication⟩, decoded⟩, eq.1.symm ▸ kind, run⟩

/-- Emit exactly the same set of traces after rewriting a declaration,
provided content decoding still yields the same data. The decoder may
depend on other headers. -/
theorem equivalent_declarations (a : Indicates s m) (b : Indicates t n)
    (u : m.CommonParameters) (v : n.CommonParameters) (eq : Media.Equivalent rules m n)
    (coding : ∀ data, decode s coded data ↔ decode t coded data) :
    Dispatches decode origin s (.enclosed coded) trace ↔
      Dispatches decode origin t (.enclosed coded) trace := by
  rw [dispatches_iff (rules := rules) (intended := n) ⟨_, a, eq⟩
        (fun _ h => h.unique a ▸ u),
      dispatches_iff (rules := rules) (intended := n) ⟨_, b, .refl _ _⟩
        (fun _ h => h.unique b ▸ v)]
  simp only [coding]

/-- If a client does opt for a whole-line repair, all successful
repairs give the same dispatches under agreement. Preserve any headers
needed for content decoding. The original section still fails strict
dispatch on repetition by `no_repeated`. -/
theorem repairs (ok : Agreement r s m)
    (left : t.Sublist s) (right : u.Sublist s)
    (a : Generated ⟨t, []⟩ (some x)) (b : Generated ⟨u, []⟩ (some y))
    (coding : ∀ data, decode t coded data ↔ decode u coded data) :
    Dispatches decode origin t (.enclosed coded) trace ↔
      Dispatches decode origin u (.enclosed coded) trace := by
  have hx := ok.2 x (candidate_iff.mpr ⟨_, left, a⟩)
  have hy := ok.2 y (candidate_iff.mpr ⟨_, right, b⟩)
  exact equivalent_declarations a.2.1 b.2.1 a.2.2 b.2.2 (hx.symm.trans hy) coding

example : eventStream (Essence.mk (bytes "Text") (bytes "EVENT-stream")).fold := by
  unfold eventStream Sse.MediaType
  decide +kernel

end EventClient
