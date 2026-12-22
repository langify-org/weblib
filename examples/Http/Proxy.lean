import Http.Proxy
import Http.ContentType

/-!
# What survives a reverse proxy?

RFC 9110 §§5.1–5.5 and 8.3. The proxy does not understand an
application's new field. Its recipient can use an interpreter installed
after the proxy was deployed. No reference implementation is needed.
-/

namespace RelayExample
open Http Http.Proxy

/-- Extract the stable projection from the end-to-end forwarding
contract when the incoming headers already have valid endpoints. -/
theorem project (hop : Forwards policy budget cfg src dst)
    (valid : ∀ f ∈ src.headers, f.Valid) (options : Options budget src.headers ns) :
    Projects cfg ns src.headers dst.headers := by
  obtain ⟨input, h, _, ⟨opts, read, hs, _⟩, _⟩ := hop
  rw [h.unique (.of_valid valid policy)] at read hs
  cases read.unique options
  exact hs

/-- End-to-end interpretation by a new recipient. The forwarding
algorithm need not know the field definition or the output type. -/
theorem deliver (hop : Forwards policy budget cfg src dst)
    (valid : ∀ f ∈ src.headers, f.Valid) (options : Options budget src.headers ns)
    (seen : Selects k src.headers (x :: xs)) (endToEnd : ¬ Nominated ns (foldCase k))
    (pass : cfg (foldCase k) = .pass)
    (d : Dictionary α) (meaning : Octets → List Octets → α) (major minor : Nat) :
    (d.define k meaning).read major minor k dst.headers = some (meaning x xs) := by
  have projects := project hop valid options
  have received : Selects k dst.headers (x :: xs) := by
    rw [← values_iff, ← projects.preserves endToEnd pass]
    exact values_iff.mpr seen
  exact d.read_define (n := k) rfl received (by simp) meaning minor

/-- A proxy may change a header representation and then lowercase the
names for another transport. Neither can change an untouched singleton
or turn a malformed repetition into a valid singleton. -/
theorem type_preserved (projected : Projects cfg ns s t)
    (endToEnd : ¬ Nominated ns (foldCase ContentType.name))
    (pass : cfg (foldCase ContentType.name) = .pass) :
    ContentType.Observes s o ↔
    ContentType.Observes (t.map fun f => {f with name := foldCase f.name}) o := by
  rw [ContentType.Observes.invariant (lower_names t)]
  exact ContentType.Observes.congr (projected.preserves endToEnd pass)

/-! Suppose a new request field, Preview: summary, lets the server
return a shorter representation. The client needs to know whether
it can send this through an old system. Recognition and safe deployment
are different questions. -/
namespace Preview

inductive Reply where
  | full | summary

def key := bytes "preview"

def Requested (fs : Fields) := Selects key fs.headers [bytes "summary"]

/-- The extension adds an option to the original contract. -/
def Hint (fs : Fields) (out : Reply) := out = .full ∨ Requested fs

theorem hint_safe (n) : SafeExtension (fun _ => True) Hint n := by
  rintro fs _ out (full | requested)
  · exact .inl full
  · right
    simp only [Requested, ← values_iff, Fields.without,
      values_filter (fun k => k != foldCase n)] at requested ⊢
    split at requested
    · exact requested
    · contradiction

/-- The receiver might use any earlier dictionary, including one
that does not know Preview. All of its old legal replies still work. -/
theorem deploy (d : Dictionary α) (major : Nat)
    (old : Hint (d.recognized major fs) reply) : Hint fs reply :=
  d.safe_extension major (fun _ _ _ _ => trivial) (fun n _ => hint_safe n) trivial old

/-- Requiring a short reply only when explicitly requested would
forbid the very same server from returning its usual full response. -/
def Mandatory (fs : Fields) (out : Reply) :=
  match out with
  | .full => ¬ Requested fs
  | .summary => Requested fs

theorem mandatory_unsafe : ¬SafeExtension (fun _ => True) Mandatory key := by
  let fs : Fields := { headers := [⟨bytes "Preview", bytes "summary"⟩] }
  intro safe
  have old : Mandatory (fs.without key) .full := by
    rw [Mandatory, Requested, ← values_iff]
    decide +kernel
  have impossible := safe fs trivial .full old
  exact impossible (.keep (by decide +kernel) .nil)

end Preview

end RelayExample
