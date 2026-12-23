import Http.Proxy
import HttpDecide.ListScanner
import HttpDecide.Recovery

/-!
# A stable projection of incoming fields
RFC 9110 §§5.1, 5.3 and the §7.6.1 exception. Parse once, build the
name set once, then filter both sections in encounter order. A local
rewrite is caller code. `forward` checks even the rewritten values.
-/

namespace Http.Proxy

/-- Outer none signals a malformed or over-budget connection list.
Inner none means the field was absent. -/
def readOptions (budget : Nat) (headers : Section) : Option (Option (List Octets)) :=
  match commaSP (lookupAll (bytes "connection") headers) with
  | none => some none
  | some raw => (ListRule.Scanner.token.receive {} budget raw).map some

theorem readOptions_iff : readOptions budget headers = some names ↔
    Options budget headers names := by
  rw [readOptions, lookupAll_eq]
  cases names with
  | none =>
    simp only [Options, ← values_iff]
    cases values (bytes "connection") headers <;> simp [commaSP]
  | some xs =>
    rw [options_some_iff]
    simp only [← commaSP_iff, ← ListRule.Scanner.receive_iff (sc := .token)]
    cases commaSP (values (bytes "connection") headers) <;> simp

private def index (opts : Option (List Octets)) : Std.TreeSet Octets :=
  .ofList (bytes "connection" :: (opts.getD []).map foldCase)

private def edit (cfg : Policy) (keys : Std.TreeSet Octets) (f : Field) : Option Octets :=
  let k := foldCase f.name
  if keys.contains k then none else (cfg k).apply f.value

private theorem edit_iff :
    edit cfg (index opts) f = out ↔ Effect cfg opts f out := by
  simp only [Effect, edit]
  have mem : (index opts).contains (foldCase f.name) ↔ Nominated opts (foldCase f.name) := by
    simp [index, Nominated]
  split <;> simp_all [eq_comm (a := out)]

private def project (cfg : Policy) (keys : Std.TreeSet Octets) (src : Section) : Section :=
  src.filterMap fun f => (edit cfg keys f).map fun v => {f with value := v}

private theorem project_iff : project cfg (index opts) src = dst ↔ Projects cfg opts src dst := by
  constructor
  · rintro rfl
    induction src with
    | nil => exact .nil
    | cons f fs ih =>
      cases h : edit cfg (index opts) f with
      | none => simpa [project, h] using Projects.drop (edit_iff.mp h) ih
      | some v => simpa [project, h] using Projects.keep (edit_iff.mp h) ih
  · intro h
    induction h with
    | nil => rfl
    | drop e _ ih => simpa [project, edit_iff.mpr e] using ih
    | keep e _ ih => simp [project, edit_iff.mpr e, ← ih]

/-- Produces the retained sections. A failure to parse Connection
aborts the operation before invoking any edits. -/
def relay (budget : Nat) (cfg : Policy) (src : Fields) : Option Fields := do
  let opts ← readOptions budget src.headers
  let keys := index opts
  return ⟨project cfg keys src.headers, project cfg keys src.trailers⟩

theorem relay_iff : relay budget cfg src = some dst ↔ Relays budget cfg src dst := by
  cases dst
  simp [relay, Option.bind_eq_some_iff, Relays, readOptions_iff, project_iff]

/-- Reject the whole operation on invalid input, failed Connection
reading or invalid output of a configured edit. This does not check the
field-specific semantics of a rewrite, e.g. changing a length. -/
def forward (policy : DangerPolicy) (budget : Nat) (cfg : Policy) (raw : Fields) :
    Option Fields := do
  let headers ← extract policy raw.headers
  let trailers ← extract policy raw.trailers
  let dst ← relay budget cfg ⟨headers, trailers⟩
  guard (dst.headers.all Field.check && dst.trailers.all Field.check)
  return dst

theorem forward_iff : forward policy budget cfg raw = some dst ↔ Forwards policy budget cfg raw dst := by
  simp only [Forwards, List.forall_mem_append]
  simp [forward, Option.bind_eq_some_iff, guard, extract_iff, relay_iff, Field.check_iff]
  constructor
  · rintro ⟨hs, eh, ts, et, relay, valid⟩
    exact ⟨⟨hs, ts⟩, eh, et, relay, valid⟩
  · rintro ⟨⟨hs, ts⟩, eh, et, relay, valid⟩
    exact ⟨hs, eh, ts, et, relay, valid⟩

end Http.Proxy
