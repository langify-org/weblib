import Http.Accounting
import Std.Data.ExtTreeMap
import HttpDecide.Index

/-!
# Header admission
RFC 9110 §§5.3–5.4. Check a complete section. For the default
measures, a meter can safely reject a partial section. For clients, test a proposed edit using
the actual interpretations before committing it.
-/

namespace Http

private def collect (rev : Section) : List HeaderEvent → Option Section
  | [] => none
  | .finish :: more => if more.isEmpty then some rev.reverse else none
  | .line f :: more => collect (f :: rev) more

private theorem collect_iff (rev : Section) (es : List HeaderEvent) (s : Section) :
    collect rev es = some s ↔ ∃ t, Complete es t ∧ rev.reverse ++ t = s := by
  induction es generalizing rev with
  | nil => exact ⟨by simp [collect], by rintro ⟨_, h, _⟩; cases h⟩
  | cons e es ih =>
    cases e with
    | finish =>
      constructor
      · cases es <;> simp [collect]
        rintro rfl
        exact ⟨_, .finish, by simp⟩
      · rintro ⟨_, h, rfl⟩
        cases h
        simp [collect]
    | line f =>
      rw [collect, ih]
      constructor
      · rintro ⟨t, ok, eq⟩
        exact ⟨_, .line ok, by simpa using eq⟩
      · rintro ⟨_, h, rfl⟩
        cases h with | line next => exact ⟨_, next, by simp⟩

def readHeaders (es : List HeaderEvent) : Option Section := collect [] es

theorem readHeaders_iff : readHeaders es = some s ↔ Complete es s := by
  simp [readHeaders, collect_iff]

namespace Limits

private def within (cap : Option Nat) (n : Nat) : Bool := cap.all fun max => n ≤ max

private theorem within_iff : within cap n ↔ Within cap n := by
  simp [within, Option.all_eq_true, Within]

private def lineFits (limits : Limits) (f : Field) : Bool :=
  within (limits.line (foldCase f.name)) (limits.measure.line f)

private theorem lineFits_iff : lineFits limits f ↔ limits.FitsLine f := within_iff

/-- Measure each name group once. Build the index only when earlier
checks pass, with no case folding of the values. -/
def fits (limits : Limits) (s : Section) : Bool :=
  within limits.total (limits.measure.total s) && s.all limits.lineFits &&
    (index s).toList.all fun (k, vs) => within (limits.value k) (limits.measure.value k vs)

theorem fits_iff {limits : Limits} : limits.fits s ↔ limits.Fits s := by
  simp only [fits, Fits, Bool.and_eq_true, List.all_eq_true, within_iff, lineFits_iff,
    and_assoc, Prod.forall, Std.TreeMap.mem_toList_iff_getElem?_eq_some, index_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h n vs sel ne
    have same : SameName (foldCase n) n := foldCase_idempotent _
    exact h _ vs ⟨foldCase_idempotent _, ne, values_iff.mp
      ((same.values_eq _).trans (values_iff.mpr sel))⟩
  · rintro h k vs ⟨key, ne, sel⟩
    simpa only [key] using h _ _ sel ne

/-- The server supplies the appropriate error for this request. -/
abbrev ClientError := { code : Nat // 400 ≤ code ∧ code < 500 }

def server (limits : Limits) (error : ClientError) (s : Section) : Decision :=
  if limits.fits s then .proceed s else .respond error.val

theorem server_iff {limits : Limits} {error : ClientError} :
    limits.server error s = d ↔
      limits.Checks s d ∧ ∀ status, d = .respond status → status = error.val := by
  constructor
  · rintro rfl
    unfold server
    split
    · exact ⟨.fits (fits_iff.mp (by assumption)), by simp⟩
    · exact ⟨.exceeds (mt fits_iff.mpr (by assumption)) error.property.1 error.property.2, by simp⟩
  · rintro ⟨h, code⟩
    cases h with
    | fits ok => exact ite_eq_left (fits_iff.mpr ok)
    | exceeds bad => simp [server, fits_iff, bad, code _ rfl]

theorem server_possible {limits : Limits} :
    (∃ error, limits.server error s = d) ↔ limits.Checks s d := by
  simp only [server_iff, exists_and_left]
  refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
  cases h with
  | fits => exact ⟨⟨400, by decide⟩, by simp⟩
  | exceeds _ lo hi => exact ⟨⟨_, lo, hi⟩, by simp⟩

def release (limits : Limits) (error : ClientError) (es : List HeaderEvent) : Option Decision :=
  (readHeaders es).map (limits.server error)

theorem release_iff {limits : Limits} {error : ClientError} :
    limits.release error es = some d ↔
      limits.Releases es d ∧ ∀ status, d = .respond status → status = error.val := by
  simp only [release, Option.map_eq_some_iff, readHeaders_iff, Releases, server_iff]
  grind

theorem release_possible {limits : Limits} :
    (∃ error, limits.release error es = some d) ↔ limits.Releases es d := by
  simp only [release_iff, exists_and_left]
  refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
  obtain ⟨_, _, checked⟩ := h
  cases checked with
  | fits => exact ⟨⟨400, by decide⟩, by simp⟩
  | exceeds _ lo hi => exact ⟨⟨_, lo, hi⟩, by simp⟩

private def edited (f : Field) (post : Section) : Option Nat → Section
  | none => post
  | some n => {f with value := f.value.take n} :: post

/-- On a response split at the candidate line, try to discard it
(`none`) or retain only the first `n` value octets (`some n`). -/
def client [DecidableEq α] [DecidableEq β] (limits : Limits)
    (framing : Section → α) (meaning : Section → β) (pre : Section) (f : Field)
    (post : Section) (keep : Option Nat) : Option Section :=
  if lineFits limits f then none else
  if keep.all (fun n => n < f.value.length) then
    let s := pre ++ f :: post
    let t := pre ++ edited f post keep
    if framing s = framing t ∧ meaning s = meaning t then some t else none
  else none

theorem client_iff [DecidableEq α] [DecidableEq β] {limits : Limits}
    {framing : Section → α} {meaning : Section → β} :
    (∃ pre f post keep, s = pre ++ f :: post ∧
      limits.client framing meaning pre f post keep = some t) ↔
      limits.SafeLoss framing meaning s t := by
  constructor
  · rintro ⟨pre, f, post, keep, rfl, ok⟩
    simp only [client] at ok
    split at ok
    · contradiction
    rename_i fits
    have bad := mt lineFits_iff.mpr fits
    split at ok
    case isFalse => contradiction
    rename_i short
    split at ok
    case isFalse => contradiction
    rename_i safe
    cases Option.some.inj ok
    refine ⟨?_, safe⟩
    cases keep with
    | none => exact .discard bad
    | some n =>
      simp at short
      simp only [edited]
      refine .truncate bad (List.take_prefix ..) (fun eq => ?_)
      have len := congrArg List.length eq
      simp at len
      omega
  · rintro ⟨change, frame, same⟩
    cases change with
    | @discard f pre post bad =>
      exact ⟨pre, f, post, none, rfl, by simp [client, edited, lineFits_iff, bad, frame, same]⟩
    | @truncate f v pre post bad init ne =>
      have short := Nat.lt_of_le_of_ne init.length_le (mt init.eq_of_length ne)
      have eq : f.value.take v.length = v := by
        obtain ⟨suffix, e⟩ := init
        rw [← e, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
      exact ⟨pre, f, post, some v.length, rfl,
        by simp [client, edited, lineFits_iff, bad, frame, same, eq, short]⟩

/-- The running cost of the field section. The state contains a counter
per distinct name and the total, with no buffered field values.
The version-specific decoder remains responsible for line boundaries. -/
structure Meter (l : Limits) where
  private mk ::
  total : Nat
  groups : Std.ExtTreeMap Octets Nat
  standard : l.measure = Measure.octets

/-- Start a new header or trailer section under the default measures.
Use `fits` on the full section for arbitrary measures. -/
def meter (l : Limits) (ok : l.measure = Measure.octets := by rfl) : Meter l :=
  ⟨0, ∅, ok⟩

namespace Meter
open Measure

variable {l : Limits}

/-- An exact accounting of the entire prefix, including the difference
between a missing field and a present empty value. -/
def Tracks (m : Meter l) (s : Section) : Prop :=
  l.Fits s ∧ m.total = octets.total s ∧
    ∀ k, m.groups[k]? = if foldCase k = k then previous k (values k s) else none

theorem start (ok : l.measure = octets) : (l.meter ok).Tracks [] := by
  have zero : Within l.total 0 := fun _ _ => Nat.zero_le _
  simp [meter, Tracks, Fits, ← values_iff, ok, octets, zero, previous]

theorem Tracks.unique {m n : Meter l} (a : m.Tracks s) (b : n.Tracks s) : m = n := by
  have same := Std.ExtTreeMap.ext_getElem? fun k => (a.2.2 k).trans (b.2.2 k).symm
  cases m
  cases n
  simp_all [Tracks]

/-- Update one counter. Failure signals an irrevocable overflow.
Success by itself never authorizes applying a request (§5.3). -/
def push (m : Meter l) (f : Field) : Option (Meter l) :=
  let k := foldCase f.name
  let total := m.total + octets.line f
  let group := extend k m.groups[k]? f.value
  if l.lineFits f && within l.total total && within (l.value k) group then
    some ⟨total, m.groups.insert k group, m.standard⟩
  else none

private theorem before {m : Meter l} (a : m.Tracks s) (f : Field) :
    m.groups[foldCase f.name]? = previous (foldCase f.name) (values f.name s) := by
  have same : SameName (foldCase f.name) f.name := foldCase_idempotent _
  rw [a.2.2, ite_eq_left (foldCase_idempotent _), same.values_eq]

theorem push_possible {m : Meter l} (a : m.Tracks s) :
    (m.push f).isSome ↔ l.Fits (s ++ [f]) := by
  simp only [push, a.2.1, before a, fits_snoc m.standard, a.1, true_and]
  split <;> simp_all [and_assoc, lineFits_iff, within_iff]

theorem push_iff {m m' : Meter l} (a : m.Tracks s) :
    m.push f = some m' ↔ m'.Tracks (s ++ [f]) := by
  have forward : ∀ t, m.push f = some t → Tracks t (s ++ [f]) := by
    intro t eq
    refine ⟨(push_possible a).mp (Option.isSome_iff_exists.mpr ⟨_, eq⟩), ?_⟩
    simp only [push] at eq
    split at eq
    case isFalse => contradiction
    cases Option.some.inj eq
    refine ⟨by simp [a.2.1, total_snoc], fun k => ?_⟩
    simp only [Std.ExtTreeMap.getElem?_insert, Std.compare_eq_iff_eq]
    by_cases h : foldCase k = k
    · have same : SameName f.name k ↔ foldCase f.name = k := by simp [SameName, h]
      by_cases eq : foldCase f.name = k
      · subst k
        have e : SameName f.name (foldCase f.name) := (foldCase_idempotent _).symm
        simp only [before a, values_append, values_cons, values_nil, SameName, h, ite_true, ← e.values_eq]
        rw [← value_snoc, previous, ite_eq_right (by simp)]
      · simp [values_cons, h, same, eq, a.2.2]
    · have ne : foldCase f.name ≠ k := by
        rintro rfl
        exact h (foldCase_idempotent _)
      simp [ne, a.2.2, h]
  refine ⟨forward _, fun b => ?_⟩
  obtain ⟨t, eq⟩ := Option.isSome_iff_exists.mp ((push_possible a).mpr b.1)
  rw [eq, (forward t eq).unique b]

/-- Process an arbitrary chunk of field lines and stop on the first
overflow. Retain the returned meter across chunks of the same section. -/
def feed (m : Meter l) (xs : Section) : Option (Meter l) := xs.foldlM push m

theorem feed_append (m : Meter l) (xs ys : Section) :
    m.feed (xs ++ ys) = (m.feed xs).bind (·.feed ys) :=
  List.foldlM_append

private theorem outcome {m : Meter l} (a : m.Tracks s) (xs : Section) :
    match m.feed xs with
    | some t => t.Tracks (s ++ xs)
    | none => ¬l.Fits (s ++ xs) := by
  induction xs generalizing s m with
  | nil => simpa [feed] using a
  | cons f xs ih =>
    rw [← List.singleton_append, ← List.append_assoc, feed_append]
    have one : m.feed [f] = m.push f := by simp [feed]
    rw [one]
    cases eq : m.push f with
    | some t => exact ih ((push_iff a).mp eq)
    | none =>
      intro h
      have bad := (push_possible a).mpr (h.prefix m.standard)
      simp [eq] at bad

theorem feed_iff {m t : Meter l} (a : m.Tracks s) :
    m.feed xs = some t ↔ t.Tracks (s ++ xs) := by
  have result := outcome a xs
  cases eq : m.feed xs with
  | none =>
    rw [eq] at result
    exact ⟨by simp, fun h => (result h.1).elim⟩
  | some u =>
    rw [eq] at result
    change Tracks u _ at result
    exact ⟨fun h => Option.some.inj h ▸ result, fun b => congrArg some (result.unique b)⟩

/-- Rejection is exact, even if more fields can arrive. -/
theorem refused_iff {m : Meter l} (a : m.Tracks s) :
    m.feed xs = none ↔ ∀ tail, ¬l.Fits (s ++ xs ++ tail) := by
  rw [← overflow_iff m.standard]
  have result := outcome a xs
  cases eq : m.feed xs with
  | none => rw [eq] at result; exact ⟨fun _ => result, fun _ => rfl⟩
  | some u =>
    rw [eq] at result
    change Tracks u _ at result
    exact ⟨by simp, fun h => (h result.1).elim⟩

/-- From a fresh state, the stream accepts exactly the sections that
pass the full size check. The closed-form `Fits` contains no state. -/
theorem accepts_iff (ok : l.measure = octets) :
    ((l.meter ok).feed s).isSome ↔ l.Fits s := by
  have eq := refused_iff (xs := s) (start ok)
  rw [List.nil_append, ← overflow_iff ok] at eq
  cases h : (l.meter ok).feed s <;> simp_all

end Meter

end Limits
end Http
