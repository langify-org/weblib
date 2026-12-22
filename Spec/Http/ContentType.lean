import Http.Combination
import Http.Boundary

/-!
# Content-Type in a header section
RFC 9110 (June 2022), §§5, 8.1–8.3.2. The HTTP singleton, the
media-type grammar, common parameter checks and a registry's
interpretation of a parameter are four different constraints.
-/

namespace Http

theorem ParameterValue.Valid.commas {v : ParameterValue} (h : v.Valid) : CommasQuoted v.spell := by
  cases v with
  | token => exact .token h
  | quoted => exact .string h

theorem Parameters.Valid.commas (h : Parameters.Valid ps) : CommasQuoted ps.spell := by
  induction ps with
  | nil => exact .nil
  | cons a ps ih =>
    obtain ⟨⟨l, r, item⟩, tail⟩ := List.forall_mem_cons.mp h
    rw [Parameters.spell_cons, Slot.spell]
    refine CommasQuoted.append ?_ (ih tail)
    refine (CommasQuoted.space l).append (.plain (by decide) (by decide)
      ((CommasQuoted.space r).append ?_))
    cases eq : a.item with
    | none => exact .nil
    | some p =>
      obtain ⟨key, value⟩ := item p eq
      simpa [Parameter.spell] using
        (CommasQuoted.token key).append (CommasQuoted.plain (b := 61)
          (by decide) (by decide) value.commas)

/-- Even noncanonical spellings, empty slots and quoted-pairs are safe
against extension by a bare comma after the end of a media type. -/
theorem MediaType.Reads.commas (h : MediaType.Reads x m) : CommasQuoted x := by
  obtain ⟨⟨⟨ty, sub⟩, ps⟩, rfl⟩ := h
  exact (CommasQuoted.token ty).append (.plain (by decide) (by decide)
    ((CommasQuoted.token sub).append ps.commas))

namespace ContentType

def name := bytes "content-type"

/-- The specific production must also be a field value after
extraction. In particular, the grammar for unpopulated parameter
slots by itself can end in OWS. -/
def Value (s : Octets) (m : Media) : Prop := FieldValue s ∧ Media.Represents s m

def Indicates (s : Section) (m : Media) : Prop :=
  ∃ raw, Selects name s [raw] ∧ Value raw m

theorem Value.commas (h : Value s m) : CommasQuoted s :=
  let ⟨_, read, _⟩ := h.2
  read.commas

/-- A grammar can be unambiguous *as a member* even when the field
itself is a singleton. This gives no permission to send a list. -/
theorem delimited : ListRule.Delimited Value :=
  .of_quoted (fun h => ⟨h.1, h.commas⟩) (fun a b => a.2.unique b.2)

/-- §§5.3 and 8.3. If the first occurrence quotes all its data commas
and closes its quotes (in particular if it is valid), parsing a join
detects the same singleton indications as inspecting the original lines.
The remaining lines and separator padding are completely arbitrary.
Without the first-line hypothesis see `Http.Witness.spliced_type`. -/
theorem combined_iff (sel : Selects name s (x :: xs)) (closed : CommasQuoted x)
    (join : Combined name s raw) : Value raw m ↔ Indicates s m := by
  obtain ⟨_, other, join⟩ := join
  cases sel.unique other
  cases join with
  | one =>
    refine ⟨fun h => ⟨_, sel, h⟩, ?_⟩
    rintro ⟨_, line, h⟩
    cases (List.cons.inj (sel.unique line)).1
    exact h
  | more =>
    refine ⟨fun h => (closed.no_comma _ h.commas).elim, ?_⟩
    rintro ⟨_, line, _⟩
    cases (List.cons.inj (sel.unique line)).2

theorem Indicates.unique (h : Indicates s m) (k : Indicates s n) : m = n := by
  obtain ⟨_, a, _, x⟩ := h
  obtain ⟨_, b, _, y⟩ := k
  cases List.cons.inj (a.unique b) |>.1
  exact x.unique y

theorem Indicates.invariant (h : SameFields s t) : Indicates s m ↔ Indicates t m := by
  simp only [Indicates, ← values_iff, h name]

theorem Indicates.no_trailer (h : Indicates fs.headers m)
    (gen : Fields.Repetition r profile fs) : Selects name fs.trailers [] := by
  obtain ⟨_, sel, _⟩ := h
  have count := gen.contentType
  change (values name fs.headers).length + (values name fs.trailers).length ≤ 1 at count
  rw [values_iff.mpr sel] at count
  simp only [List.length_cons, List.length_nil] at count
  exact values_iff.mp (List.length_eq_zero_iff.mp (by omega))

/-- Inspect before applying any §2.4 recovery. A malformed singleton
and a repetition both retain the offending octets. Successful readings
retain all parameters including duplicates. -/
inductive Observation where
  | absent
  | single (m : Media)
  | malformed (raw : Octets)
  | repeated (first second : Octets) (rest : List Octets)
  deriving Repr, DecidableEq

def Observes (s : Section) : Observation → Prop
  | .absent => Selects name s []
  | .single m => Indicates s m
  | .malformed raw => Selects name s [raw] ∧ ¬ ∃ m, Value raw m
  | .repeated a b xs => Selects name s (a :: b :: xs)

theorem Observes.congr (h : values name s = values name t) : Observes s o ↔ Observes t o := by
  cases o <;> simp only [Observes, Indicates, ← values_iff, h]

theorem Observes.invariant (h : SameFields s t) : Observes s o ↔ Observes t o :=
  Observes.congr (h name)

theorem Observes.unique (h : Observes s a) (k : Observes s b) : a = b := by
  cases a <;> cases b <;> simp only [Observes, Indicates, ← values_iff] at h k
  all_goals first | rfl | grind [Media.Represents.unique, Value]

/-- A combined value that *looks* like a list does not authorize
recovery. No repeated lines can be a singleton indication. -/
theorem repeated_not_indicated (rep : Selects name s (a :: b :: xs)) :
    ¬ Indicates s m := by
  rintro ⟨_, sel, _⟩
  cases rep.unique sel

/-- The enclosing message determines which representation the field
describes. Only enclosed content supplies bytes to a decoder. -/
inductive Subject where
  | enclosed (coded : Octets)
  | selected
  deriving Repr, DecidableEq

/-- §8.3 SHOULD. Unknown intent and metadata about a selected
representation (for example a HEAD response) impose no such duty. -/
def Recommended (subject : Subject) (intended : Option Media) (headers : Section) : Prop :=
  match subject, intended with
  | .enclosed _, some _ => ∃ m, Indicates headers m
  | _, _ => True

/-- Independent of the presence recommendation. This tests what a
present indication says about the associated representation. -/
def Describes (r : ParameterRules) (intended : Media) (headers : Section) : Prop :=
  ∃ m, Indicates headers m ∧ Media.Equivalent r m intended

theorem Describes.recommended (h : Describes r intended s) (coded : Octets) :
    Recommended (.enclosed coded) (some intended) s :=
  let ⟨m, value, _⟩ := h
  ⟨m, value⟩

/-- When there is no indication, the sender can add a single field
with no other effect on any name's occurrences. -/
theorem supply (absent : Selects name s []) (ok : Media.Encodable m)
    (r : ParameterRules) :
    let f : Field := ⟨name, m.encode.spell⟩
    f.Valid ∧ Describes r m (f :: s) ∧ ∀ k, ¬ SameName name k → values k (f :: s) = values k s := by
  refine ⟨⟨?_, ok.fieldValue⟩, ⟨m, ⟨_, .keep rfl absent, ok.fieldValue, ok.represents⟩,
    .refl _ _⟩, ?_⟩
  · simp [Token, name, bytes]
    decide +kernel
  · intro k other
    simp [values_cons, other]

/-- §8.3. A recognizer of bytes alone cannot choose correctly for
two inequivalent processing intentions on the very same data. -/
theorem cannot_sniff_both (sniff : Octets → Media) (data : Octets)
    (different : ¬ Media.Equivalent r a b) :
    ¬(Media.Equivalent r (sniff data) a ∧ Media.Equivalent r (sniff data) b) :=
  fun ⟨ha, hb⟩ => different (ha.symm.trans hb)

/-- A compact transmission profile (§8.3.1). Require common parameter
checks before rewriting. Retain the order of significant parameters.
Choosing this form discards whitespace, empty slots and quote style. -/
def Rewrites (r : ParameterRules) (src dst : Octets) : Prop :=
  ∃ m, Value src m ∧ m.CommonParameters ∧ dst = (m.normalize r).encode.spell

theorem Rewrites.preserves (h : Rewrites r src dst) (old : Value src m) :
    Value dst (m.normalize r) ∧ (m.normalize r).CommonParameters ∧
    Media.Equivalent r (m.normalize r) m := by
  obtain ⟨n, source, unique, rfl⟩ := h
  cases source.2.unique old.2
  have enc := (Media.encodable_iff.mpr ⟨_, source.2⟩).normalize r
  exact ⟨⟨enc.fieldValue, enc.represents⟩, unique.normalize _, Media.equivalent_normalize _ _⟩

theorem Rewrites.unique (a : Rewrites r src x) (b : Rewrites r src y) : x = y := by
  obtain ⟨_, hx, _, rfl⟩ := a
  obtain ⟨_, hy, _, rfl⟩ := b
  rw [hx.2.unique hy.2]

theorem Rewrites.idempotent (h : Rewrites r src dst) : Rewrites r dst dst := by
  have ⟨m, read, _, eq⟩ := h
  obtain ⟨value, unique, _⟩ := h.preserves read
  exact ⟨_, value, unique, by rw [Media.normalize_idempotent, eq]⟩

end ContentType
end Http
