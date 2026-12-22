import Http.Value

/-!
# Quoted octets
RFC 9110 §§5.5 and 5.6.4–5.6.5. A pair consumes the backslash and
exactly one following octet. Keep both forms until interpretation.
-/

namespace Http
open Matches

def qdtext (b : UInt8) : Bool := fieldOctet b && b != 34 && b != 92

def ctext (b : UInt8) : Bool := fieldOctet b && b != 40 && b != 41 && b != 92

theorem qdtext_symbol : Symbol (.ref "qdtext") qdtext := by
  have a := (wsp_symbol.alt (.range 33 33)).alt (.range 35 91)
  exact (((a.alt (.range 93 126)).alt obsText_symbol).ref "qdtext").congr _ (by decide +kernel)

theorem ctext_symbol : Symbol (.ref "ctext") ctext := by
  have a := (wsp_symbol.alt (.range 33 39)).alt (.range 42 91)
  exact (((a.alt (.range 93 126)).alt obsText_symbol).ref "ctext").congr _ (by decide +kernel)

/-- The same pair can occur in a quoted string and a comment. -/
def QuotedPair (s : Octets) (b : UInt8) : Prop := fieldOctet b ∧ s = [92, b]

theorem quotedPair_iff : Syntax "quoted-pair" s ↔ ∃ b, QuotedPair s b := by
  change Matches (.ref "quoted-pair") s ↔ _
  rw [rule "quoted-pair" (.seq (.range 92 92) (.ref "field-octet")), seq_iff]
  have slash (x) : Matches (.range 92 92) x ↔ x = [92] := literal 92
  simp only [slash, fieldOctet_symbol _, QuotedPair]
  constructor
  · rintro ⟨_, _, rfl, ⟨b, rfl, ok⟩, rfl⟩
    exact ⟨b, ok, rfl⟩
  · rintro ⟨b, ok, rfl⟩
    exact ⟨_, [b], rfl, ⟨b, rfl, ok⟩, rfl⟩

inductive Fragment where
  | plain (byte : UInt8)
  | pair (byte : UInt8)
  deriving Repr, DecidableEq

namespace Fragment

def spell : Fragment → Octets
  | .plain b => [b]
  | .pair b => [92, b]

/-- §5.6.4 MUST for recipients processing a quoted-string. -/
def octet : Fragment → UInt8
  | .plain b | .pair b => b

def Valid (text : UInt8 → Bool) : Fragment → Prop
  | .plain b => text b
  | .pair b => fieldOctet b

/-- Restrict discretionary escaping only in the recommendation. -/
def Preferred (text : UInt8 → Bool) (f : Fragment) : Prop :=
  f.Valid text ∧ ∀ b, f = .pair b → text b = false

def escape (text : UInt8 → Bool) (b : UInt8) : Fragment :=
  if text b then .plain b else .pair b

@[simp] theorem octet_escape (text : UInt8 → Bool) (b : UInt8) :
    (escape text b).octet = b := by unfold escape; split <;> rfl

theorem preferred_escape (text : UInt8 → Bool) (h : fieldOctet b) :
    (escape text b).Preferred text := by
  cases e : text b <;> simp [escape, Preferred, Valid, e, h]

theorem matches_iff (h : Symbol e text) :
    Matches (.alt e (.ref "quoted-pair")) s ↔
      ∃ f : Fragment, f.Valid text ∧ s = f.spell := by
  rw [alt_iff, h s]
  change _ ∨ Syntax "quoted-pair" s ↔ _
  rw [quotedPair_iff]
  constructor
  · rintro (⟨b, rfl, hb⟩ | ⟨b, hb, rfl⟩)
    · exact ⟨.plain b, hb, rfl⟩
    · exact ⟨.pair b, hb, rfl⟩
  · rintro ⟨(_ | _), h, rfl⟩
    · exact .inl ⟨_, rfl, h⟩
    · exact .inr ⟨_, h, rfl⟩

/-- In either text alphabet a delimiter cannot occur unescaped in
the first byte of a fragment. -/
theorem Valid.not_delimiter {f : Fragment} (h : f.Valid text)
    (special : text b = false) (ne : b ≠ 92) :
    f.spell ++ s ≠ b :: t := by
  cases f <;> simp [Valid, spell] at h ⊢ <;> grind

theorem Valid.split {f g : Fragment} (a : f.Valid text) (b : g.Valid text)
    (slash : text 92 = false) (eq : f.spell ++ s = g.spell ++ t) :
    f = g ∧ s = t := by
  cases f <;> cases g <;> simp [Valid, spell] at a b eq ⊢ <;> grind

end Fragment

abbrev Quoted := List Fragment

namespace Quoted

def spell (q : Quoted) : Octets := 34 :: (q.flatMap Fragment.spell ++ [34])

def decode (q : Quoted) : Octets := q.map Fragment.octet

def Valid (q : Quoted) : Prop := ∀ f ∈ q, f.Valid qdtext

def Preferred (q : Quoted) : Prop := ∀ f ∈ q, f.Preferred qdtext

def Reads (s : Octets) (q : Quoted) : Prop := q.Valid ∧ s = q.spell

/-- A complete reading interprets the escapes exactly once. -/
def Represents (s value : Octets) : Prop := ∃ q, Reads s q ∧ q.decode = value

def encode (value : Octets) : Quoted := value.map (Fragment.escape qdtext)

theorem unit_iff (s) : Matches (.ref "quoted-unit") s ↔
    ∃ f : Fragment, f.Valid qdtext ∧ s = f.spell :=
  (rule "quoted-unit" (.alt (.ref "qdtext") (.ref "quoted-pair"))).trans
    (Fragment.matches_iff qdtext_symbol)

theorem matches_iff : Matches (.ref "quoted-string") s ↔ ∃ q, Reads s q := by
  have mark (x) : Matches (.ref "dquote") x ↔ x = [34] :=
    (rule "dquote" (.range 34 34)).trans (literal 34)
  rw [rule "quoted-string" (.seq (.ref "dquote")
    (.seq (.rep 0 none (.ref "quoted-unit")) (.ref "dquote"))), seq_iff]
  simp only [mark, seq_iff, repeats_iff unit_iff, Abnf.Repeats.spells, Reads, Valid, spell]
  constructor
  · rintro ⟨_, _, rfl, ⟨_, _, ⟨q, h, rfl⟩, rfl, rfl⟩, rfl⟩
    exact ⟨q, h, rfl⟩
  · rintro ⟨q, h, rfl⟩
    exact ⟨_, _, rfl, ⟨_, _, ⟨q, h, rfl⟩, rfl, rfl⟩, rfl⟩

theorem syntax_iff : Syntax "quoted-string" s ↔ ∃ q, Reads s q := matches_iff

@[simp] theorem decode_encode (s : Octets) : (encode s).decode = s := by
  simp [encode, decode, Function.comp_def]

theorem preferred_encode (ok : ∀ b ∈ s, fieldOctet b) : Preferred (encode s) := by
  intro _ mem
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp mem
  exact Fragment.preferred_escape _ (ok b hb)

theorem Preferred.valid (h : Preferred q) : Valid q := fun f m => (h f m).1

theorem roundtrip (ok : ∀ b ∈ s, fieldOctet b) : Represents (encode s).spell s :=
  ⟨_, ⟨(preferred_encode ok).valid, rfl⟩, decode_encode _⟩

private theorem body_prefix {x y : Quoted} (hx : Valid x) (hy : Valid y)
    (eq : x.flatMap Fragment.spell ++ 34 :: u = y.flatMap Fragment.spell ++ 34 :: v) :
    x = y ∧ u = v := by
  have delimiter {f : Fragment} (h : f.Valid qdtext) {s t} :
      f.spell ++ s ≠ 34 :: t := h.not_delimiter (by decide) (by decide)
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => simpa using eq
    | cons g ys =>
      exact (delimiter (hy g List.mem_cons_self) (by simpa using eq.symm)).elim
  | cons f xs ih =>
    obtain ⟨first, rest⟩ := List.forall_mem_cons.mp hx
    cases y with
    | nil => exact (delimiter first (by simpa using eq)).elim
    | cons g ys =>
      obtain ⟨next, tail⟩ := List.forall_mem_cons.mp hy
      simp only [List.flatMap_cons, List.append_assoc] at eq
      obtain ⟨rfl, remaining⟩ := first.split next (by decide) eq
      obtain ⟨rfl, rfl⟩ := ih rest tail remaining
      exact ⟨rfl, rfl⟩

/-- The closing quote is determined even if the following octets include
more quotes, separators, or arbitrary data in another grammar. -/
theorem prefix_free {x y : Quoted} (hx : Valid x) (hy : Valid y)
    (h : x.spell ++ u = y.spell ++ v) : x = y ∧ u = v :=
  body_prefix hx hy (by simpa [spell] using h)

theorem Reads.unique (h : Reads s x) (k : Reads s y) : x = y :=
  (prefix_free (u := []) (v := []) h.1 k.1 (by rw [← h.2, ← k.2])).1

theorem Represents.unique (h : Represents s x) (k : Represents s y) : x = y := by
  obtain ⟨a, ha, rfl⟩ := h
  obtain ⟨b, hb, rfl⟩ := k
  rw [ha.unique hb]

/-- Erasing redundant escapes is a retraction onto preferred spellings. -/
theorem Preferred.encode_decode (h : Preferred q) : encode (decode q) = q := by
  unfold encode decode
  rw [List.map_map]
  conv => rhs; rw [← List.map_id q]
  rw [List.map_inj_left]
  intro f hf
  obtain ⟨ok, needed⟩ := h f hf
  cases f with
  | plain b => simp [Fragment.octet, Fragment.escape, show qdtext b from ok]
  | pair b => simp [Fragment.octet, Fragment.escape, needed b rfl]

end Quoted

theorem Quoted.Valid.octets (h : Quoted.Valid q) : ∀ b ∈ q.decode, fieldOctet b := by
  intro b hb
  obtain ⟨f, mem, rfl⟩ := List.mem_map.mp hb
  have ok := h f mem
  cases f with
  | plain b =>
    simp [Fragment.Valid, qdtext] at ok
    exact ok.1.1
  | pair b => exact ok

theorem Quoted.Valid.fieldValue (h : Quoted.Valid q) : FieldValue q.spell := by
  have inner : ∀ b ∈ q.flatMap Fragment.spell, fieldOctet b := by
    intro b mem
    obtain ⟨f, hf, hb⟩ := List.mem_flatMap.mp mem
    have ok := h f hf
    cases f with
    | plain c =>
      simp [Fragment.Valid, qdtext] at ok
      have val := ok.1.1
      cases List.mem_singleton.mp hb
      exact val
    | pair c =>
      rcases List.mem_cons.mp hb with rfl | eq
      · decide
      · cases List.mem_singleton.mp eq
        exact ok
  refine ⟨List.forall_mem_cons.mpr ⟨by decide,
    List.forall_mem_append.mpr ⟨inner, by simp; decide⟩⟩, ?_, ?_⟩
  · simp [Quoted.spell]; decide
  · change ∀ b, ((34 :: q.flatMap Fragment.spell) ++ [34]).getLast? = some b → fieldVChar b
    rw [List.getLast?_concat]
    simp; decide

end Http
