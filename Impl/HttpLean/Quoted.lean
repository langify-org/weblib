import Http.Quoted

/-!
# Quoted strings with a remainder
RFC 9110 §5.6.4. Scan through the matching closing mark without
searching for possible endings. The accumulator is in reverse order.
-/

namespace Http
namespace Quoted

private def body : Octets → Quoted → Option (Quoted × Octets)
  | [], _ => none
  | b :: bs, acc =>
    if b = 34 then some (acc.reverse, bs)
    else if b = 92 then
      match bs with
      | [] => none
      | c :: cs => if fieldOctet c then body cs (.pair c :: acc) else none
    else if qdtext b then body bs (.plain b :: acc) else none

private theorem body_sound (h : body s acc = some (q, rest)) :
    ∃ xs : Quoted, xs.Valid ∧ s = xs.flatMap Fragment.spell ++ 34 :: rest ∧ q = acc.reverse ++ xs := by
  induction s, acc using body.induct with
  | case1 => simp [body] at h
  | case2 bs acc =>
    rw [body.eq_def] at h
    simp at h
    exact ⟨[], by simp [Valid, h.1, h.2]⟩
  | case3 | case5 | case7 => rw [body.eq_def] at h; simp_all
  | case4 acc c cs good _ ih =>
    obtain ⟨xs, ok, eq, out⟩ := ih (by simpa [body, good] using h)
    refine ⟨.pair c :: xs, List.forall_mem_cons.mpr ⟨good, ok⟩, ?_, ?_⟩
    · simp [Fragment.spell, eq]
    · simpa using out
  | case6 b bs acc mark escape good ih =>
    obtain ⟨xs, ok, eq, out⟩ := ih (by rw [body.eq_def] at h; simpa [mark, escape, good] using h)
    refine ⟨.plain b :: xs, List.forall_mem_cons.mpr ⟨good, ok⟩, ?_, ?_⟩
    · simp [Fragment.spell, eq]
    · simpa using out

private theorem body_complete (h : Valid q) (acc : Quoted) (rest : Octets) :
    body (q.flatMap Fragment.spell ++ 34 :: rest) acc = some (acc.reverse ++ q, rest) := by
  induction q generalizing acc with
  | nil => rw [body.eq_def]; simp
  | cons f xs ih =>
    obtain ⟨ok, tail⟩ := List.forall_mem_cons.mp h
    cases f with
    | plain b =>
      have ht : qdtext b := ok
      simp [Fragment.Valid, qdtext] at ok
      rw [body.eq_def]
      simpa [Fragment.spell, ht, ok] using ih tail (.plain b :: acc)
    | pair b =>
      simpa [body, Fragment.spell, show fieldOctet b from ok] using ih tail (.pair b :: acc)

/-- Read one quoted-string, leaving any suffix outside it untouched. -/
def scan : Octets → Option (Quoted × Octets)
  | [] => none
  | b :: bs => if b = 34 then body bs [] else none

theorem scan_iff : scan s = some (q, rest) ↔ Valid q ∧ s = q.spell ++ rest := by
  constructor
  · intro h
    cases s with
    | nil => contradiction
    | cons b bs =>
      rw [scan] at h
      split at h
      · subst b
        obtain ⟨xs, ok, rfl, rfl⟩ := body_sound h
        exact ⟨ok, by simp [spell]⟩
      · contradiction
  · rintro ⟨ok, rfl⟩
    simpa [scan, spell] using body_complete ok [] rest

end Quoted

def parseQuoted (s : Octets) : Option Quoted := do
  let (q, []) ← Quoted.scan s | none
  return q

theorem parseQuoted_iff : parseQuoted s = some q ↔ Quoted.Reads s q := by
  simp [parseQuoted, Option.bind_eq_some_iff, Quoted.scan_iff, Quoted.Reads]
  constructor
  · rintro ⟨a, _ | ⟨b, bs⟩, ha, eq⟩
    · cases eq
      simpa using ha
    · contradiction
  · exact fun h => ⟨q, [], by simpa, rfl⟩

def unquote (s : Octets) := (parseQuoted s).map Quoted.decode

theorem unquote_iff : unquote s = some value ↔ Quoted.Represents s value := by
  simp [unquote, Option.map_eq_some_iff, parseQuoted_iff, Quoted.Represents]

end Http
