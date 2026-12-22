import Http.Date

/-!
# Representability in IMF-fixdate
RFC 9110 §5.6.7. Construct a typed derivation. The ABNF printer supplies
all punctuation and padding. Weekday validity and the upper bound
on years suffice to fill the fixed-width slots without loss.
-/

namespace Http.Date

private def digit (n : Nat) : Digit := ⟨48 + n % 10, by omega⟩

private def two (n : Nat) : Digits 2 := #v[digit (n / 10), digit n]

private def four (n : Nat) : Digits 4 :=
  #v[digit (n / 1000), digit (n / 100), digit (n / 10), digit n]

private theorem two_eq {n : Nat} (h : n < 100) : decimal (two n) = n := by
  change 10 * (10 * 0 + (48 + n/10%10 - 48)) + (48 + n%10 - 48) = n
  omega

private theorem four_eq {n : Nat} (h : n < 10000) : decimal (four n) = n := by
  change 10 * (10 * (10 * (10 * 0 + (48 + n/1000%10 - 48)) + (48 + n/100%10 - 48)) +
    (48 + n/10%10 - 48)) + (48 + n%10 - 48) = n
  omega

/-- The checked, preferred spelling, before erasing its type. -/
def preferred {table : Timestamp.LeapTable} {t : Timestamp} {w : Nat}
    (valid : t.Valid table w) (_width : t.year < 10000) : imf.Value :=
  let weekday := Labels.shortDays.get ⟨w-1, by have := valid.bounds; omega⟩
  let month := Labels.months.get ⟨t.month-1, by have := valid.bounds; omega⟩
  let tod : time.Value :=
    (two t.hour, literal 58, two t.minute, literal 58, two t.second)
  let sp := literal 32
  (weekday, literal 44, sp, (two t.day, sp, month, sp, four t.year), sp, tod, sp,
    literal 71, literal 77, literal 84)

theorem preferred_parts {t : Timestamp} (valid : t.Valid table w) (width : t.year < 10000) :
    fromIMF (preferred valid width) = ⟨.imf, w, t⟩ := by
  have bounds := valid.bounds
  have hour := valid.2.2.1
  have minute := valid.2.2.2.1
  have wd : w-1+1 = w := by omega
  have month : t.month-1+1 = t.month := by omega
  simp only [fromIMF, preferred, Labels.index_get, stamp, four_eq width, wd, month,
    two_eq (n := t.day) (by omega), two_eq (n := t.hour) (by omega),
    two_eq (n := t.minute) (by omega), two_eq (n := t.second) (by omega)]

theorem preferred_sends {t : Timestamp} (valid : t.Valid table w) (width : t.year < 10000) :
    Sends table (spell (.inl (preferred valid width))) t :=
  ⟨⟨.imf, w, t⟩, ⟨_, rfl, preferred_parts valid width⟩, rfl, rfl, valid⟩

theorem writable_iff {t : Timestamp} :
    (∃ s, Sends table s t) ↔ t.year < 10000 ∧ ∃ w, t.Valid table w :=
  ⟨fun ⟨_, h⟩ => h.writable, fun ⟨width, _, valid⟩ => ⟨_, preferred_sends valid width⟩⟩

/-- Every recovered instant with a four-digit year has exactly one
forwardable timestamp. The next reader need not know the original
clock, fallback formats or initial century to recover that instant. -/
theorem Robust.relay (h : Robust table century now extra s t) (width : t.year < 10000) :
    ∃ out, Sends table out t ∧ (∀ other, Sends table other t → other = out) ∧
      ∀ epoch clock, Receives table epoch clock out t := by
  obtain ⟨out, sent⟩ := writable_iff.mpr ⟨width, h.valid⟩
  exact ⟨out, sent, fun _ h' => h'.unique sent, sent.receive⟩

end Http.Date
