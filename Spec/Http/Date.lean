import Http.DateParts

/-!
# Sending and receiving UTC timestamps
RFC 9110 §5.6.7. A four-digit IMF-fixdate requires no current clock.
The receiver also accepts both obsolete forms. Field-specific recovery
on other inputs is separate from this case-sensitive grammar.
-/

namespace Http.Date

def Receives (table : Timestamp.LeapTable) (century : Century) (now : Timestamp)
    (s : Octets) (t : Timestamp) : Prop :=
  ∃ p, Reads s p ∧ Interprets table century now p t

def Sends (table : Timestamp.LeapTable) (s : Octets) (t : Timestamp) : Prop :=
  ∃ p, Reads s p ∧ p.format = .imf ∧ p.stamp = t ∧ t.Valid table p.weekday

/-- Additional formats a particular field allows. An extra reading
cannot override a valid HTTP-date. This profile still requires the
recovered result to be a valid UTC timestamp under the same calendar
and leap history, even when the input gives no weekday. -/
def Robust (table : Timestamp.LeapTable) (century : Century) (now : Timestamp)
    (extra : Octets → Timestamp → Prop) (s : Octets) (t : Timestamp) : Prop :=
  Receives table century now s t ∨
    ((¬∃ u, Receives table century now s u) ∧ extra s t ∧ ∃ w, t.Valid table w)

theorem Robust.valid (h : Robust table century now extra s t) : ∃ w, t.Valid table w := by
  rcases h with ⟨p, _, _, _, valid⟩ | ⟨_, _, valid⟩
  · exact ⟨p.weekday, valid⟩
  · exact valid

theorem Receives.unique (a : Receives table century now s t) (b : Receives table century now s u) :
    t = u := by
  obtain ⟨_, ha, a⟩ := a
  obtain ⟨_, hb, b⟩ := b
  cases ha.unique hb
  exact a.unique b

theorem Sends.receive (h : Sends table s t) (century : Century) (now : Timestamp) :
    Receives table century now s t := by
  obtain ⟨p, read, imf, rfl, valid⟩ := h
  exact ⟨p, read, by simp [Year, imf], rfl, valid⟩

theorem Sends.fixed_width (h : Sends table s t) : s.length = 29 := by
  obtain ⟨_, read, fmt, _⟩ := h
  obtain ⟨v, rfl, _⟩ := read.preferred fmt
  exact (List.length_map ..).trans (imf_length v)

theorem Sends.writable (h : Sends table s t) : t.year < 10000 ∧ ∃ w, t.Valid table w := by
  obtain ⟨p, read, fmt, rfl, valid⟩ := h
  obtain ⟨v, _, rfl⟩ := read.preferred fmt
  exact ⟨decimal_bound (n := 4) v.2.2.2.1.2.2.2.2, _, valid⟩

private theorem same_label (t : Labels α n) (x y : α)
    (eq : (t.index x).val = (t.index y).val) : x = y := by
  simpa [Labels.get_index] using congrArg t.get (Fin.ext eq)

private theorem same_literal {n} (x y : Literal n) : x = y :=
  Subtype.ext (by have := x.property; have := y.property; omega)

private theorem imf_unique (x y : imf.Value) (eq : fromIMF x = fromIMF y) : x = y := by
  let d := Digits 2
  let sp := Literal 32
  let z := Literal 71 × Literal 77 × Literal 84
  let date := d × sp × month.Value × sp × Digits 4
  let clock := d × Literal 58 × d × Literal 58 × d
  change shortName.Value × Literal 44 × sp × date × sp × clock × sp × z at x y
  rcases x with ⟨w, c, a, ⟨day, b, m, e, year⟩, f, ⟨h, g, i, j, s⟩, k, u, v, r⟩
  rcases y with ⟨w', c', a', ⟨day', b', m', e', year'⟩, f', ⟨h', g', i', j', s'⟩, k', u', v', r'⟩
  simp only [fromIMF, stamp, Parts.mk.injEq, Timestamp.mk.injEq, Nat.add_right_cancel_iff,
    true_and] at eq
  obtain ⟨wd, yr, mo, dy, hr, mi, sec⟩ := eq
  cases same_label Labels.shortDays w w' wd
  cases same_label Labels.months m m' mo
  cases decimal_unique yr
  cases decimal_unique dy
  cases decimal_unique hr
  cases decimal_unique mi
  cases decimal_unique sec
  repeat' first | rfl | apply Prod.ext | apply same_literal

theorem Sends.unique (a : Sends table s t) (b : Sends table u t) : s = u := by
  obtain ⟨_, ha, fa, ea, va⟩ := a
  obtain ⟨_, hb, fb, eb, vb⟩ := b
  obtain ⟨x, rfl, rfl⟩ := ha.preferred fa
  obtain ⟨y, rfl, rfl⟩ := hb.preferred fb
  have same : fromIMF x = fromIMF y :=
    Parts.mk.injEq .. |>.mpr ⟨fa.trans fb.symm, va.weekday vb, ea.trans eb.symm⟩
  rw [imf_unique x y same]

end Http.Date
