import Http.MediaType

/-!
# Typed media type derivations
RFC 9110 §§5.6.4, 5.6.6 and 8.3.1. Forget the terminal bounds in
the generated ABNF tree. Retain the choice of alternative, each
semicolon and both OWS runs, even at ambiguous slot boundaries.
-/

namespace Http.MediaType
open Abnf

def syntaxTree := codec grammar "media-type"

private def token := codec grammar "token"
private def ows := codec grammar "OWS"
private def unit := codec grammar "quoted-unit"
private def value := codec grammar "parameter-value"
private def param := codec grammar "parameter"
private def slot := codec grammar "parameter-slot"

private theorem printed (c : Codec grammar (.ref k)) (v : c.Value) :
    Matches (.ref k) (renderOctets c v) := by
  rw [Matches, renderOctets_word]
  exact c.valid _

private theorem fixed (v : Codec.Terminal n n) : v.val = n := by
  have := v.property
  omega

private theorem unit_shape (v : unit.Value) :
    ∃ f : Fragment, f.Valid qdtext ∧ renderOctets unit v = f.spell :=
  (Quoted.unit_iff _).mp (printed unit v)

private def fragment (v : unit.Value) : Fragment :=
  let s := renderOctets unit v
  let b := s.getLast (by
    obtain ⟨_ | _, _, e⟩ := unit_shape v <;> simp [s, e, Fragment.spell])
  if s.length = 1 then .plain b else .pair b

private theorem fragment_read (v : unit.Value) :
    (fragment v).Valid qdtext ∧ renderOctets unit v = (fragment v).spell := by
  obtain ⟨f, ok, eq⟩ := unit_shape v
  have : fragment v = f := by
    unfold fragment
    cases f <;> simp [eq, Fragment.spell]
  exact this.symm ▸ And.intro ok eq

private def asValue : value.Value → ParameterValue :=
  Sum.elim (fun t => .token (renderOctets token t))
    (fun q : Codec.Terminal 34 34 × List unit.Value × Codec.Terminal 34 34 =>
      .quoted (q.2.1.map fragment))

private theorem value_read (v : value.Value) :
    (asValue v).Valid ∧ renderOctets value v = (asValue v).spell := by
  change Sum token.Value (Codec.Terminal 34 34 × List unit.Value × Codec.Terminal 34 34) at v
  rcases v with t | ⟨a, q, b⟩
  · exact ⟨matches_token.mp (printed token t), rfl⟩
  · constructor
    · change Quoted.Valid (q.map fragment)
      exact List.forall_mem_map.mpr fun u _ => (fragment_read u).1
    · change (a.val :: (q.flatMap unit.render ++ [b.val])).map UInt8.ofNat =
        Quoted.spell (q.map fragment)
      simp only [fixed, List.map_cons, List.map_append, List.map_flatMap, Quoted.spell, List.flatMap_map,
        show ∀ u, List.map UInt8.ofNat (unit.render u) = (fragment u).spell from
          fun u => (fragment_read u).2]
      rfl

private def asParameter (v : param.Value) : Parameter :=
  ⟨renderOctets token v.1, asValue v.2.2⟩

private theorem parameter_read (v : param.Value) :
    (asParameter v).Valid ∧ renderOctets param v = (asParameter v).spell := by
  change (token.Value × Codec.Terminal 61 61 × value.Value) at v
  obtain ⟨ok, eq⟩ := value_read v.2.2
  refine ⟨⟨matches_token.mp (printed token v.1), ok⟩, ?_⟩
  change (token.render v.1 ++ v.2.1.val :: value.render v.2.2).map UInt8.ofNat = _
  rw [List.map_append, List.map_cons, fixed]
  change _ = renderOctets token v.1 ++ 61 :: (asValue v.2.2).spell
  rw [← eq]
  rfl

private def asSlot (v : slot.Value) : Slot :=
  ⟨renderOctets ows v.1, renderOctets ows v.2.2.1, v.2.2.2.map asParameter⟩

private theorem slot_read (v : slot.Value) :
    (asSlot v).Valid ∧ renderOctets slot v = (asSlot v).spell := by
  change (ows.Value × Codec.Terminal 59 59 × ows.Value × Option param.Value) at v
  refine ⟨⟨matches_ows.mp (printed ows v.1), matches_ows.mp (printed ows v.2.2.1), ?_⟩, ?_⟩
  · intro p h
    obtain ⟨x, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact (parameter_read x).1
  · change (ows.render v.1 ++ v.2.1.val :: (ows.render v.2.2.1 ++
      v.2.2.2.toList.flatMap param.render)).map UInt8.ofNat = _
    change _ = renderOctets ows v.1 ++ 59 :: (renderOctets ows v.2.2.1 ++
      (v.2.2.2.map asParameter).toList.flatMap Parameter.spell)
    simp only [fixed, List.map_append, List.map_cons, List.map_flatMap,
      Option.toList_map, List.flatMap_map, show ∀ p, List.map UInt8.ofNat (param.render p) =
        (asParameter p).spell from fun p => (parameter_read p).2]
    rfl

/-- Total projection, including a choice of layout at each empty slot. -/
def fromTree (v : syntaxTree.Value) : MediaType :=
  ⟨⟨renderOctets token v.1, renderOctets token v.2.2.1⟩, v.2.2.2.map asSlot⟩

theorem fromTree_reads (v : syntaxTree.Value) :
    Reads (renderOctets syntaxTree v) (fromTree v) := by
  change (token.Value × Codec.Terminal 47 47 × token.Value × List slot.Value) at v
  refine ⟨⟨⟨matches_token.mp (printed token v.1), matches_token.mp (printed token v.2.2.1)⟩,
    List.forall_mem_map.mpr fun s _ => (slot_read s).1⟩, ?_⟩
  change (token.render v.1 ++ v.2.1.val :: (token.render v.2.2.1 ++
    v.2.2.2.flatMap slot.render)).map UInt8.ofNat = _
  change _ = renderOctets token v.1 ++ 47 :: (renderOctets token v.2.2.1 ++
    (v.2.2.2.map asSlot).flatMap Slot.spell)
  simp only [fixed, List.map_append, List.map_cons,
    List.map_flatMap, List.flatMap_map, show ∀ s, List.map UInt8.ofNat (slot.render s) =
      (asSlot s).spell from fun s => (slot_read s).2]
  rfl

private theorem slots_surjective (h : Parameters.Valid ps) :
    ∃ vs : List slot.Value, vs.map asSlot = ps := by
  induction ps with
  | nil => exact ⟨[], rfl⟩
  | cons a ps ih =>
    obtain ⟨ha, hp⟩ := List.forall_mem_cons.mp h
    obtain ⟨vs, rfl⟩ := ih hp
    have ok : Syntax "parameter-slot" a.spell := (Slot.matches_iff _).mpr ⟨a, ha, rfl⟩
    obtain ⟨v, eq⟩ := (syntax_render_iff slot).mp ok
    obtain ⟨hv, spell⟩ := slot_read v
    have one (s : Slot) : Parameters.Packed [s] :=
      ⟨fun _ => rfl, trivial⟩
    have same := (one a).unique (one (asSlot v))
      (by simpa [Parameters.Valid]) (by simpa [Parameters.Valid])
      (by simpa [Parameters.spell] using eq.trans spell)
    exact ⟨v :: vs, by simp [← (List.cons.inj same).1]⟩

/-- All layouts are realized by the derived type, including ones that
a particular deterministic parser will never choose. -/
theorem reads_iff_tree :
    Reads s m ↔ ∃ v, s = renderOctets syntaxTree v ∧ fromTree v = m := by
  constructor
  · rintro ⟨⟨⟨ht, hu⟩, ok⟩, rfl⟩
    obtain ⟨t, a⟩ := (syntax_render_iff token).mp (token_iff.mpr ht)
    obtain ⟨u, b⟩ := (syntax_render_iff token).mp (token_iff.mpr hu)
    obtain ⟨ps, c⟩ := slots_surjective ok
    let v : syntaxTree.Value :=
      (show token.Value × Codec.Terminal 47 47 × token.Value × List slot.Value from
        (t, ⟨47, by simp⟩, u, ps))
    have eq : fromTree v = m := by
      change MediaType.mk ⟨renderOctets token t, renderOctets token u⟩ (ps.map asSlot) = m
      rw [← a, ← b, c]
    exact ⟨v, by rw [(fromTree_reads v).2, eq], eq⟩
  · rintro ⟨v, rfl, rfl⟩
    exact fromTree_reads v

/-- The grammar's printer identifies exactly the layouts that agree
after packing. The order of exploration of the alternatives is immaterial. -/
theorem render_eq_iff (x y : syntaxTree.Value) :
    syntaxTree.render x = syntaxTree.render y ↔ (fromTree x).pack = (fromTree y).pack := by
  constructor
  · intro eq
    have same : renderOctets syntaxTree x = renderOctets syntaxTree y :=
      congrArg (List.map UInt8.ofNat) eq
    exact (fromTree_reads x).packed.unique (same.symm ▸ (fromTree_reads y).packed)
  · intro eq
    have same := (fromTree_reads x).packed.1.2.trans
      ((congrArg spell eq).trans (fromTree_reads y).packed.1.2.symm)
    simpa only [renderOctets_word] using congrArg (List.map UInt8.toNat) same

end Http.MediaType

namespace Http.Witness
open MediaType

/-- The SP can belong to either adjacent slot. A printer cannot have a
left inverse on all the trees. Even the two slots themselves survive
the canonicalization. -/
theorem ambiguous_ows :
    ∃ x y, renderOctets syntaxTree x = bytes "a/b; ;" ∧
      renderOctets syntaxTree y = bytes "a/b; ;" ∧ fromTree x ≠ fromTree y ∧
      (fromTree x).pack = (fromTree y).pack ∧
      (fromTree x).parameters.map Slot.item = [none, none] := by
  have read (ps : Parameters) (ok : ps.Valid) (eq : ps.spell = [59,32,59]) :
      Reads (bytes "a/b; ;") ⟨⟨[97], [98]⟩, ps⟩ :=
    ⟨⟨by simp [Essence.Valid, Token]; decide, ok⟩, by rw [spell]; simp only [eq]; rfl⟩
  obtain ⟨x, ex, hx⟩ := reads_iff_tree.mp
    (read [{after := [32]}, {}] (by simp [Parameters.Valid, Slot.Valid, OWS]; decide) rfl)
  obtain ⟨y, ey, hy⟩ := reads_iff_tree.mp
    (read [{}, {before := [32]}] (by simp [Parameters.Valid, Slot.Valid, OWS]; decide) rfl)
  exact ⟨x, y, ex.symm, ey.symm, by rw [hx, hy]; decide, by rw [hx, hy]; rfl, by rw [hx]; rfl⟩

end Http.Witness
