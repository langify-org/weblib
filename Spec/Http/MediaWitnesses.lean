import Http.ContentType
import Http.Grouping
import Http.MediaSyntax

/-!
# Distinguishing cases for media type interpretation
RFC 9110 §§5.6.4, 5.6.6, 8.3.1–8.3.2. Each example gives a derivation
in the specification. By `Media.Represents.unique`, any other derivation
of the same input has the very same ordered data. These are not
theorems about the behavior of a particular external implementation.
-/

namespace Http.Witness

private theorem ab (ps : Parameters) (valid : ps.Valid) :
    MediaType.Valid ⟨⟨[97], [98]⟩, ps⟩ :=
  ⟨by simp [Essence.Valid, Token]; decide, valid⟩

/-- Even a case-only difference in names is a duplicate (RFC 6838
§4.3). HTTP syntax still preserves the two different spellings. -/
theorem duplicate :
    let m : Media := ⟨⟨bytes "a", bytes "b"⟩, [(bytes "x", bytes "1"), (bytes "X", bytes "2")]⟩
    Media.Represents (bytes "a/b;x=1;X=2") m ∧ ¬ m.UniqueNames := by
  refine ⟨⟨_, ⟨ab [{item := some ⟨[120], .token [49]⟩}, {item := some ⟨[88], .token [50]⟩}]
    ?_, rfl⟩, rfl⟩, ?_⟩
  · simp [Parameters.Valid, Slot.Valid, OWS, Parameter.Valid, ParameterValue.Valid, Token]
    decide
  · unfold Media.UniqueNames
    decide +kernel

theorem repeated_equal :
    let m : Media := ⟨⟨bytes "a", bytes "b"⟩, [(bytes "x", bytes "1"), (bytes "x", bytes "1")]⟩
    Media.Represents (bytes "a/b;x=1;x=1") m ∧ ¬ m.UniqueNames := by
  refine ⟨⟨_, ⟨ab [{item := some ⟨[120], .token [49]⟩}, {item := some ⟨[120], .token [49]⟩}]
    ?_, rfl⟩, rfl⟩, ?_⟩
  · simp [Parameters.Valid, Slot.Valid, OWS, Parameter.Valid, ParameterValue.Valid, Token]
    decide
  · unfold Media.UniqueNames
    decide +kernel

/-- A pair can quote a letter even when a sender would normally
prefer its unescaped spelling. -/
theorem escaped_letter :
    Media.Represents (bytes "a/b;x=\"\\a\"")
      ⟨⟨bytes "a", bytes "b"⟩, [(bytes "x", bytes "a")]⟩ := by
  refine ⟨_, ⟨ab [{item := some ⟨[120], .quoted [.pair 97]⟩}] ?_, rfl⟩, rfl⟩
  simp [Parameters.Valid, Slot.Valid, OWS, Parameter.Valid, ParameterValue.Valid, Token,
    Quoted.Valid, Fragment.Valid]
  decide

/-- Neither semicolon is required to introduce a parameter. -/
theorem empty_slots :
    Media.Represents (bytes "a/b;;") ⟨⟨bytes "a", bytes "b"⟩, []⟩ := by
  refine ⟨_, ⟨ab [{}, {}] ?_, rfl⟩, rfl⟩
  simp [Parameters.Valid, Slot.Valid, OWS]

/-- A star is legal in the parameter name. A field-specific extension
decoder can subsequently choose to interpret the value. -/
theorem starred_name :
    Media.Represents (bytes "a/b;x*=a")
      ⟨⟨bytes "a", bytes "b"⟩, [(bytes "x*", bytes "a")]⟩ := by
  refine ⟨_, ⟨ab [{item := some ⟨[120, 42], .token [97]⟩}] ?_, rfl⟩, rfl⟩
  simp [Parameters.Valid, Slot.Valid, OWS, Parameter.Valid, ParameterValue.Valid, Token]
  decide

theorem starred_encoding :
    Media.Represents (bytes "a/b;x*=utf-8''a")
      ⟨⟨bytes "a", bytes "b"⟩, [(bytes "x*", bytes "utf-8''a")]⟩ := by
  refine ⟨_, ⟨ab [{item := some ⟨[120, 42], .token [117,116,102,45,56,39,39,97]⟩}]
    ?_, rfl⟩, rfl⟩
  simp [Parameters.Valid, Slot.Valid, OWS, Parameter.Valid, ParameterValue.Valid, Token]
  decide

/-- Two consecutive backslashes are one pair. The following quote
closes the value. The next attribute is still visible. -/
theorem charset_after_backslash :
    Media.Represents (bytes "a/b;x=\"\\\\\";charset=z")
      ⟨⟨bytes "a", bytes "b"⟩, [(bytes "x", bytes "\\"), (bytes "charset", bytes "z")]⟩ := by
  refine ⟨_, ⟨ab [{item := some ⟨[120], .quoted [.pair 92]⟩},
    {item := some ⟨[99,104,97,114,115,101,116], .token [122]⟩}] ?_, rfl⟩, rfl⟩
  simp [Parameters.Valid, Slot.Valid, OWS, Parameter.Valid, ParameterValue.Valid, Token,
    Quoted.Valid, Fragment.Valid]
  decide

/-- A single SP before the equals sign is already outside the grammar.
Use the derived ABNF codec here, independently of the linear scanner. -/
theorem before_equals : ¬ Syntax "Content-Type" (bytes "a/b;x =y") := by
  rw [Syntax, Abnf.Accepts, ← (Abnf.codec grammar "Content-Type").parse_iff]
  decide +kernel

theorem after_equals : ¬ Syntax "Content-Type" (bytes "a/b;x= y") := by
  rw [Syntax, Abnf.Accepts, ← (Abnf.codec grammar "Content-Type").parse_iff]
  decide +kernel

/-- The first and last valid declarations would select inequivalent
media types. The section as received cannot indicate either singleton. -/
theorem conflicting_types :
    let first : Media := ⟨⟨bytes "a", bytes "b"⟩, []⟩
    let last : Media := ⟨⟨bytes "a", bytes "c"⟩, []⟩
    let headers : Section := [⟨bytes "Content-Type", bytes "a/b"⟩, ⟨bytes "content-type", bytes "a/c"⟩]
    ContentType.Value (bytes "a/b") first ∧ ContentType.Value (bytes "a/c") last ∧
    (∀ r, ¬Media.Equivalent r first last) ∧
    ContentType.Observes headers (.repeated (bytes "a/b") (bytes "a/c") []) ∧
    ¬ ∃ m, ContentType.Indicates headers m := by
  have sel : Selects ContentType.name
      [⟨bytes "Content-Type", bytes "a/b"⟩, ⟨bytes "content-type", bytes "a/c"⟩]
      [bytes "a/b", bytes "a/c"] := .keep rfl (.keep rfl .nil)
  have b : Media.Encodable ⟨⟨[97], [98]⟩, []⟩ := by
    simp [Media.Encodable, Essence.Valid, Token]; decide
  have c : Media.Encodable ⟨⟨[97], [99]⟩, []⟩ := by
    simp [Media.Encodable, Essence.Valid, Token]; decide
  exact ⟨⟨b.fieldValue, b.represents⟩, ⟨c.fieldValue, c.represents⟩,
    fun _ same => (by decide +kernel : Essence.fold ⟨[97], [98]⟩ ≠ Essence.fold ⟨[97], [99]⟩) same.1,
    sel, fun ⟨_, h⟩ => ContentType.repeated_not_indicated sel h⟩

/-- §8.3.1. The four example forms have a common preferred
transmission spelling. This statement includes parsing each source,
the case rule for charset and the duplicate-name check. -/
theorem html_charset (s : Octets)
    (member : s ∈ [bytes "text/html;charset=utf-8", bytes "Text/HTML;Charset=\"utf-8\"",
      bytes "text/html; charset=\"utf-8\"", bytes "text/html;charset=UTF-8"]) :
    ContentType.Rewrites .standard s (bytes "text/html;charset=utf-8") := by
  have one (e : Essence) (l k : Octets) (v : ParameterValue)
      (ok : e.Valid) (ws : OWS l) (key : Token k) (value : v.Valid)
      (raw : s = (MediaType.mk e [{after := l, item := some ⟨k, v⟩}]).spell)
      (visible : FieldValue s)
      (normal : (Media.mk e [(k, v.decode)]).normalize .standard =
        ⟨⟨bytes "text", bytes "html"⟩, [(bytes "charset", bytes "utf-8")]⟩) :
      ContentType.Rewrites .standard s (bytes "text/html;charset=utf-8") := by
    refine ⟨⟨e, [(k, v.decode)]⟩, ⟨visible, _, ⟨⟨ok, ?_⟩, raw⟩, rfl⟩, ?_, ?_⟩
    · simp [Parameters.Valid, Slot.Valid, Parameter.Valid, ws, key, value, show OWS [] by simp [OWS]]
    · have ty : foldCase e.type = bytes "text" :=
        congrArg (fun m : Media => m.type) normal
      simp [Media.CommonParameters, Media.UniqueNames, ty,
        show bytes "text" ≠ bytes "multipart" by decide +kernel]
    · rw [normal]; rfl
  have token : Token (bytes "utf-8") := by unfold Token; decide +kernel
  have quoted := (ParameterValue.quoted_token token).1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact one ⟨bytes "text", bytes "html"⟩ [] (bytes "charset") (.token (bytes "utf-8"))
      (by unfold Essence.Valid Token; decide +kernel) (by simp [OWS]) (by unfold Token; decide +kernel)
      token rfl (by unfold FieldValue; decide +kernel) rfl
  · exact one ⟨bytes "Text", bytes "HTML"⟩ [] (bytes "Charset") _ (by
      unfold Essence.Valid Token; decide +kernel) (by simp [OWS]) (by unfold Token; decide +kernel)
      quoted rfl (by unfold FieldValue; decide +kernel) rfl
  · exact one ⟨bytes "text", bytes "html"⟩ [32] (bytes "charset") _ (by
      unfold Essence.Valid Token; decide +kernel) (by simp [OWS]; decide) (by unfold Token; decide +kernel)
      quoted rfl (by unfold FieldValue; decide +kernel) rfl
  · exact one ⟨bytes "text", bytes "html"⟩ [] (bytes "charset") (.token (bytes "UTF-8"))
      (by unfold Essence.Valid Token; decide +kernel) (by simp [OWS]) (by unfold Token; decide +kernel)
      (by unfold ParameterValue.Valid; unfold Token; decide +kernel) rfl
      (by unfold FieldValue; decide +kernel) rfl

/-- §§5.2–5.3 and 8.3. A delimiter inserted across an open quote
becomes *data*. Neither input is a media type. Every choice of
separator OWS produces a legal but fabricated singleton, and the
parameter value recovers that exact choice of whitespace. -/
theorem spliced_type (ws : OWS pad) :
    let a := bytes "a/b;x=\""
    let b := bytes "\""
    let fs := [Field.mk ContentType.name a, Field.mk ContentType.name b]
    let raw := a ++ 44 :: (pad ++ b)
    let fabricated : Media := ⟨⟨bytes "a", bytes "b"⟩, [(bytes "x", 44 :: pad)]⟩
    ¬ Syntax "media-type" a ∧ ¬ Syntax "media-type" b ∧
    (¬ ∃ m, ContentType.Indicates fs m) ∧ Combined ContentType.name fs raw ∧
    ContentType.Value raw fabricated ∧ fabricated.CommonParameters := by
  have left : FieldValue [97,47,98,59,120,61,34,44] := by simp [FieldValue]; decide
  have right : FieldValue [34] := by simp [FieldValue]; decide
  have shape : Quoted.Valid ((44 :: pad).map Fragment.plain) := by
    have quotable : ∀ b, wsp b → qdtext b := by decide +kernel
    exact List.forall_mem_map.mpr (List.forall_mem_cons.mpr
      ⟨show qdtext 44 by decide, fun b m => quotable b (ws b m)⟩)
  have selected : Selects ContentType.name
      [⟨ContentType.name, bytes "a/b;x=\""⟩, ⟨ContentType.name, bytes "\""⟩]
      [bytes "a/b;x=\"", bytes "\""] := .keep rfl (.keep rfl .nil)
  refine ⟨?_, ?_, fun ⟨_, h⟩ => ContentType.repeated_not_indicated selected h,
    ⟨_, selected, .more ws .one⟩, ⟨left.between (by simp) ws right (by decide +kernel), ?_⟩, ?_⟩
  · rw [Syntax, Abnf.Accepts, ← MediaType.syntaxTree.parse_iff]
    decide +kernel
  · rw [Syntax, Abnf.Accepts, ← MediaType.syntaxTree.parse_iff]
    decide +kernel
  · have flat (xs : Octets) :
        (xs.map Fragment.plain).flatMap Fragment.spell = xs := by
      induction xs <;> simp [*, Fragment.spell]
    refine ⟨_, ⟨ab [{item := some ⟨[120], .quoted ((44 :: pad).map Fragment.plain)⟩}]
      ?_, ?_⟩, ?_⟩
    · simp [Parameters.Valid, Slot.Valid, OWS, Parameter.Valid, ParameterValue.Valid, Token]
      exact ⟨by decide, shape⟩
    · simp only [MediaType.spell, Parameters.spell, List.flatMap_cons, Slot.spell, Option.toList_some,
        Parameter.spell, ParameterValue.spell, Quoted.spell, flat, List.flatMap_nil, List.append_nil]
      rfl
    · have eq : Quoted.decode ((44 :: pad).map Fragment.plain) = 44 :: pad := by
        simp [Quoted.decode, Function.comp_def, Fragment.octet]
      change Media.mk _ [([120], Quoted.decode _)] = _
      rw [eq]
      rfl
  · simp [Media.CommonParameters, Media.UniqueNames,
      show foldCase (bytes "a") ≠ bytes "multipart" by decide +kernel]

/-- The same example rules out generalizing separator independence
to an arbitrary field grammar. Even the *set* of possible parameter
readings can change after committing to a particular join. -/
theorem padding_matters :
    ¬ JoinInvariant ContentType.Value ContentType.name
      [⟨ContentType.name, bytes "a/b;x=\""⟩, ⟨ContentType.name, bytes "\""⟩] := by
  intro uniform
  obtain ⟨_, _, _, left, x, _⟩ := spliced_type (pad := []) (by simp [OWS])
  obtain ⟨_, _, _, right, y, _⟩ := spliced_type (pad := [32]) (by simp [OWS]; decide)
  have eq := ((uniform left right _).mp x).2.unique y.2
  contradiction

end Http.Witness
