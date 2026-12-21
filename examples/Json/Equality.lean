import Weblib

namespace Spelling
open JsonText JsonSchema

-- §8.2. A lone surrogate is grammatical, even though no scalar string has this encoding.
theorem unpaired : Grammatical r#""\uDEAD""# ∧ ¬∃ v, InstanceOf r#""\uDEAD""# v := by
  have h : Text r#""\uDEAD""# (.str [0xDEAD]) := ⟨[.str [0xDEAD]], by decide, .str⟩
  refine ⟨⟨_, h⟩, fun p => ?_⟩
  have scalar := ((instance_iff h).mp p).2
  rw [JsonText.Value.ScalarStrings] at scalar
  obtain ⟨s, eq⟩ := scalar
  have impossible := Units.decode_iff.mpr eq
  contradiction

-- §6 and §7. Change decimal notation, whitespace, and a non-BMP character at once.
theorem same (schema : Schema) :
    schema.AcceptsText r#"[1,"𝄞"]"# ↔ schema.AcceptsText r#"[ 1.0e+0, "\uD834\uDD1E" ]"# := by
  let sound := Units.encode "𝄞"
  let check (s : String) (n : Number) (one : n.exactValue = 1)
      (lex : spells [.beginArray, .num n, .comma, .str sound, .endArray] s.toList) :
      InstanceOf s (.arr [.num 1, .str "𝄞"]) :=
    ⟨.arr [.num n, .str sound], ⟨_, lex, .array .num (.more .str .done)⟩,
      by simp [model, Model.interpret, sound, List.mapM_cons, one]⟩
  have a := check r#"[1,"𝄞"]"# ⟨false, 1, 0⟩ (by decide +kernel) (by decide +revert)
  have b := check r#"[ 1.0e+0, "\uD834\uDD1E" ]"# ⟨false, 10, -1⟩ (by decide +kernel) (by decide +revert)
  exact (a.equivalent_iff b).mp rfl schema

end Spelling
