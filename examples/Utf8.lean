import JsonTextDecide
import Abnf.Witness

/-! RFC 3629 §§3–4. A word at the edge of each forbidden interval.
The last example connects the grammar directly to the JSON byte parser. -/
open Utf8

example : Valid "京𝄞".toUTF8 :=
  (valid_iff_encodes _).mpr ⟨_, rfl⟩

example : Valid (ByteArray.mk #[0xF4, 0x8F, 0xBF, 0xBF]) := by prove_abnf

-- Above U+10FFFF, encoded surrogate, overlong encoding of '/', missing tail.
example : ¬Valid (ByteArray.mk #[0xF4, 0x90, 0x80, 0x80]) := by prove_abnf
example : ¬Valid (ByteArray.mk #[0xED, 0xA0, 0x80]) := by prove_abnf
example : ¬Valid (ByteArray.mk #[0xC0, 0xAF]) := by prove_abnf
example : ¬Valid (ByteArray.mk #[0xE2, 0x82]) := by prove_abnf

example : JsonText.parseBytes (ByteArray.mk #[34, 0xED, 0xA0, 0x80, 34]) = none :=
  JsonText.parseBytes_invalid (by prove_abnf)

-- Escaped code units in JSON source are ASCII and travel as valid UTF-8.
example : Valid (r#""\uD800""#).toUTF8 :=
  (valid_iff_encodes _).mpr ⟨_, rfl⟩
