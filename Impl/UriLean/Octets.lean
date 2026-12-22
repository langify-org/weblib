import Uri.Octets

namespace Uri.Percent

def encodeBytes (bs : List UInt8) : String := String.ofList (bs.flatMap (spellByte false))

theorem encodeBytes_correct (bs) : Encodes bs (encodeBytes bs) := by
  rw [Encodes, encodeBytes, String.toList_ofList]
  exact ⟨data_spelling bs, spelled false bs⟩

def encodeWith (charset : String → List UInt8) (s : String) := encodeBytes (charset s)

theorem encodeWith_correct (charset s) : Transcodes charset s (encodeWith charset s) :=
  encodeBytes_correct _

def encodeData (s : String) := encodeWith (fun x => x.toUTF8.data.toList) s

theorem decode_data (s) : decode (encodeData s) = some s := by
  apply decode_iff.mpr
  refine ⟨_, (encodeBytes_correct _).2, ?_⟩
  apply ByteArray.ext
  exact Array.toList_inj.mp (by simp)

def normalize (foldCase : Bool) (s : String) : Option String :=
  (scan s.toList).map fun parts => String.ofList (parts.flatMap (Unit.normal foldCase))

theorem normalize_iff : normalize foldCase s = some t ↔ Rewrites foldCase s t := by
  simp only [normalize, Option.map_eq_some_iff, scan_iff, Rewrites]
  exact exists_congr fun _ => and_congr_right fun _ => eq_comm

end Uri.Percent
