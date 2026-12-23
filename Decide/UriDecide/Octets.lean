import Uri.Octets

namespace Uri.Percent

def encodeBytes (bs : List UInt8) : String := String.ofList (bs.flatMap (spellByte false))

private theorem upperHex_eq {c : Char} {n : Nat} (h : UpperHex c n) : c = hexChar n := by
  have lt : n < 16 := by rcases h with ⟨lt, _⟩ | ⟨_, lt, _⟩ <;> omega
  have hk := upper_hex lt
  apply Char.toNat_inj.mp
  rcases h with ⟨_, hc⟩ | ⟨_, _, hc⟩ <;> rcases hk with ⟨_, hk⟩ | ⟨_, _, hk⟩ <;> omega

private theorem data_eq {bs : List UInt8} {cs : List Char} (h : Data bs cs) :
    cs = bs.flatMap (spellByte false) := by
  induction h with
  | empty => rfl
  | plain ok _ ih => simp [spellByte, ok, ih]
  | encoded bad hh hl _ ih => simp [spellByte, bad, upperHex_eq hh, upperHex_eq hl, ih]

theorem encodeBytes_correct (bs) : Encodes bs (encodeBytes bs) := by
  rw [Encodes, encodeBytes, String.toList_ofList]
  exact ⟨data_spelling bs, spelled false bs⟩

theorem encodeBytes_iff (bs : List UInt8) (s : String) :
    encodeBytes bs = s ↔ Encodes bs s := by
  constructor
  · rintro rfl; exact encodeBytes_correct bs
  · rintro ⟨hd, _⟩
    apply String.toList_injective
    rw [encodeBytes, String.toList_ofList, data_eq hd]

def encodeWith (charset : String → List UInt8) (s : String) := encodeBytes (charset s)

theorem encodeWith_correct (charset s) : Transcodes charset s (encodeWith charset s) :=
  encodeBytes_correct _

theorem encodeWith_iff (charset : String → List UInt8) (s out : String) :
    encodeWith charset s = out ↔ Transcodes charset s out :=
  encodeBytes_iff (charset s) out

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
