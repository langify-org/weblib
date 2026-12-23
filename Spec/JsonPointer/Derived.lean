import Abnf.Codec
import JsonPointer.Grammar

/-! A second route from RFC 6901 syntax to keys. Interpret the branches of
the grammar directly, then compare with the split-and-unescape decoder. -/
namespace JsonPointer.Derived
open Abnf

def pointer := codec grammar "json-pointer"
private def raw := codec grammar "unescaped"
private def escape := codec grammar "escaped"

private abbrev Piece := Sum raw.Value escape.Value

private def code : raw.Value → Nat
  | .inl (.inl n) => n.val
  | .inl (.inr n) => n.val
  | .inr n => n.val

private def character : Piece → Char
  | .inl n => Char.ofNat (code n)
  | .inr (_, .inl _) => '~'
  | .inr (_, .inr _) => '/'

private def keys (v : List (Codec.Terminal 47 47 × List Piece)) : List String :=
  v.map fun (_, token) => String.ofList (token.map character)

def parse (s : String) := (pointer.parse (s.toList.map Char.toNat)).map keys

private theorem ordinary (v : raw.Value) :
    spell (Char.ofNat (code v)) = (raw.render v).map Char.ofNat := by
  have single : raw.render v = [code v] := by rcases v with ((a|b)|c) <;> rfl
  have bounds : code v ≠ 47 ∧ code v ≠ 126 := by
    rcases v with ((⟨n,h⟩|⟨n,h⟩)|⟨n,h⟩) <;> simp only [code] <;> omega
  rw [single]
  suffices Char.ofNat (code v) ≠ '/' ∧ Char.ofNat (code v) ≠ '~' by
    simp [spell, this.1, this.2]
  simp only [Ne, ← Char.toNat_inj]
  unfold Char.ofNat
  split
  · exact bounds
  · decide

private theorem spelling (p : Piece) :
    spell (character p) = ((Sum.elim raw.render escape.render) p).map Char.ofNat := by
  rcases p with v | ⟨⟨n, h⟩, (⟨m, k⟩ | ⟨m, k⟩)⟩
  · exact ordinary v
  · obtain rfl : n = 126 := by omega
    obtain rfl : m = 48 := by omega
    rfl
  · obtain rfl : n = 126 := by omega
    obtain rfl : m = 49 := by omega
    rfl

private theorem print_keys (v : pointer.Value) :
    (encode (keys v)).toList = (pointer.render v).map Char.ofNat := by
  change List (Codec.Terminal 47 47 × List Piece) at v
  change (encode (keys v)).toList =
    (v.flatMap fun (sep, token) => [sep.val] ++
      token.flatMap (Sum.elim raw.render escape.render)).map Char.ofNat
  simp only [encode, keys, String.toList_ofList, List.map_flatMap]
  rw [List.flatMap_map]
  apply congrArg (fun f => v.flatMap f)
  funext pair
  obtain ⟨⟨n, h⟩, token⟩ := pair
  obtain rfl : n = 47 := by omega
  simp only [segment, String.toList_append, encodeToken, String.toList_ofList,
    List.flatMap_map, spelling, List.map_append, List.map_flatMap]
  rfl

/-- For every Lean string, both routes yield exactly the same list of
keys or both reject. Non-scalar numbers cannot enter through this API. -/
theorem agree (s : String) : parse s = decode s := by
  unfold parse
  cases h : pointer.parse (s.toList.map Char.toNat) with
  | none =>
    have bad : ¬ Syntax s := fun ok => by
      have := pointer.parse_iff.mpr ok
      rw [h] at this
      contradiction
    symm
    change decode s = none
    simpa [← isPointer_iff, isPointer] using bad
  | some v =>
    apply Eq.symm
    apply decode_iff.mpr
    apply String.toList_injective
    rw [print_keys, pointer.render_parse h]
    simp [Function.comp_def]

theorem parse_iff (s : String) (keys : List String) :
    parse s = some keys ↔ encode keys = s := by
  rw [agree, decode_iff]

end JsonPointer.Derived
