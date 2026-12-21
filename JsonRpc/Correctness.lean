import JsonRpc.Specification
import JsonRpc.Codec

namespace JsonRpc
open Lean Codec

private theorem ite_eq_iff {α : Type} (p : Prop) [Decidable p] (v : Option α) (a : α) :
    (if p then v else none) = some a ↔ p ∧ v = some a := by
  by_cases h : p <;> simp [h]

private theorem text_iff (v : Option Json) (s : String) :
    text v = some s ↔ v = some (.str s) := by
  rcases v with _ | (_ | _ | _ | _ | _ | _) <;> simp [text]

theorem Codec.unscale_correct (e : Nat) (m k : Int) :
    unscale e m = some k ↔ m = k * 10 ^ e := by
  induction e generalizing m with
  | zero => simp [unscale]
  | succ e ih =>
    rw [unscale]
    by_cases zero : m = 0
    · have nonzero : (10 : Int) ^ (e + 1) ≠ 0 := Int.pow_ne_zero (by decide)
      simp [zero, eq_comm (a := (0 : Int)), Int.mul_eq_zero, nonzero]
    rw [ite_eq_right zero, Int.pow_succ, ← Int.mul_assoc]
    constructor
    · split
      next h =>
        intro decodes
        rw [← (ih _).mp decodes, Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero h)]
      next => simp
    · rintro rfl
      rw [ite_eq_left (Int.mul_emod_left ..), ih, Int.mul_ediv_cancel _ (by decide)]

private theorem integer_iff (v : Option Json) (k : Int) :
    integer v = some k ↔ Spec.integer v k := by
  rcases v with _ | (_ | _ | _ | _ | _ | _) <;> simp [integer, Spec.integer, unscale_correct]

theorem RequestId.decode_correct (v : Json) (id : RequestId) :
    decode v = some id ↔ v = Spec.identifier id := by
  cases v <;> cases id <;> simp [decode, Spec.identifier]

private theorem params_iff (v : Option Json) (p : Option Json.Structured) :
    parameters v = some p ↔ v = p.map Json.Structured.toJson := by
  rcases v with _ | (_ | _ | _ | _ | _ | _) <;> rcases p with _ | (_ | _) <;>
    simp [parameters, structured, Json.Structured.toJson]

theorem Error.decode_correct (v : Json) (e : Error) :
    Error.decode v = some e ↔ Spec.error v e := by
  cases e
  simp [Error.decode, Option.bind_eq_some_iff, Option.map_eq_some_iff, integer_iff,
    text_iff, Spec.error]
  grind

private theorem outcome_iff (x y : Option Json) (o : Outcome) :
    outcome x y = some o ↔ match o with
    | .success v => x = some v ∧ y = none
    | .failure e => x = none ∧ ∃ v, y = some v ∧ Spec.error v e := by
  cases o <;> cases x <;> cases y <;>
    simp [outcome, Option.map_eq_some_iff, Error.decode_correct]

theorem Response.decode_correct (j : Json) (r : Response) :
    decode j = some r ↔ Spec.response j r := by
  rcases r with ⟨id, _ | _⟩ <;>
    rw [decode, ite_eq_iff] <;> simp [Option.bind_eq_some_iff, Option.map_eq_some_iff, text_iff,
      RequestId.decode_correct, outcome_iff, Spec.response]

theorem Message.decode_correct (j : Json) (m : Message) :
    decode j = some m ↔ Spec.message j m := by
  cases m <;> rename_i c <;> cases c <;> cases h : member? j "id" <;>
    rw [decode, ite_eq_iff] <;> simp [Option.bind_eq_some_iff, Option.map_eq_some_iff, text_iff,
      params_iff, envelope, RequestId.decode_correct, Spec.message, Spec.call,
      h, and_assoc]
  grind

theorem Message.decode_none_iff (j : Json) :
    decode j = none ↔ ∀ m, ¬ Spec.message j m := by
  simp only [← decode_correct]
  cases decode j <;> simp

theorem Spec.message_unique (a : Spec.message j m) (b : Spec.message j n) : m = n :=
  Option.some.inj (((Message.decode_correct ..).mpr a).symm.trans ((Message.decode_correct ..).mpr b))

theorem Error.encode_correct (e : Error) : Spec.error (encode e) e := by
  rcases e with ⟨code, _, _ | _⟩ <;>
    exact ⟨⟨⟨code, 0⟩, rfl, by simp⟩, rfl, rfl⟩

theorem Message.encode_correct (m : Message) : Spec.message (encode m) m := by
  cases m with
  | notification c =>
    rcases c with ⟨_, _ | (_ | _)⟩ <;> exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
  | request id c =>
    rcases c with ⟨_, _ | (_ | _)⟩ <;> cases id <;> exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩

theorem Response.encode_correct (r : Response) : Spec.response (encode r) r := by
  rcases r with ⟨id, result | e⟩
  · cases id <;> exact ⟨rfl, rfl, rfl, rfl⟩
  · cases id <;> exact ⟨rfl, rfl, rfl, e.encode, rfl, e.encode_correct⟩

end JsonRpc
