import Weblib

/-! Three different reasons a city may not reach an application. -/
namespace City
open JsonText JsonSchema

private def key := Units.encode "city"

-- The colon requires a value.
theorem missing : ¬Grammatical r#"{"city":}"# := by
  rintro ⟨v, ts, h, p⟩
  have tokens : spells [.beginObject, .str key, .colon, .endObject] r#"{"city":}"#.toList :=
    by decide
  obtain rfl := spells_unique tokens h
  cases p with
  | object first _ => cases first

-- A differently spelled name can repeat the very same key.
def repeated := r#"{"city":"京都","\u0063ity":"奈良"}"#

theorem duplicate : Grammatical repeated ∧ ¬∃ v, InstanceOf repeated v := by
  have tree : Text repeated (.obj [(key, .str (Units.encode "京都")),
      (key, .str (Units.encode "奈良"))]) :=
    ⟨[.beginObject, .str key, .colon, .str (Units.encode "京都"), .comma,
      .str key, .colon, .str (Units.encode "奈良"), .endObject], by decide,
      .object .str (.more .str .done)⟩
  refine ⟨⟨_, tree⟩, fun h => ?_⟩
  have unique := ((instance_iff tree).mp h).1
  simp [JsonText.Value.UniqueNames] at unique

-- The JSON instance exists. The application asks for a nonempty string.
def address := Schema.requiredObject
  [("city", .allOf [.assertion (.type .string), .assertion (.minLength 1)])]

theorem empty : InstanceOf r#"{"city":""}"# (.obj [("city", .str "")]) ∧
    ¬address.AcceptsText r#"{"city":""}"# := by
  have h : InstanceOf r#"{"city":""}"# (.obj [("city", .str "")]) :=
    ⟨.obj [(key, .str [])],
      ⟨[.beginObject, .str key, .colon, .str [], .endObject], by decide, .object .str .done⟩,
      by simp [model, Model.interpret, key, List.mapM_cons]; rfl⟩
  refine ⟨h, ?_⟩
  rw [h.accepts]
  simp [address, Schema.requiredObject, Schema.Satisfies, Assertion.Holds]

end City
