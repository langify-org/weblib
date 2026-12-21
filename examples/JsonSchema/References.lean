import JsonSchema.Document
import JsonTextLean
import JsonSchemaLean.Correctness

/-! One local resource. No relative paths, external schemas or regular expressions. -/
namespace References
open JsonSchema JsonSchema.Draft202012

def uri := "https://example.org/schema"
def rules : Syntax := {
  uri := (· == uri)
  uriReference := (·.startsWith "#")
  regex := fun _ => false
}

def env : Environment := {
  resolve := fun base ref =>
    match ref.toList with
    | '#' :: fragment => some (base, String.ofList fragment)
    | _ => none
  search := fun _ _ => false
  test := Schema.validate
  correct := Schema.validate_conforms
}

def named := r##"{
  "$defs": {
    "named": {
      "type": "object",
      "properties": {"name": {"type": "string"}},
      "required": ["name"]
    }
  },
  "$ref": "#/$defs/named",
  "unevaluatedProperties": false
}"##

def verdict (schema input : String) (n := 8) :=
  (checkText JsonText.parse rules env uri schema input n).map Outcome.success

#guard verdict named r#"{"name":"Ada"}"# == some true
#guard verdict named r#"{"name":"Ada","age":36}"# == some false
#guard verdict named r#"{"name":"Ada"}"# 1 == none
#guard verdict r##"{"$ref":"#/missing"}"## "{}" == none

/-- A direct self-reference has no finite derivation for any instance.
The failure to obtain a verdict holds at every depth. -/
def loop : Document := .object [("$ref", .data (.str "#"))]

theorem no_verdict (v : Value) (r : Outcome) : ¬Evaluates env uri loop v r := by
  let root : Site := ⟨uri, loop⟩
  let index : Index := [((uri, ""), root)]
  have ready : prepare env uri loop = .ok (root, index) := by
    unfold prepare
    rw [discover]
    rfl
  have again (scope : List String) :
      ∃ next, plan env index scope root v = .ask root v next := by
    unfold plan
    exact ⟨_, rfl⟩
  have diverges (n : Nat) (scope : List String) :
      evaluate env index scope root v n = .error .depth := by
    induction n generalizing scope with
    | zero => rfl
    | succ n ih =>
      obtain ⟨_, h⟩ := again scope
      rw [evaluate, h, Plan.interpret, ih]
  intro h
  obtain ⟨n, p⟩ := evaluates_iff.mp h
  unfold run at p
  rw [ready] at p
  change evaluate env index [] root v n = .ok r at p
  rw [diverges] at p
  contradiction

end References
