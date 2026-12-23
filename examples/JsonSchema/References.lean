import JsonSchema.Document
import JsonTextDecide
import JsonSchemaDecide.Correctness

/-! Local references use the standard URI rules. No external resources or regexes. -/
namespace References
open JsonSchema JsonSchema.Draft202012

def uri := "https://example.org/schema"
def rules : Syntax := { regex := fun _ => false }

def env : Environment := {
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

-- UTF-8, a percent-encoded tilde, and then a JSON Pointer escape.
-- "/京~1a" is one step into the key "京/a", not two steps.
def unicodeKey := r##"{
  "$defs": { "京/a": { "type": "integer" } },
  "$ref": "#/$defs/%E4%BA%AC%7E1a"
}"##

#guard verdict unicodeKey "1" == some true
#guard verdict unicodeKey "false" == some false
#guard verdict r##"{"$ref":"#/%FF"}"## "1" == none

example : Identifies "x:/b/a" "../g#/%E4%BA%AC%7E1a" ("x:/g", "/京~1a") :=
  resolveAddress_iff.mp (by decide +kernel)

-- Do not interpret an escaped slash twice or silently introduce an authority.
#guard resolveAddress uri "#/%252F" == some (uri, "/%2F")
#guard resolveAddress "x:/a" "/.//new-host" == none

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
    simp only [plan, root, loop, step, static_target]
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
