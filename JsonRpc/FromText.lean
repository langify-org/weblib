import JsonText
import JsonRpc.Server.Laws

namespace JsonRpc
open Lean

/-- JsonNumber uses an unsigned decimal scale. Expand positive powers only. -/
def decimal (n : JsonText.Number) : JsonNumber :=
  let m : Int := if n.negative then -(n.coefficient : Int) else n.coefficient
  match n.exponent with
  | .ofNat e => ⟨m * 10 ^ e, 0⟩
  | .negSucc e => ⟨m, e + 1⟩

theorem decimal_exact (n : JsonText.Number) :
    ((decimal n).mantissa : Rat) / 10 ^ (decimal n).exponent = n.exactValue := by
  rcases n with ⟨_ | _, c, e | e⟩ <;>
    simp [decimal, JsonText.Number.exactValue, Rat.intCast_mul, Rat.intCast_pow,
      Rat.intCast_natCast, Rat.intCast_neg, Rat.div_def, show (1 : Rat)⁻¹ = 1 by decide +kernel]

def model : JsonText.Model Json :=
  ⟨.null, .bool, fun n => .num (decimal n), .str, fun xs => .arr xs.toArray, Json.mkObj⟩

/-- §4 recommendations are distinct from the admissible ID types. -/
def RequestId.Recommended : RequestId → Prop
  | .null => False
  | .string _ => True
  | .number n => ∃ k, Spec.integer (some (.num n)) k

namespace Protocol

/-- Malformed syntax leads to a parse error. A grammatical text outside the
chosen profile has no interpretation, so no RPC error code is assigned to it. -/
def Input (s : String) : Option Json → Prop
  | none => ¬ JsonText.Grammatical s
  | some j => model.Denotes s j

def Output : Option String → Option Json → Prop
  | none, none => True
  | some s, some j => model.Denotes s j
  | _, _ => False

/-- One whole request or batch and its optional response text. -/
def TextExchange (api : Methods) (s : String) (reply : Option String) : Prop :=
  ∃ input output, Input s input ∧ Exchange api input output ∧ Output reply output

theorem Input.unique (p : Input s a) (q : Input s b) : a = b := by
  cases a <;> cases b
  · rfl
  · obtain ⟨t, h, _⟩ := q
    exact (p ⟨t, h⟩).elim
  · obtain ⟨t, h, _⟩ := p
    exact (q ⟨t, h⟩).elim
  · exact congrArg some (JsonText.Model.Denotes.unique p q)

theorem TextExchange.silent (h : TextExchange api s reply) (p : Input s input) :
    reply = none ↔ notificationsOnly input := by
  obtain ⟨_, out, q, exchange, result⟩ := h
  obtain rfl := p.unique q
  rw [← exchange.silent]
  cases reply <;> cases out <;> simp_all [Output]

theorem TextExchange.parse_error (h : TextExchange api s reply)
    (bad : ¬JsonText.Grammatical s) :
    ∃ text j, reply = some text ∧ model.Denotes text j ∧ Spec.diagnosticFor (-32700) j := by
  obtain ⟨input, out, q, exchange, result⟩ := h
  have same := q.unique (show Input s none from bad)
  subst input
  obtain ⟨j, rfl, diag⟩ := exchange
  cases reply with
  | none => contradiction
  | some text => exact ⟨text, j, rfl, result, diag⟩

/-- Outer none means a profile mismatch. Inner none means malformed JSON. -/
def readInput (parse : String → Option JsonText.Value) (s : String) : Option (Option Json) :=
  match parse s with
  | none => some none
  | some t => some <$> model.interpret t

theorem readInput_iff {parse} (p : JsonText.ExactParser parse) :
    readInput parse s = some input ↔ Input s input := by
  have tree (t) := (p s t).symm
  cases input <;> cases h : parse s <;>
    simp [readInput, Input, JsonText.Grammatical, JsonText.Model.Denotes, tree, h]

end Protocol

theorem Compliant.textExchange {parse} (h : Compliant api server)
    (p : JsonText.ExactParser parse) (inputOk : Protocol.readInput parse s = some input)
    (rendered : Protocol.Output reply (server input)) :
    Protocol.TextExchange api s reply :=
  ⟨input, _, (Protocol.readInput_iff p).mp inputOk, h input, rendered⟩

end JsonRpc
