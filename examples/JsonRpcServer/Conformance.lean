import JsonRpc
import JsonRpcServer.Server.IO

/-!
Forget the reference server's evaluation order and concrete error messages.
The remaining behavior must be an exchange admitted by the independent theory.
-/
namespace JsonRpc
open Lean

namespace Semantics
open Spec

/-- The handler determines ordinary outcomes. This server has no system extensions. -/
def contracts (results : Call → Result → Prop) : Methods where
  application c o := ∃ r, results c r ∧ reports r o
  extensions _ o := standard (-32601) o

private theorem standard_valid (h : standard code o) (k : methodCode code) :
    methodOutcome o := by
  cases o with
  | success => contradiction
  | failure e => change methodCode e.code; rw [h.1]; exact k

private theorem reports_valid (h : reports r o) : methodOutcome o := by
  cases r with
  | ok => unfold reports at h; subst o; trivial
  | error f =>
    cases f with
    | methodNotFound => exact standard_valid h (Or.inl rfl)
    | invalidParams => exact standard_valid h (Or.inr (Or.inl rfl))
    | internalError => exact standard_valid h (Or.inr (Or.inr (Or.inl rfl)))
    | server e range | application e range =>
      simp only [reports] at h
      subst o
      unfold methodOutcome methodCode
      omega

private theorem diagnostic_valid (h : diagnostic code v) : diagnosticFor code v := by
  obtain ⟨_ | e, ok, output⟩ := h
  · contradiction
  · exact ⟨e, ok.1, output⟩

variable {results : Call → Result → Prop}

theorem Item.refines (h : Item j t out) (valid : ∀ e ∈ t, results e.1 e.2) :
    Protocol.Item (contracts results) j out := by
  cases h with
  | invalid bad err => exact .invalid bad (diagnostic_valid err)
  | notification input _ => exact .notification input
  | request input run output =>
    refine .request input ?_ output
    cases run with
    | reserved name err =>
      exact (Methods.reserved _ name).mpr ⟨standard_valid err (Or.inl rfl), err⟩
    | invoked name report =>
      exact (Methods.ordinary _ name).mpr
        ⟨reports_valid report, _, valid _ List.mem_cons_self, report⟩

theorem Batch.refines (h : Batch js t vs) (valid : ∀ e ∈ t, results e.1 e.2) :
    Protocol.Aligned (contracts results) js vs := by
  induction h with
  | nil => exact .nil
  | cons head _ ih =>
    exact .cons (head.refines fun e he => valid e (List.mem_append_left _ he))
      (ih fun e he => valid e (List.mem_append_right _ he))

theorem document_refines (h : document j t out) (valid : ∀ e ∈ t, results e.1 e.2) :
    Protocol.Exchange (contracts results) (some j) out := by
  cases j with
  | arr xs =>
    rcases xs with ⟨_ | ⟨x, xs⟩⟩
    · obtain ⟨_, v, eq, err⟩ := h
      exact ⟨v, eq, diagnostic_valid err⟩
    · obtain ⟨vs, paired, output⟩ := h
      exact ⟨vs, ⟨List.cons_ne_nil _ _, vs, paired.refines valid, .refl _⟩, output⟩
  | _ => exact Item.refines h valid

theorem exchange_refines (h : exchange wire t out) (valid : ∀ e ∈ t, results e.1 e.2) :
    ∃ payload, Protocol.Exchange (contracts results) (Json.parse wire).toOption payload ∧
      Option.Rel Wire.Printed payload out := by
  obtain ⟨payload, printed, doc⟩ := h
  refine ⟨payload, ?_, printed⟩
  cases eq : Json.parse wire <;> rw [eq] at doc
  · obtain ⟨_, v, hv, err⟩ := doc
    exact ⟨v, hv, diagnostic_valid err⟩
  · exact document_refines doc valid

end Semantics

namespace Server

/-- A deterministic implementation on the theory's input domain. -/
def run (invoke : Handler Id) : Option Json → Option Json
  | none => some (unidentified .parseError)
  | some j => dispatch invoke j

theorem compliant (invoke : Handler Id) :
    Compliant (Semantics.contracts fun c r => invoke c = r) (run invoke) := by
  intro input
  cases input with
  | none => exact ⟨_, rfl, .parseError, rfl, Response.encode_correct _⟩
  | some j =>
    obtain ⟨_, valid, doc⟩ := (dispatch_correct invoke j).pure_result
    exact Semantics.document_refines doc valid

end Server

/-- Results actually attainable by a method, accounting for caught IO errors. -/
def Semantics.ioResults (invoke : Handler IO) (c : Call) (r : Result) : Prop :=
  ∃ s, (Server.isolate invoke c s).val = r

private theorem Semantics.IOTrace.valid (h : IOTrace invoke s t v) :
    ∀ e ∈ t, ioResults invoke e.1 e.2 := by
  induction h with
  | nil => simp
  | @returned c s r u _ _ ok _ ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨s, by simp [Server.isolate, EIO.catchExceptions, ok]⟩
    · exact ih e he
  | @threw c s e u _ _ err _ ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨s, by simp [Server.isolate, EIO.catchExceptions, err]; rfl⟩
    · exact ih a ha

theorem serveIO_conforms (invoke : Handler IO) (wire : String) (s : Semantics.World) :
    let out := serveIO invoke wire s
    ∃ payload, Protocol.Exchange (Semantics.contracts (Semantics.ioResults invoke))
      (Json.parse wire).toOption payload ∧ Option.Rel Wire.Printed payload out.val := by
  obtain ⟨_, trace, ok⟩ := serveIO_correct invoke wire s
  exact Semantics.exchange_refines ok trace.valid

end JsonRpc
