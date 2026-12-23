import Sse.Grammar
import Sse.Events

/-!
# Server-sent events

HTML §§9.2.5–6. `Wire` describes a producer. `Interprets` describes
consumption of *any* byte stream. Both distinguish a missing final
blank line from an event with one empty data field.
-/
namespace Sse

/-- On producer-conformant bytes the strict decoder recovers a spelling
in the grammar. Consumer decoding only removes an initial BOM. -/
theorem Wire.decodes (h : Wire bytes) :
    ∃ s : String, String.fromUTF8? bytes = some s ∧ Syntax s ∧ Decodes bytes (stripBom s.toList) := by
  obtain ⟨s,rfl,syntaxOk⟩ := h
  exact ⟨s, Utf8.decode_iff.mpr rfl, syntaxOk, decodes_utf8 s⟩

/-- State between calls. The origin of the final URL is supplied by the
caller once. No emitted tasks or already dispatched data are retained. -/
@[ext] structure Parser where
  origin : String
  decoder : Decoder := .start
  initial : Bool := true
  cursor : Cursor := {}
  buffers : Buffers := {}
  deriving Repr, DecidableEq

/-- A prefix has no end-of-stream marker. Pending bytes, a partial line
and an incomplete event survive, ready for another chunk. -/
def Advances (s : Parser) (chunk : ByteArray) (t : Parser) (out : List Signal) : Prop :=
  t.origin = s.origin ∧
  ∃ cs, Runs ReadByte s.decoder chunk.data.toList t.decoder cs ∧
    t.initial = (s.initial && cs.isEmpty) ∧
    ∃ lines, Runs LineStep s.cursor (if s.initial then stripBom cs else cs) t.cursor lines ∧
      Runs (Process s.origin) s.buffers lines t.buffers out

structure Final where
  lastEventId : String
  retry : Option Nat
  deriving Repr, DecidableEq

def Ends (b : Buffers) (f : Final) := f.lastEventId = b.lastEventId ∧ f.retry = b.retry

structure Trace where
  signals : List Signal
  final : Final
  deriving Repr, DecidableEq

/-- Whole-stream semantics. Only complete lines are processed. EOF
discards the pending data, type and any uncommitted ID. -/
def Interprets (origin : String) (bytes : ByteArray) (result : Trace) : Prop :=
  ∃ text, Decodes bytes text ∧
  ∃ cursor lines, Runs LineStep {} text cursor lines ∧
  ∃ buffers, Runs (Process origin) {} lines buffers result.signals ∧ Ends buffers result.final

def joinChunks (chunks : List ByteArray) : ByteArray :=
  (chunks.flatMap (·.data.toList)).toByteArray

end Sse
