import Sse.Lines

/-! WHATWG HTML §9.2.6. The parser emits tasks in stream order.
Execution in a browser depends on the ready state at task time. -/
namespace Sse

structure Message where
  eventType : String
  data : String
  origin : String
  lastEventId : String
  deriving Repr, DecidableEq

inductive Signal where
  | dispatch (event : Message)
  | retry (milliseconds : Nat)
  deriving Repr, DecidableEq

/-- The last ID buffer is committed on *every* blank line, even when
there is no data. The retry setting is effective as soon as its line ends. -/
structure Buffers where
  dataRev : List String := []
  eventType : String := ""
  idBuffer : String := ""
  lastEventId : String := ""
  retry : Option Nat := none
  deriving Repr, DecidableEq

/-- The normative data buffer has a trailing LF after every data line.
It is nonempty even for a single field with an empty value. -/
def dataBuffer (lines : List String) := String.join (lines.map (· ++ "\n"))

theorem dataBuffer_append : dataBuffer (xs ++ [v]) = dataBuffer xs ++ v ++ "\n" := by
  simp [dataBuffer,String.append_assoc]

theorem dataBuffer_join (h : xs ≠ []) :
    dataBuffer xs = "\n".intercalate xs ++ "\n" := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => simp [dataBuffer]
    | cons y ys =>
      rw [String.intercalate_cons_cons]
      have step : dataBuffer (x :: y :: ys) = x ++ "\n" ++ dataBuffer (y :: ys) := by
        simp [dataBuffer]
      simp [step,ih (by simp),String.append_assoc]

theorem dataBuffer_empty : dataBuffer xs = "" ↔ xs = [] := by
  cases xs with
  | nil => simp [dataBuffer]
  | cons x xs => simp [dataBuffer_join (by simp : x :: xs ≠ [])]

def Milliseconds (value : String) (n : Nat) : Prop :=
  value.toList ≠ [] ∧ (∀ c ∈ value.toList, '0' ≤ c ∧ c ≤ '9') ∧
    value.toList.foldl (fun a c => 10 * a + (c.toNat - 48)) 0 = n

structure Dispatch (origin : String) (s : Buffers) (msg : Message) : Prop where
  eventType : msg.eventType = if s.eventType = "" then "message" else s.eventType
  data : dataBuffer s.dataRev.reverse = msg.data ++ "\n"
  origin_eq : msg.origin = origin
  id : msg.lastEventId = s.idBuffer

def Buffers.reset (s : Buffers) : Buffers :=
  {s with dataRev := [], eventType := "", lastEventId := s.idBuffer}

/-- The line action has at most one output. Comments, unknown names
and malformed fields do not affect any of the buffers. -/
inductive Applies (origin : String) (s : Buffers) : Line → Buffers → List Signal → Prop where
  | empty : dataBuffer s.dataRev.reverse = "" → Applies origin s .blank s.reset []
  | send : Dispatch origin s msg → Applies origin s .blank s.reset [.dispatch msg]
  | comment : Applies origin s .comment s []
  | event : Applies origin s (.field "event" v) {s with eventType := v} []
  | data : Applies origin s (.field "data" v) {s with dataRev := v :: s.dataRev} []
  | id : '\x00' ∉ v.toList → Applies origin s (.field "id" v) {s with idBuffer := v} []
  | nul : '\x00' ∈ v.toList → Applies origin s (.field "id" v) s []
  | retry : Milliseconds v n → Applies origin s (.field "retry" v) {s with retry := some n} [.retry n]
  | invalid : (¬ ∃ n, Milliseconds v n) → Applies origin s (.field "retry" v) s []
  | ignore : k ≠ "event" → k ≠ "data" → k ≠ "id" → k ≠ "retry" →
      Applies origin s (.field k v) s []

theorem Applies.blank (p : Applies origin s .blank t outputs) :
    t.dataRev = [] ∧ t.eventType = "" ∧ t.lastEventId = s.idBuffer ∧ t.idBuffer = s.idBuffer := by
  cases p <;> exact ⟨rfl,rfl,rfl,rfl⟩

def Process (origin : String) (s : Buffers) (cs : List Char) (t : Buffers)
    (out : List Signal) : Prop :=
  ∃ line, ReadsLine cs line ∧ Applies origin s line t out

def Delivery (closed : Bool) (msg : Message) (out : Option Message) : Prop :=
  (closed = true ∧ out = none) ∨ (closed = false ∧ out = some msg)

end Sse
