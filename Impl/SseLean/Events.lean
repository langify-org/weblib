import Sse.Events
import SseLean.Lines

namespace Sse

def milliseconds (v : String) : Option Nat :=
  let cs := v.toList
  if !cs.isEmpty && cs.all Char.isDigit then
    some (cs.foldl (fun a c => 10 * a + (c.toNat - 48)) 0)
  else none

theorem milliseconds_iff : milliseconds v = some n ↔ Milliseconds v n := by
  simp [milliseconds,Milliseconds,Char.isDigit,Char.le_def,and_assoc]

def message (origin : String) (s : Buffers) : Message :=
  ⟨if s.eventType.isEmpty then "message" else s.eventType,
    "\n".intercalate s.dataRev.reverse,origin,s.idBuffer⟩

theorem message_iff :
    s.dataRev ≠ [] ∧ message origin s = msg ↔ Dispatch origin s msg := by
  constructor
  · rintro ⟨ne,rfl⟩
    exact ⟨by simp [message],dataBuffer_join (by simpa),rfl,rfl⟩
  · rintro ⟨ty,data,src,last⟩
    have ne : s.dataRev ≠ [] := by intro e; simp [e,dataBuffer] at data
    rw [dataBuffer_join (by simpa)] at data
    obtain ⟨_,_,_,_⟩ := msg
    simp_all [message]

def applyLine (origin : String) : Step Buffers Line Signal
  | s, .blank => (s.reset, if s.dataRev.isEmpty then [] else [.dispatch (message origin s)])
  | s, .comment => (s,[])
  | s, .field k v =>
    if k = "data" then ({s with dataRev := v :: s.dataRev},[])
    else if k = "event" then ({s with eventType := v},[])
    else if k = "id" then (if v.toList.contains '\x00' then s else {s with idBuffer := v},[])
    else if k = "retry" then
      match milliseconds v with
      | none => (s,[])
      | some n => ({s with retry := some n},[.retry n])
    else (s,[])

private theorem applied (origin : String) (s : Buffers) (line : Line) :
    Applies origin s line (applyLine origin s line).1 (applyLine origin s line).2 := by
  cases line with
  | blank =>
    simp only [applyLine]
    split
    · exact .empty (by simp_all [dataBuffer_empty])
    · exact .send (message_iff.mp ⟨by simp_all,rfl⟩)
  | comment => exact .comment
  | field k v =>
    simp only [applyLine]
    split
    · subst k; exact .data
    split
    · subst k; exact .event
    split
    · subst k
      split
      · exact .nul (by simp_all)
      · exact .id (by simp_all)
    split
    · subst k
      split
      · exact .invalid (by simp_all [← milliseconds_iff])
      · exact .retry (milliseconds_iff.mp (by assumption))
    · exact .ignore (by assumption) (by assumption) (by assumption) (by assumption)

theorem applyLine_iff : applyLine origin s line = (t,out) ↔ Applies origin s line t out := by
  constructor
  · intro eq
    simpa only [eq] using applied origin s line
  · intro h
    cases h with
    | empty p => simpa [applyLine] using dataBuffer_empty.mp p
    | send p =>
      obtain ⟨ne,rfl⟩ := message_iff.mpr p
      simp [applyLine,ne]
    | comment | event | data => rfl
    | id no | nul no => simp [applyLine,no]
    | retry ok => simp [applyLine,milliseconds_iff.mpr ok]
    | @invalid v bad =>
      have none : milliseconds v = .none := by
        simpa [← milliseconds_iff,← Option.isSome_iff_exists] using bad
      simp [applyLine,none]
    | ignore a b c d => simp [applyLine,a,b,c,d]

def process (origin : String) : Step Buffers (List Char) Signal :=
  fun s cs => applyLine origin s (parseLine cs)

theorem process_iff : process origin s cs = (t,out) ↔ Process origin s cs t out := by
  simp [process,Process,applyLine_iff,← parseLine_iff]

def deliver (closed : Bool) (msg : Message) : Option Message :=
  if closed then none else some msg

theorem deliver_iff : deliver closed msg = out ↔ Delivery closed msg out := by
  cases closed <;> simp [deliver,Delivery,eq_comm]

end Sse
