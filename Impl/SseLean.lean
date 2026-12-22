import Sse
import SseLean.Events
import SseLean.Grammar

namespace Sse

def start (origin : String) : Parser := {origin}

private def pipeline (origin : String) :=
  pipe readByte (pipe frame (process origin))

/-- Feed an arbitrary byte chunk. Return only the new effects, in order. -/
def Parser.feed (s : Parser) (chunk : ByteArray) : Parser × List Signal :=
  let ((d,(i,c),b),out) := drive (pipeline s.origin)
    (s.decoder,(s.initial,s.cursor),s.buffers) chunk.data.toList
  (⟨s.origin,d,i,c,b⟩,out)

/-- A stage-wise characterization of the fused byte-at-a-time parser. -/
private theorem feed_stages (s : Parser) (chunk : ByteArray) :
    s.feed chunk =
      let (d,cs) := drive readByte s.decoder chunk.data.toList
      let (c,lines) := drive scanLine s.cursor (if s.initial then stripBom cs else cs)
      let (b,out) := drive (process s.origin) s.buffers lines
      (Parser.mk s.origin d (s.initial && cs.isEmpty) c b, out) := by
  simp only [Parser.feed,pipeline,drive_pipe,frame_eq]

theorem Parser.feed_iff : Parser.feed s chunk = (t,out) ↔ Advances s chunk t out := by
  rw [feed_stages]
  simp only [Advances, ← drive_iff (f := readByte) readByte_iff,
    ← drive_iff (f := scanLine) scanLine_iff, ← drive_iff (f := process _) process_iff]
  generalize drive readByte s.decoder chunk.data.toList = dec
  obtain ⟨d,cs⟩ := dec
  simp only [Prod.mk.injEq,and_assoc]
  split <;> simp_all only [Prod.ext_iff,Parser.ext_iff] <;> grind

/-- A truncated final scalar could only add U+FFFD to the unfinished
line. There is never a synthetic line break at EOF. -/
private theorem flush (d : Decoder) (cs : List Char) :
    (drive scanLine {} (stripBom (cs ++ d.endOfInput))).2 =
    (drive scanLine {} (stripBom cs)).2 := by
  have eq (xs : List Char) :
      (drive scanLine {} (stripBom xs)).2 = (drive frame (true,{}) xs).2 := by
    simp [frame_eq]
  rw [eq,eq,drive_append]
  have silent (s : Bool × Cursor) : (drive frame s ['�']).2 = [] := by
    obtain ⟨f,c⟩ := s
    rw [frame_eq]
    cases f <;> rfl
  cases d <;> simp [Decoder.endOfInput,silent]

def Parser.finish (s : Parser) : Final :=
  ⟨s.buffers.lastEventId,s.buffers.retry⟩

theorem Parser.finish_iff : Parser.finish s = result ↔ Ends s.buffers result := by
  cases result
  simp [Parser.finish,Ends,eq_comm]

def read (origin : String) (bytes : ByteArray) : Trace :=
  let (s,out) := (start origin).feed bytes
  ⟨out,s.finish⟩

theorem read_iff : read origin bytes = result ↔ Interprets origin bytes result := by
  simp only [read,feed_stages,Interprets,← decode_iff,← drive_iff (f := scanLine) scanLine_iff,
    ← drive_iff (f := process _) process_iff, start, ↓reduceIte,decode]
  generalize drive readByte .start bytes.data.toList = dec
  obtain ⟨d,cs⟩ := dec
  obtain ⟨signals,⟨last,retry⟩⟩ := result
  simp [Prod.ext_iff,and_assoc,Parser.finish,Ends,eq_comm,flush]

/-- Adjacent chunks can be split at any byte, including in a scalar,
inside the BOM or between the two characters of a CRLF. -/
theorem Parser.feed_append (s : Parser) (x y : ByteArray) :
    s.feed (x ++ y) =
      let (t,a) := s.feed x
      let (u,b) := t.feed y
      (u,a ++ b) := by
  simp only [Parser.feed,ByteArray.data_append,Array.toList_append,drive_append]

def joinChunks (chunks : List ByteArray) : ByteArray :=
  (chunks.flatMap (·.data.toList)).toByteArray

private theorem join_cons (x : ByteArray) (xs) :
    joinChunks (x :: xs) = x ++ joinChunks xs := by
  apply ByteArray.ext
  simp [joinChunks]

/-- Invariance of the entire state and all ordered outputs, from any
initial state. Includes empty chunks and malformed or truncated input. -/
theorem Parser.feed_chunks (s : Parser) (chunks : List ByteArray) :
    drive Parser.feed s chunks = s.feed (joinChunks chunks) := by
  induction chunks generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [drive_cons,join_cons,Parser.feed_append]
    simp only [ih]

def readChunks (origin : String) (chunks : List ByteArray) : Trace :=
  let (s,out) := drive Parser.feed (start origin) chunks
  ⟨out,s.finish⟩

theorem chunk_invariant (origin : String) (chunks : List ByteArray) :
    readChunks origin chunks = read origin (joinChunks chunks) := by
  simp only [readChunks,read,Parser.feed_chunks]

theorem readChunks_iff : readChunks origin chunks = result ↔
    Interprets origin (joinChunks chunks) result := by rw [chunk_invariant,read_iff]

theorem Interprets.unique (p : Interprets origin bs a) (q : Interprets origin bs b) : a = b :=
  (read_iff.mpr p).symm.trans (read_iff.mpr q)

end Sse
