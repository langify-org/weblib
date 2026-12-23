import Sse.Lines
import SseDecide.Decode

namespace Sse

private def initial : Step Bool Char Char := fun first c =>
  (false, if first && c == '\uFEFF' then [] else [c])

private theorem pass (xs : List Char) : drive initial false xs = (false,xs) := by
  induction xs with
  | nil => rfl
  | cons c cs ih => rw [drive_cons]; simp [initial,ih]

private theorem initial_text (xs : List Char) :
    drive initial true xs = (xs.isEmpty, stripBom xs) := by
  cases xs with
  | nil => rfl
  | cons c cs =>
    rw [drive_cons]
    by_cases h : c = '\uFEFF' <;> simp [initial,pass,stripBom,h]

def scanLine : Step Cursor Char (List Char) := fun s c =>
  if c = '\r' then ({afterCR := true},[s.text])
  else if c = '\n' then ({},if s.afterCR then [] else [s.text])
  else ({reversed := c :: s.reversed},[])

theorem scanLine_iff : scanLine s c = (t,out) ↔ LineStep s c t out := by
  constructor
  · unfold scanLine
    split
    · rintro h; cases h; subst c; exact .cr
    split
    · subst c
      split
      · intro h; cases h; exact .pair (by assumption)
      · intro h; cases h; exact .lf (by simp_all)
    · intro h; cases h
      exact .char (by assumption) (by assumption) rfl (by simp [Cursor.text])
  · intro h
    cases h with
    | cr => rfl
    | pair prev | lf prev => simp [scanLine,prev]
    | char cr lf prev content =>
      have rev := congrArg List.reverse content
      obtain ⟨xs,b⟩ := t
      simp [Cursor.text] at rev
      simp_all [scanLine]

def frame := pipe initial scanLine

theorem frame_eq (first : Bool) (cursor : Cursor) (cs : List Char) :
    drive frame (first,cursor) cs =
      let (t,lines) := drive scanLine cursor (if first then stripBom cs else cs)
      ((first && cs.isEmpty,t),lines) := by
  cases first <;> simp [frame,drive_pipe,initial_text,pass]

private def beforeColon (c : Char) := c != ':'

def parseLine (cs : List Char) : Line :=
  let key := cs.takeWhile beforeColon
  match cs.dropWhile beforeColon with
  | [] => if key.isEmpty then .blank else .field (.ofList key) ""
  | _ :: tail => if key.isEmpty then .comment else .field (.ofList key) (.ofList (unspace tail))

private theorem parsed (cs : List Char) : ReadsLine cs (parseLine cs) := by
  have split := List.takeWhile_append_dropWhile (l := cs) (p := beforeColon)
  have valid := List.all_eq_true.mp (List.all_takeWhile (l := cs) (p := beforeColon))
  have stop := List.head?_dropWhile_not beforeColon cs
  unfold parseLine
  generalize cs.takeWhile beforeColon = key at *
  generalize cs.dropWhile beforeColon = rest at *
  have clean : ':' ∉ key := fun mem => by simpa [beforeColon] using valid ':' mem
  subst cs
  cases rest with
  | nil =>
    simp
    split
    · subst key; exact .blank
    · exact .bare (by assumption) clean
  | cons c tail =>
    simp [beforeColon] at stop
    subst c
    simp
    split
    · subst key; exact .comment
    · exact .colon (by assumption) clean

theorem parseLine_iff : parseLine cs = line ↔ ReadsLine cs line := by
  constructor
  · rintro rfl; exact parsed _
  · intro h
    cases h with
    | blank | comment => rfl
    | bare ne clean =>
      have ok : ∀ c ∈ cs, beforeColon c := by simp [beforeColon]; grind
      have take : cs.takeWhile beforeColon = cs := by
        simpa using List.takeWhile_append_of_pos (l₂ := []) ok
      have drop : cs.dropWhile beforeColon = [] := by
        simpa using List.dropWhile_append_of_pos (l₂ := []) ok
      simp [parseLine,take,drop,ne]
    | @colon key value ne clean =>
      have ok : ∀ c ∈ key, beforeColon c := by simp [beforeColon]; grind
      simp [parseLine, List.takeWhile_append_of_pos ok, List.dropWhile_append_of_pos ok,
        beforeColon,ne]

end Sse
