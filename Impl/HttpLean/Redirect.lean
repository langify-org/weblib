import Http.Redirect
import HttpLean.Success

/-! RFC 9110 §§15.4–15.4.9. Rebuild the non-automatic part of a
request. Preserve the order of surviving caller fields. -/
namespace Http.Redirect

def classify (n : Nat) : Option Kind :=
  if !redirection n then none
  else if n == 300 then some .choices
  else if n == 301 || n == 308 then some .permanent
  else if n == 302 || n == 307 then some .temporary
  else if n == 303 then some .indirect
  else if n == 304 then some .stored
  else some .other

theorem classify_iff : classify n = some k ↔ Classifies n k := by
  cases k <;> simp [classify, Classifies, redirection, Redirection] <;> grind

def mayFollow (n : Nat) (resolved : Option Uri.Components) := redirection n && resolved.isSome

theorem mayFollow_iff : mayFollow n u ↔ MayFollow n u := by simp [mayFollow, MayFollow, redirection_iff]

def method (n : Nat) (old next : String) :=
  if n == 303 then ["GET","HEAD"].contains next
  else old == next || (old == "POST" && next == "GET" && [301,302].contains n)

theorem method_iff : method n a b ↔ Method n a b := by
  simp [method, Method]
  grind

def cautious (safe reviewed : Bool) := safe || reviewed

theorem cautious_iff : cautious s r ↔ Cautious s r := by cases s <;> simp [cautious, Cautious]

def avoidCycle (past : List Uri.Components) (next : Uri.Components) (action : Bool) :=
  !past.contains next || action

theorem avoidCycle_iff : avoidCycle p n a ↔ AvoidCycle p n a := by
  simp [avoidCycle, AvoidCycle]
  grind

def switchToRetrieval (old next : String) := old != next && ["GET","HEAD"].contains next

theorem switchToRetrieval_iff : switchToRetrieval a b ↔ SwitchToRetrieval a b := by
  simp [switchToRetrieval, SwitchToRetrieval]

def retained (extension : String → Bool) (old next : String) (i : Item) :=
  i.source == .caller && !i.remove &&
    !(switchToRetrieval old next &&
      (names i.field.name contentFields || extension i.field.name.toLower))

theorem retained_iff : retained e a b i ↔ Retained e a b i := by
  simp [retained, Retained, ← switchToRetrieval_iff, ← names_iff]
  grind

def reviewed (items : List Item) :=
  items.all fun i => i.source != .caller || i.reviewed ||
    !(i.sensitive || names i.field.name ["authorization","cookie"])

theorem reviewed_iff : reviewed items ↔ Reviewed items := by
  simp [reviewed, Reviewed, ← names_iff]
  grind

def retain (extension : String → Bool) (old next : String) (items : List Item) :=
  (items.filter (retained extension old next)).map Item.field

theorem retain_iff : retain e a b items = fs ↔ Retains e a b items fs := by
  constructor
  · rintro rfl
    induction items with
    | nil => exact .nil
    | cons i is ih =>
      by_cases h : retained e a b i
      · simp only [retain, List.filter_cons, h, ite_true, List.map_cons]
        exact .keep (retained_iff.mp h) ih
      · simp only [retain, List.filter_cons, h]
        exact .drop (mt retained_iff.mpr h) ih
  · intro h
    induction h with
    | nil => rfl
    | keep ok _ ih => simp [retain, retained_iff, ok] at ih ⊢; exact ih
    | drop bad _ ih => simp [retain, retained_iff, bad] at ih ⊢; exact ih

def Plan.rebuild (p : Plan) (extension : String → Bool) : Option Request := do
  let target ← targetUri p.base p.location
  checked (redirection p.status && method p.status p.oldMethod p.nextMethod)
    ⟨target,p.nextMethod,retain extension p.oldMethod p.nextMethod p.items,
      if switchToRetrieval p.oldMethod p.nextMethod then none else p.content⟩

theorem Plan.rebuild_iff : Plan.rebuild p ext = some out ↔ Plan.Rebuilds p ext out := by
  cases out
  simp [rebuild, Rebuilds, Option.bind_eq_some_iff, targetUri_iff, redirection_iff,
    checked_iff, method_iff, retain_iff, switchToRetrieval_iff]
  split <;> grind

def future (kind : Kind) (target : Uri.Components) (new : List Uri.Components)
    (reference : Uri.Components) :=
  (kind != .permanent || new.contains reference) && (kind != .temporary || reference == target)

theorem future_iff : future k t ns r ↔ Future k t ns r := by
  cases k <;> simp [future, Future]

def edit (editing secure trusted : Bool) (kind : Kind) :=
  kind == .permanent && editing && secure && trusted

theorem edit_iff : edit e s t k ↔ Edit e s t k := by simp [edit, Edit, and_assoc]

def locationAdvice (n : Nat) (preferred location : Option Uri.Components) :=
  (![301,302,307,308].contains n || location.isSome) &&
    (![300,301,308].contains n || preferred.isNone || preferred == location)

theorem locationAdvice_iff : locationAdvice n p l ↔ LocationAdvice n p l := by
  cases p <;> cases l <;> simp [locationAdvice, LocationAdvice] <;> grind

def listed (method : String) (xs : List Alternative) (list : Option (List Alternative)) :=
  method == "HEAD" || list.any fun ys => decide (ys.Perm xs)

theorem listed_iff : listed m xs l ↔ Listed m xs l := by
  cases l <;> simp [listed, Listed] <;> grind

def multiple (xs : List Alternative) :=
  1 < xs.length && decide (xs.map Alternative.identifier).Nodup

theorem multiple_iff : multiple xs ↔ Multiple xs := by simp [multiple, Multiple]

def select (understands : Bool) (xs : List Alternative) (selected : Uri.Components) :=
  understands && xs.any fun a => a.identifier == selected

theorem select_iff : select u xs s ↔ Selects u xs s := by simp [select, Selects]

def indirect (m : String) (transfer equivalent descriptive : Bool) :=
  !equivalent && (m != "GET" || (!transfer && descriptive))

theorem indirect_iff : indirect m t e d ↔ Indirect m t e d := by
  simp [indirect, Indirect]
  grind

def note (m : String) (uri : Uri.Components) (links : List Uri.Components) :=
  m == "HEAD" || links.contains uri

theorem note_iff : note m l xs ↔ Note m l xs := by
  simp [note, Note]
  grind

def notModified (method : String) (otherwise : Nat) (conditional passed : Bool) :=
  ["GET","HEAD"].contains method && otherwise == 200 && conditional && !passed

theorem notModified_iff : notModified m n c p ↔ NotModified m n c p := by
  simp [notModified, NotModified, and_assoc]

def reuse (stored used : Representation) (effective : Nat) := stored == used && effective == 200

theorem reuse_iff : reuse s u n ↔ Reuse s u n := by simp [reuse, Reuse, eq_comm (a := s) (b := u)]

def forward304 (outbound sent : Bool) := !outbound || sent

theorem forward304_iff : forward304 o s ↔ Forward304 o s := by
  cases o <;> simp [forward304, Forward304]

end Http.Redirect
