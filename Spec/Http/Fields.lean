import Http.Lists

/-!
# HTTP field sections (RFC 9110, June 2022, §§5–5.3)

A section is an ordered sequence. An occurrence retains both its spelling
and its value. Interpretation uses an ASCII case-insensitive name, without
making the text of every field value case-insensitive.
-/
namespace Http

structure Field where
  name : String
  value : String
  deriving DecidableEq, Repr

abbrev Fields := List Field

structure Sections where
  headers : Fields := []
  trailers : Fields := []
  deriving DecidableEq, Repr

def SameName (a b : String) : Prop := a.toLower = b.toLower

theorem SameName.trans (ab : SameName a b) (bc : SameName b c) : SameName a c :=
  Eq.trans ab bc

def Field.Syntax (f : Field) : Prop := Token f.name ∧ FieldValue f.value

/-- §5.1. Version defaults on absence can vary. Once present, a field's
meaning is indexed by major version and canonical name only. -/
structure Dictionary (α : Type) where
  interpret : Nat → String → List String → α
  absent : Nat → Nat → String → α

def Dictionary.meaning (d : Dictionary α) (major minor : Nat) (name : String)
    (xs : List String) : α :=
  if xs.isEmpty then d.absent major minor name.toLower else d.interpret major name.toLower xs

theorem Dictionary.stable (d : Dictionary α) (major i j : Nat) (h : SameName a b) (v vs) :
    d.meaning major i a (v :: vs) = d.meaning major j b (v :: vs) := by
  simp [meaning, show a.toLower = b.toLower from h]

/-- Absent and supplied fields have distinct lookup rules. -/
def Dictionary.Interprets (d : Dictionary α) (major minor : Nat) (name : String)
    (xs : List String) (out : α) : Prop :=
  (xs = [] ∧ out = d.absent major minor name.toLower) ∨
  (xs ≠ [] ∧ out = d.interpret major name.toLower xs)

theorem Dictionary.meaning_iff :
    Dictionary.meaning d major minor n xs = out ↔
      Dictionary.Interprets d major minor n xs out := by
  cases xs <;> simp [meaning, Interprets, eq_comm]

/-- A field extension can be introduced without a version change if
ignoring it preserves the meaning of every applicable message. -/
def Ignorable (meaning : Sections → α) (name : String) (msg : Sections) : Prop :=
  meaning msg = meaning
    ⟨msg.headers.filter (fun f => f.name.toLower != name.toLower),
     msg.trailers.filter (fun f => f.name.toLower != name.toLower)⟩

def SafeExtension (meaning : Sections → α) (valid : Sections → Prop) (name : String) : Prop :=
  ∀ msg, valid msg → Ignorable meaning name msg

/-- §5.2. Selection on a single section. No interleaved occurrence is
lost and the head of the result is the earliest matching line. -/
inductive Selects (name : String) : Fields → List String → Prop where
  | nil : Selects name [] []
  | keep : SameName f.name name → Selects name fs xs → Selects name (f :: fs) (f.value :: xs)
  | skip : ¬SameName f.name name → Selects name fs xs → Selects name (f :: fs) xs

theorem Selects.append (h : Selects n fs xs) (k : Selects n gs ys) :
    Selects n (fs ++ gs) (xs ++ ys) := by
  induction h with
  | nil => exact k
  | keep eq _ ih => exact .keep eq ih
  | skip ne _ ih => exact .skip ne ih

theorem Selects.unique (h : Selects n fs xs) (k : Selects n fs ys) : xs = ys := by
  induction h generalizing ys with
  | nil => cases k; rfl
  | keep eq _ ih | skip ne _ ih =>
    cases k <;> first | contradiction | (congr 1; apply ih; assumption) | exact ih (by assumption)

/-- §5.3. Distinct names may move freely, with stable projection for
each name. Applies before any optional, semantics-preserving combination. -/
def SameOrder (before after : Fields) : Prop :=
  ∀ name xs, Selects name before xs ↔ Selects name after xs

/-- The field definition, not the presence of a comma in the value,
determines whether a repeated name admits recombination. -/
abbrev ListFields := String → Bool

def canCombine (lists : ListFields) (name : String) : Bool :=
  name.toLower != "set-cookie" && name.toLower != "content-type" && lists name.toLower

def MayRepeat (lists : ListFields) (name : String) : Prop :=
  name.toLower = "set-cookie" ∨ canCombine lists name

/-- Sender constraint applies across header and trailer sections together. -/
def Sections.Producer (lists : ListFields) (message : Sections) : Prop :=
  let fs := message.headers ++ message.trailers
  (∀ f ∈ fs, Field.Syntax f) ∧
    ∀ f ∈ fs, ∀ xs, Selects f.name fs xs → xs.length ≤ 1 ∨ MayRepeat lists f.name

inductive FieldView where
  | absent
  | combined (value : String)
  | separate (values : List String)
  | duplicate (values : List String)
  deriving Repr, DecidableEq

/-- Keep individual lines on request. A repeated singleton is reported
separately, never silently converted to a list or reduced to one value. -/
inductive Views (lists : ListFields) (combine : Bool) (ows name : String) :
    List String → FieldView → Prop where
  | absent : Views lists combine ows name [] .absent
  | one : Views lists combine ows name [v] (.combined v)
  | conflict : ¬MayRepeat lists name →
      Views lists combine ows name (x :: y :: xs) (.duplicate (x :: y :: xs))
  | separate : MayRepeat lists name → (combine = false ∨ canCombine lists name = false) →
      Views lists combine ows name (x :: y :: xs) (.separate (x :: y :: xs))
  | join : canCombine lists name → combine → Space.Syntax .optional ows →
      Views lists combine ows name (x :: y :: xs)
        (.combined (("," ++ ows).intercalate (x :: y :: xs)))

/-- §§5.2–5.3. A view applies to just one section, before the
field-specific grammar is interpreted. Missing and empty are distinct. -/
def Combines (lists : ListFields) (combine : Bool) (ows name : String)
    (fs : Fields) (view : FieldView) : Prop :=
  ∃ xs, Selects name fs xs ∧ Views lists combine ows name xs view

theorem cookie_separate (h : Views lists combine ows "Set-Cookie" (x :: y :: xs) v) :
    v = .separate (x :: y :: xs) := by
  cases h with
  | conflict bad => exact (bad (.inl (by decide +kernel))).elim
  | separate => rfl
  | join ok => simp [canCombine, show "Set-Cookie".toLower = "set-cookie" by decide +kernel] at ok

/-- §5.1. Proxy configuration and connection nominations are inputs.
Forwarding here handles unrecognized headers, after local transforms. -/
structure Proxy where
  nominated : List String := []
  blocked : String → Bool := fun _ => false
  transformed : String → Bool := fun _ => false

def Proxy.Required (p : Proxy) (name : String) : Prop :=
  (∀ n ∈ p.nominated, ¬ SameName n name) ∧
  p.blocked name.toLower = false ∧ p.transformed name.toLower = false

def Proxy.Forwards (p : Proxy) (input output : Fields) : Prop :=
  ∀ f ∈ input, p.Required f.name → ∀ xs, Selects f.name input xs → Selects f.name output xs

/-- Retaining every required occurrence in input order is one permitted
choice. It imposes a stronger order on this implementation than §5.3. -/
inductive Proxy.Projects (p : Proxy) : Fields → Fields → Prop where
  | nil : Projects p [] []
  | pass : p.Required f.name → Projects p fs gs → Projects p (f :: fs) (f :: gs)
  | skip : ¬p.Required f.name → Projects p fs gs → Projects p (f :: fs) gs

/-- One admissible projection for a proxy filtering unknown headers.
User transformations and recognized fields are processed separately. -/
def Proxy.Passes (p : Proxy) (input output : Fields) : Prop :=
  Proxy.Forwards p input output ∧ ∀ f ∈ output, p.Required f.name

/-- Other recipients are advised to ignore unknown fields in both sections.
The registry argument describes recognition, including extensions. -/
def Relevant (known : String → Bool) (fs out : Fields) : Prop :=
  out = fs.filter fun f => known f.name.toLower

def RecognizesCore (known : String → Bool) : Prop := known "host" ∧ known "connection"

/-- §5.3. Ordering advice is separate from validity. -/
def ControlFirst (control : String → Bool) (fs : Fields) : Prop :=
  fs.Pairwise fun a b => control b.name.toLower → control a.name.toLower

/-- The header-completion gate is necessary even if all permissions
seen so far would otherwise allow applying the request. -/
def MayApply (headersComplete otherwisePermitted : Bool) : Prop :=
  headersComplete ∧ otherwisePermitted

theorem MayApply.complete (h : MayApply done permitted) : done := h.1

end Http
