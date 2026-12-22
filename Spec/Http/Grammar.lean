import Abnf.Source
import Abnf.Decimal

/-!
# HTTP field productions (RFC 9110, June 2022, §§2.1, 5.5–5.6.6)

Use the typed grammar of `Abnf.Source.Form`. Each character stands for one
octet with the same number. No character set is inferred from obs-text.
The recursion variable preserves nested comments and the recommendation
about escaping their contents. A finite derivation can have arbitrary nesting depth.

IETF RFC 9110. See THIRD_PARTY_NOTICES.md for source and license.
-/
namespace Http

/-- The byte view of protocol text, including invalid fields. -/
def octetText (bs : List UInt8) : String := .ofList (bs.map fun b => Char.ofNat b.toNat)

theorem octetText_roundtrip (bs : List UInt8) :
    (octetText bs).toList.map (fun c => c.toNat.toUInt8) = bs := by
  simp only [octetText, String.toList_ofList, List.map_map]
  have eq (b : UInt8) : (Char.ofNat b.toNat).toNat.toUInt8 = b := by
    have := b.toNat_lt
    rw [Char.ofNat, dite_eq_left (by unfold Nat.isValidChar; omega)]
    exact UInt8.ofNat_toNat
  simp [Function.comp_def, eq]

def wsp (c : Char) : Bool := c == ' ' || c == '\t'

def fieldVChar (c : Char) : Bool := ('!' ≤ c && c ≤ '~') || (128 ≤ c.toNat && c.toNat ≤ 255)

def tchar (c : Char) : Bool :=
  c.isAlphanum || "!#$%&'*+-.^_`|~".toList.contains c

/-- §5.6.2. Tokens exclude empty strings and all delimiters. -/
def Token (s : String) : Prop := s ≠ "" ∧ ∀ c ∈ s.toList, tchar c

/-- §5.5. An empty value or visible ends and only field-vchar, SP or
HTAB in between. This also admits exactly two adjacent field-vchars. -/
def FieldValue (s : String) : Prop :=
  (∀ c ∈ s.toList, fieldVChar c ∨ wsp c) ∧
  (∀ c, s.toList.head? = some c → fieldVChar c) ∧
  (∀ c, s.toList.getLast? = some c → fieldVChar c)

/-- §5.5. Recommendation for newly defined fields. -/
def NewFieldValue (s : String) : Prop :=
  FieldValue s ∧ ∀ c ∈ s.toList, c.toNat < 128

def dangerous (c : Char) := c == '\r' || c == '\n' || c == '\x00'

theorem FieldValue.no_danger (h : FieldValue s) (m : c ∈ s.toList) : dangerous c = false := by
  have ok := h.1 c m
  apply Bool.eq_false_iff.mpr
  intro bad
  simp [dangerous] at bad
  rcases bad with (rfl | rfl) | rfl <;> revert ok <;> decide +kernel

inductive Space where
  | optional | required | bad
  deriving Repr, DecidableEq

/-- §5.6.3. The three roles share an alphabet but not the minimum count. -/
def Space.Syntax (kind : Space) (s : String) : Prop :=
  (∀ c ∈ s.toList, wsp c) ∧ (kind = .required → s ≠ "")

def Space.Producer (kind : Space) (s : String) : Prop :=
  kind.Syntax s ∧ (kind = .bad → s = "")

/-- The overwrite exception applies to the otherwise unwanted OWS. -/
def Space.Preferred (kind : Space) (readable overwrite : Bool) (s : String) : Prop :=
  kind.Producer s ∧ match kind with
    | .required => s = " "
    | .optional => if readable then s = " " else s = "" ∨ overwrite
    | .bad => s = ""

/-- Semantic representative. A recipient always removes BWS. -/
def Space.Interprets (kind : Space) (s value : String) : Prop :=
  kind.Syntax s ∧ ((kind = .bad ∧ value = "") ∨ (kind ≠ .bad ∧ value = " "))

/-- Retain the sender's escape even where its use is discouraged. -/
structure QuotedOctet where
  octet : Char
  escaped : Bool
  deriving Repr, DecidableEq

abbrev Quoted := List QuotedOctet

def Quoted.text (xs : Quoted) : String := .ofList (xs.map QuotedOctet.octet)

/-- §5.6.4. This recommendation is independent of recipient acceptance. -/
def Quoted.Preferred (xs : Quoted) : Prop :=
  ∀ p ∈ xs, p.escaped → p.octet = '"' ∨ p.octet = '\\'

inductive ParameterValue where
  | token (s : String)
  | quoted (xs : Quoted)
  deriving Repr, DecidableEq

def ParameterValue.text : ParameterValue → String
  | .token s => s
  | .quoted xs => Quoted.text xs

structure Parameter where
  name : String
  value : ParameterValue
  deriving Repr, DecidableEq

/-- Explicit slots also preserve semicolons with no parameter. -/
abbrev Parameters := List (Option Parameter)

namespace Grammar

/-- Preserve the complete spelling when embedding comments in Via
and product lists, including their nesting and quoted-pairs. -/
structure CommentText where
  raw : String
  preferred : Bool
  deriving Repr, DecidableEq

abbrev Rule := Abnf.Source.Form CommentText

def char (c : Char) : Rule Char := .atom (· == c)
def plus (p : Rule α) : Rule (List α) := (p.pair p.many).map (fun (v, vs) => v :: vs)
def opt (p : Rule α) : Rule (Option α) := (p.map some).alt (.pure none)
def left (p : Rule α) (q : Rule β) : Rule α := (p.pair q).map Prod.fst
def right (p : Rule α) (q : Rule β) : Rule β := (p.pair q).map Prod.snd

def token : Rule String := (plus (.atom tchar)).map String.ofList
def ows : Rule (List Char) := .many (.atom wsp)
def rws : Rule (List Char) := plus (.atom wsp)
def digits : Rule String := (plus (.atom Char.isDigit)).map String.ofList
def comma : Rule Char := left (right ows (char ',')) ows

def pairChar : Rule Char := right (char '\\') (.atom fun c => wsp c || fieldVChar c)

def quotedOctet : Rule QuotedOctet :=
  let plain : Rule Char :=
    .atom fun c => (wsp c || fieldVChar c) && c != '"' && c != '\\'
  (plain.map fun c => ⟨c, false⟩).alt (pairChar.map fun c => ⟨c, true⟩)

def quoted : Rule Quoted := right (char '"') (left quotedOctet.many (char '"'))

def commentText : Rule CommentText :=
  (.inside '(' ')' : Rule CommentText).map fun x => {x with raw := "(" ++ x.raw ++ ")"}

def comment : Rule Bool := commentText.map CommentText.preferred

/-- Parentheses inside a quoted-pair are data, never nesting. -/
def commentBody : Rule CommentText :=
  let plain : Rule Char :=
    .atom fun c => (wsp c || fieldVChar c) && c != '(' && c != ')' && c != '\\'
  let text := plain.map fun c => CommentText.mk (String.singleton c) true
  let escaped := pairChar.map fun c =>
    CommentText.mk ("\\" ++ String.singleton c) (c == '(' || c == ')' || c == '\\')
  ((text.alt escaped).alt commentText).many.map fun xs =>
    ⟨String.join (xs.map CommentText.raw),xs.all CommentText.preferred⟩

def value : Rule ParameterValue :=
  (token.map .token).alt (quoted.map .quoted)

def parameter : Rule Parameter :=
  ((left token (char '=')).pair value).map fun (n, v) => ⟨n, v⟩

def parameters : Rule Parameters :=
  (right (right ows (char ';')) (right ows (opt parameter))).many

/-- Whole-input derivation in the grammar, including recursion in comments. -/
def Reads (rule : Rule α) (s : String) (x : α) : Prop :=
  Abnf.Source.Form.Generates commentBody rule s.toList x

end Grammar

def Unquotes (s text : String) : Prop :=
  ∃ xs, Grammar.Reads Grammar.quoted s xs ∧ Quoted.text xs = text

/-- §5.6.5. Only a field definition with a comment position admits one. -/
def Comment (allowed : Bool) (s : String) (preferred : Bool) : Prop :=
  allowed ∧ Grammar.Reads Grammar.comment s preferred

def ReadsParameters (s : String) (ps : Parameters) : Prop :=
  Grammar.Reads Grammar.parameters s ps

end Http
