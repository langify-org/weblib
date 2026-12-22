import Http.Octets

/-!
# Lexical units
RFC 9110 §§5.1, 5.5–5.6.3. The same whitespace language has different
consequences at optional, required and historical positions.
-/

namespace Http
open Matches

def wsp (b : UInt8) : Bool := b == 32 || b == 9

def fieldVChar (b : UInt8) : Bool := (33 ≤ b && b ≤ 126) || 128 ≤ b

def fieldOctet (b : UInt8) : Bool := wsp b || fieldVChar b

/-- §5.6.2. The delimiter complement within VCHAR. -/
def tchar (b : UInt8) : Bool :=
  (33 ≤ b && b ≤ 126) && ![34, 40, 41, 44, 47, 58, 59, 60, 61, 62, 63, 64, 91, 92, 93, 123, 125].contains b

theorem wsp_symbol : Symbol (.ref "wsp") wsp := by
  have sp := (Symbol.range 32 32).ref "sp"
  have ht := (Symbol.range 9 9).ref "htab"
  exact ((sp.alt ht).ref "wsp").congr _ (by decide +kernel)

theorem obsText_symbol : Symbol (.ref "obs-text") (fun b => 128 ≤ b) :=
  ((Symbol.range 128 255).ref "obs-text").congr _ (by decide +kernel)

theorem fieldVChar_symbol : Symbol (.ref "field-vchar") fieldVChar := by
  have visible := (Symbol.range 33 126).ref "vchar"
  exact ((visible.alt obsText_symbol).ref "field-vchar").congr _ (by decide +kernel)

theorem fieldOctet_symbol : Symbol (.ref "field-octet") fieldOctet :=
  (wsp_symbol.alt fieldVChar_symbol).ref "field-octet"

theorem tchar_symbol : Symbol (.ref "tchar") tchar := by
  have digit := (Symbol.range 48 57).ref "digit"
  have alpha := ((Symbol.range 65 90).alt (.range 97 122)).ref "alpha"
  have punctuation := (((Symbol.range 33 33).alt (.range 35 39)).alt
    (.range 42 43)).alt (.range 45 46)
  have all := ((((punctuation.alt digit).alt alpha).alt
    (.range 94 96)).alt (.range 124 124)).alt (.range 126 126)
  exact (all.ref "tchar").congr _ (by decide +kernel)

/-- §5.6.2. Nonempty, with no implicit case conversion or stripping. -/
def Token (s : Octets) : Prop := s ≠ [] ∧ ∀ b ∈ s, tchar b

theorem matches_token : Matches (.ref "token") s ↔ Token s := by
  rw [rule "token" (.rep 1 none (.ref "tchar")), tchar_symbol.many]
  simp [Token, Nat.one_le_iff_ne_zero]

theorem token_iff : Syntax "token" s ↔ Token s := matches_token

theorem fieldName_iff : Syntax "field-name" s ↔ Token s :=
  (rule "field-name" (.ref "token")).trans matches_token

theorem Token.fold (h : Token s) : Token (foldCase s) := by
  have stable : ∀ b : UInt8, tchar b.toAsciiLower = tchar b := by decide +kernel
  constructor
  · simp [foldCase, h.1]
  · simpa [foldCase, stable] using h.2

theorem Token.fieldOctets (h : Token s) : ∀ b ∈ s, fieldOctet b := by
  have ok : ∀ b, tchar b → fieldOctet b := by decide +kernel
  exact fun b hb => ok b (h.2 b hb)

/-- §5.6.3. No Unicode separators, CR, or LF. -/
def OWS (s : Octets) : Prop := ∀ b ∈ s, wsp b

def RWS (s : Octets) : Prop := s ≠ [] ∧ OWS s

theorem matches_ows : Matches (.ref "ows") s ↔ OWS s := by
  rw [rule "ows" (.rep 0 none (.ref "wsp")), wsp_symbol.many]
  simp [OWS]

theorem OWS.append (a : OWS x) (b : OWS y) : OWS (x ++ y) :=
  List.forall_mem_append.mpr ⟨a, b⟩

theorem ows_iff : Syntax "OWS" s ↔ OWS s := matches_ows

theorem rws_iff : Syntax "RWS" s ↔ RWS s := by
  change Matches (.ref "rws") s ↔ _
  rw [rule "rws" (.rep 1 none (.ref "wsp")), wsp_symbol.many]
  simp [RWS, OWS, Nat.one_le_iff_ne_zero]

theorem bws_iff : Syntax "BWS" s ↔ OWS s :=
  (rule "bws" (.ref "ows")).trans matches_ows

inductive Space where
  | optional | required | bad
  deriving DecidableEq, Repr

namespace Space

/-- Whitespace belongs to a particular position in a field grammar. -/
def Reads : Space → Octets → Prop
  | .required => RWS
  | .optional | .bad => OWS

/-- BWS MUST NOT be generated, even though a receiver parses it. -/
def Sends (k : Space) (s : Octets) : Prop := k.Reads s ∧ (k = .bad → s = [])

/-- Sender advice at an OWS site. In-place filtering allows overwriting
an existing span without changing its width. -/
inductive Site where
  | readable
  | compact
  | overwrite (old : Octets)
  deriving DecidableEq, Repr

def Preferred (site : Site) (k : Space) (s : Octets) : Prop :=
  k.Sends s ∧ match k, site with
    | .bad, _ => True
    | .required, _ | .optional, .readable => s = [32]
    | .optional, .compact => s = []
    | .optional, .overwrite old => s = [] ∨ s.length = old.length

/-- Semantic representative. Forwarding an unchanged OWS/RWS spelling is
also permitted. BWS carries no meaning and is removed before evaluation. -/
def Interprets (k : Space) (s out : Octets) : Prop :=
  k.Reads s ∧ out = (if k = .bad then [] else [32])

theorem Interprets.canonical {k : Space} (h : k.Interprets s out) : k.Sends out := by
  rcases h with ⟨_, rfl⟩
  cases k <;> simp [Sends, Reads, RWS, OWS, wsp]

end Space
end Http
