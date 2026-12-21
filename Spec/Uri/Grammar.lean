import Abnf.Alphabet
import Abnf.Notation
import Abnf.Decision

/-! RFC 3986 §§2–4, Appendix A. The generic grammar has no port bound
and is independent of each scheme's additional restrictions. Common
pieces are factored out. An empty literal spells the empty path. -/
namespace Uri
open Abnf

/- Copyright (C) The Internet Society 2005.  This version of this ABNF grammar is part of
RFC 3986; see the RFC itself for full legal notices. -/
def grammar : Grammar := abnf% r##"
  URI-reference = URI / relative-ref
  URI           = absolute-URI [ "#" fragment ]
  absolute-URI  = scheme ":" hier-part [ "?" query ]
  relative-ref  = relative-part [ "?" query ] [ "#" fragment ]
  hier-part     = network / path-absolute / path-rootless / path-empty
  relative-part = network / path-absolute / path-noscheme / path-empty
  network       = "//" authority path-abempty

  scheme    = ALPHA *(ALPHA / DIGIT / %x2B / %x2D-2E)
  authority = [userinfo "@"] host [":" port]
  userinfo  = *(name-char / ":")
  host      = IP-literal / IPv4address / reg-name
  reg-name  = *name-char
  port      = *DIGIT

  IP-literal  = "[" ( IPv6address / IPvFuture ) "]"
  IPvFuture   = "v" 1*HEXDIG "." 1*(safe / ":")
  IPv6address = 6block low32
              / "::" 5block low32
              / [h16] "::" 4block low32
              / [*1block h16] "::" 3block low32
              / [*2block h16] "::" 2block low32
              / [*3block h16] "::" block low32
              / [*4block h16] "::" low32
              / [*5block h16] "::" h16
              / [*6block h16] "::"
  block       = h16 ":"
  h16         = 1*4HEXDIG
  low32       = block h16 / IPv4address
  IPv4address = dec-octet 3("." dec-octet)
  dec-octet   = DIGIT / %x31-39 DIGIT / %x31 2DIGIT / %x32 %x30-34 DIGIT / %x32.35 %x30-35

  path          = path-abempty / path-absolute / path-noscheme / path-rootless / path-empty
  path-abempty  = *("/" segment)
  path-absolute = "/" [segment-nz path-abempty]
  path-noscheme = segment-nz-nc path-abempty
  path-rootless = segment-nz path-abempty
  path-empty    = ""
  segment       = *pchar
  segment-nz    = 1*pchar
  segment-nz-nc = 1*(name-char / "@")
  pchar         = name-char / ":" / "@"
  query         = *query-char
  query-char    = pchar / "/" / "?"
  fragment      = query

  name-char   = safe / pct-encoded
  safe        = unreserved / sub-delims
  pct-encoded = "%" 2HEXDIG
  unreserved  = ALPHA / DIGIT / %x2D-2E / %x5F / %x7E
  reserved    = gen-delims / sub-delims
  gen-delims  = %x3A / %x2F / %x3F / %x23 / %x5B / %x5D / %x40
  sub-delims  = %x21 / %x24 / %x26-2C / %x3B / %x3D
"##

/-- §3. A URI has a scheme and may have a fragment. -/
def Syntax (s : String) : Prop := Accepts grammar "URI" (s.toList.map Char.toNat)

/-- §4.1. Includes the empty reference and relative paths. -/
def Reference (s : String) : Prop := Accepts grammar "URI-reference" (s.toList.map Char.toNat)

/-- §4.3. An absolute URI excludes a fragment, including an empty one. -/
def Absolute (s : String) : Prop := Accepts grammar "absolute-URI" (s.toList.map Char.toNat)

/-- §3.5. The fragment payload, without the leading number sign. -/
def Fragment (s : String) : Prop := Accepts grammar "fragment" (s.toList.map Char.toNat)

-- These certificates depend only on the grammar. They put no limit on
-- the length of a URI or on the number of path segments.
private theorem ref_ok : Covered grammar "URI-reference" 64 := by decide +kernel
private theorem uri_ok : Covered grammar "URI" 64 := by decide +kernel
private theorem frag_ok : Covered grammar "fragment" 64 := by decide +kernel
private theorem abs_ok : Covered grammar "absolute-URI" 64 := by decide +kernel

def isReference (s : String) : Bool :=
  check grammar "URI-reference" 64 ref_ok (s.toList.map Char.toNat)

def isUri (s : String) : Bool :=
  check grammar "URI" 64 uri_ok (s.toList.map Char.toNat)

def isAbsolute (s : String) : Bool :=
  check grammar "absolute-URI" 64 abs_ok (s.toList.map Char.toNat)

def isFragment (s : String) : Bool :=
  check grammar "fragment" 64 frag_ok (s.toList.map Char.toNat)

theorem isFragment_iff : isFragment s = true ↔ Fragment s := check_iff
theorem isUri_iff : isUri s = true ↔ Syntax s := check_iff
theorem isAbsolute_iff : isAbsolute s = true ↔ Absolute s := check_iff
theorem isReference_iff : isReference s = true ↔ Reference s := check_iff

theorem Absolute.no_hash (h : Absolute s) : '#' ∉ s.toList := by
  have ok : excludes grammar '#'.toNat 64 (.ref "absolute-uri") := by decide +kernel
  intro mem
  exact excludes_sound ok h (List.mem_map_of_mem mem)

/-- §4.2. A fragment with the leading number sign is itself a reference. -/
theorem Fragment.reference (h : Fragment s) : Reference ("#" ++ s) := by
  let opt := fun e => Expr.rep 0 (some 1) e
  let query := Expr.seq (.range 63 63) (.ref "query")
  let fragment := Expr.seq (.range 35 35) (.ref "fragment")
  have part : Accepts grammar "relative-part" [] :=
    witness 12 (by decide +kernel)
  have none : Derives grammar (opt query) [] :=
    .rep [] (by simp) (by simp) (by simp)
  have one : Derives grammar fragment (35 :: s.toList.map Char.toNat) :=
    Derives.seq (xs := [35]) (ys := s.toList.map Char.toNat)
      (.range (Nat.le_refl _) (Nat.le_refl _)) h
  have last : Derives grammar (opt fragment) (35 :: s.toList.map Char.toNat) := by
    rw [Derives.rep_iff]
    exact ⟨[_], by simp, by simp, fun w hw => by rw [List.mem_singleton.mp hw]; exact one,
      by simp⟩
  change Derives grammar (.ref "uri-reference") _
  rw [String.toList_append, List.map_append, Derives.ref_iff
    (e := .alt (.ref "uri") (.ref "relative-ref")) (by rfl)]
  apply Derives.right
  rw [Derives.ref_iff (e := .seq (.ref "relative-part") (.seq (opt query) (opt fragment))) (by rfl)]
  exact Derives.seq (xs := []) part (Derives.seq (xs := []) none last)

end Uri
