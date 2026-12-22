import Uri

open Uri

/-- These three domains have different uses in a schema. -/
example : Reference "../x" ∧ ¬Syntax "../x" := by
  rw [← isReference_iff, ← isUri_iff]
  decide +kernel

example : Syntax "x:#" ∧ ¬Absolute "x:#" := by
  rw [← isUri_iff, ← isAbsolute_iff]
  decide +kernel

example : Absolute "x://a:65536/" := isAbsolute_iff.mp (by decide +kernel)

-- The same authority cannot pass the TCP check under any policy.
example (p : TcpPolicy) : ¬ Contact p "x" (Authority.split "a:65536") := by
  intro h
  have bound := h.port_bound (s := "65536") (n := 65536)
    (by decide +kernel) (Abnf.Decimal.parse_iff.mp (by decide +kernel))
  exact (by decide : ¬ (65536 ≤ 65535)) bound

-- Reject separators even when a host language allows them in a numeral.
#guard !isReference "x://a:1_000/"
#guard Abnf.Decimal.parse "1_000" == none
#guard Abnf.Decimal.parse "00080" == some 80
#guard Abnf.Decimal.parse "" == none

-- A kernel-checked derivation all the way through strict resolution.
example : Resolves "x:/b/a" "../g" { scheme := some "x", path := "/g" } :=
  resolve_iff.mp (by decide +kernel)

-- Generic URIs may contain octets with no UTF-8 interpretation.
example : Syntax "x:#%FF" ∧ Percent.decode "%FF" = none := by
  rw [← isUri_iff]
  decide +kernel

example : Percent.decode "%252F" = some "%2F" := by decide +kernel
example : Percent.decode "%e4%ba%ac" = some "京" := by decide +kernel

-- RFC 3986 §5.4, grouped by the expected base prefix.
private def casesAt (base target : String) (inputs : List (String × String)) : Bool :=
  inputs.all fun (ref, suffix) =>
    (resolve base ref).map Components.render == some (target ++ suffix)

private def casesFromBase := casesAt "http://a/b/c/d;p?q"

-- Normal examples, including query inheritance and authority replacement.
#guard casesFromBase "" [("g:h","g:h"), ("//g","http://g")]
#guard casesFromBase "http://a/b/c/" [
  ("g","g"), ("./g","g"), ("g/","g/"), ("?y","d;p?y"), ("g?y","g?y"),
  ("#s","d;p?q#s"), ("g#s","g#s"), ("g?y#s","g?y#s"), (";x",";x"),
  ("g;x","g;x"), ("g;x?y#s","g;x?y#s"), ("","d;p?q"), (".",""), ("./","")]
#guard casesFromBase "http://a/b/" [("..",""), ("../",""), ("../g","g")]
#guard casesFromBase "http://a/" [("/g","g"), ("../..",""), ("../../",""), ("../../g","g")]

-- Abnormal examples and strict treatment of a repeated scheme.
#guard casesFromBase "http://a/" [("../../../g","g"), ("../../../../g","g"),
  ("/./g","g"), ("/../g","g")]
#guard casesFromBase "http://a/b/c/" [
  ("g.","g."), (".g",".g"), ("g..","g.."), ("..g","..g"), ("./g/.","g/"),
  ("g/./h","g/h"), ("g/../h","h"), ("g;x=1/./y","g;x=1/y"), ("g;x=1/../y","y"),
  ("g?y/./x","g?y/./x"), ("g?y/../x","g?y/../x"), ("g#s/./x","g#s/./x"),
  ("g#s/../x","g#s/../x")]
#guard casesFromBase "http://a/b/" [("./../g","g")]
#guard casesFromBase "" [("http:g","http:g")]

-- Extra boundaries. Preserve empty separators, escaped segments and spelling.
#guard casesFromBase "http://a/b/c/" [
  ("?","d;p?"), ("#","d;p?q#"), ("%2e%2e/g","%2e%2e/g"),
  ("a%2Fb/../g","g"), ("x//y","x//y")]
#guard casesAt "https://example.org" "https://example.org/" [("x","x")]
#guard ["http://[::1]/", "http://[::ffff:192.0.2.1]/", "x://[v1.a:b]/",
  "x://host:/", "a:b", "a/b:c", "//"].all isReference
#guard ["%0", "%GG", "x#y#z", "1:g", "a b", "x://[1::2::3]/", "x://[::%25eth0]/",
  "x://[12345::1]/", "https://example.org/京"].all (fun s => !isReference s)
