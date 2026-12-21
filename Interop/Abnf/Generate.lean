import WeblibInterop

/-! Generate a grammar together with distinguishing words. Deletion in
the shared shrinker removes choices, defaulting absent choices to zero. -/
open Interop

private def ch (n : Nat) := String.singleton (Char.ofNat n)
private def quoted (s : String) := "\"" ++ s ++ "\""
private def copies (s : String) (n : Nat) := String.join (List.replicate n s)

private def sample (xs : Array Nat) : String × List String := Id.run do
  let draw := fun i k => xs.getD i 0 % k
  let a := 65 + draw 1 26
  let b := 97 + draw 2 26
  let x := ch a
  let y := ch b
  let z := x ++ y
  let q := quoted z
  let n := draw 3 4 + 1
  let gap := #[" ", "\t", " ;" ++ z ++ "\r\n  "][draw 4 3]!
  let key := "Part-" ++ toString (draw 5 100)
  let rule := fun body => "RoOt = " ++ body ++ "\r\n"
  match draw 0 11 with
  | 0 =>
    let invalid := #["9" ++ rule q, rule ("%j" ++ q), rule ("(" ++ q), rule "%b12",
      rule ("\"" ++ z ++ "\t\""), (rule q).replace "\r\n" "\n", rule (q ++ q),
      rule (q ++ " /"), rule ("<" ++ z)]
    return (invalid[draw 6 invalid.size]!, [])
  | 1 =>
    return ("RoOt" ++ gap ++ "=" ++ gap ++ "<" ++ z ++ " prose> / (" ++ q ++ " [root])\r\n", [])
  | 2 =>
    let names := #["ALPHA","BIT","CHAR","CR","CRLF","CTL","DIGIT","DQUOTE","HEXDIG",
      "HTAB","LF","LWSP","OCTET","SP","VCHAR","WSP"]
    return (rule names[draw 6 names.size]!, [x, y, "", "0", "1", "9", "a", "F", " ", "\t",
      "\r", "\n", "\r\n", "\r\n ", "\"", ch 0, ch 127, ch 255, ch (draw 7 257)])
  | 3 =>
    return (rule (key.toUpper ++ " " ++ quoted y) ++ key ++ " = " ++ quoted x ++ "\r\n" ++
      key.toLower ++ " =/ %d33\r\n", [z, "!" ++ y, x, y, y ++ "!"])
  | 4 =>
    return (rule (s!"%d{a}-{a+n}"), [ch (a-1), x, ch (a+n), ch (a+n+1)])
  | 5 =>
    let digits := #["%x41.42", "%b1000001.1000010", "%d65.66"][draw 6 3]!
    return (rule (digits ++ " " ++ q), ["AB" ++ z, "ab" ++ z, z, "AB" ++ z.toLower])
  | 6 =>
    let atom := "(" ++ quoted x ++ " / %x21)"
    return (rule (toString n ++ atom ++ " [" ++ quoted y ++ "]"),
      [copies x n, copies "!" n ++ y, copies x (n+2), copies x (n-1)])
  | 7 =>
    return (rule (s!"{n}*{n+2}" ++ q), (List.range 5).map fun i => copies z (n-1+i))
  | 8 =>
    return (rule ("*" ++ quoted x ++ gap ++ "%x21 / " ++ q),
      ["!", copies x n ++ "!", z, z ++ "!", copies x n])
  | _ =>
    let mode := #["", "%i", "%I", "%s", "%S"][draw 6 5]!
    return (rule (mode ++ q), [z, z.toLower, z.toUpper, x.toLower ++ y.toUpper, x, ""])

def main : IO Unit :=
  check "ABNF (Python abnf)" "Interop/Abnf/compare.mjs" 640
    ((Array.range 8).mapM fun _ => IO.rand 0 65535) (Lean.toJson ∘ sample)
