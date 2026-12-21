import Init.Data.Rat

namespace JsonText

/-- §6. A signed coefficient times a power of ten. Keep the exponent symbolic.
The sign of zero is still available to the receiver. -/
structure Number where
  negative : Bool
  coefficient : Nat
  exponent : Int
  deriving DecidableEq, Repr

namespace Number

/-- One choice of interpretation, without rounding or a fixed precision. -/
def exactValue (n : Number) : Rat :=
  let m : Rat := if n.negative then -(n.coefficient : Rat) else n.coefficient
  match n.exponent with
  | .ofNat e => m * 10 ^ e
  | .negSucc e => m / 10 ^ (e + 1)

private def decimal (digits : List Char) : Nat :=
  digits.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0

private def digits (cs : List Char) : Option (List Char × List Char) :=
  let (ds, rest) := cs.span Char.isDigit
  if ds.isEmpty then none else some (ds, rest)

private def integer : List Char → Option (List Char × List Char)
  | '0' :: rest => some (['0'], rest)
  | cs => digits cs

private def fraction : List Char → Option (List Char × List Char)
  | '.' :: rest => digits rest
  | cs => some ([], cs)

private def exp : List Char → Option (Int × List Char)
  | 'e' :: cs | 'E' :: cs => do
    let (neg, ds) := match cs with
      | '-' :: rest => (true, rest)
      | '+' :: rest => (false, rest)
      | rest => (false, rest)
    let (es, rest) ← digits ds
    let e : Int := decimal es
    return (if neg then -e else e, rest)
  | cs => some (0, cs)

/-- Read one number. A leading zero ends the integer part. The enclosing
production must consume the remainder, so e.g. `01` cannot be a JSON text. -/
def read (cs : List Char) : Option (Number × List Char) := do
  let (neg, body) := match cs with
    | '-' :: rest => (true, rest)
    | rest => (false, rest)
  let (whole, rest) ← integer body
  let (frac, rest) ← fraction rest
  let (e, rest) ← exp rest
  return (⟨neg, decimal (whole ++ frac), e - frac.length⟩, rest)

end Number
end JsonText
