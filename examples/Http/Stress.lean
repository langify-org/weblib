import HttpDecide

/-!
# Optional long inputs for the reference operations

Run `lake env bash tools/run-lean.sh examples/Http/Stress.lean 100000`.
The argument is a positive repetition count. Check answers, never a
timing threshold. These examples are no proof of resource bounds.
-/

open Http

private def check (label : String) (task : Unit → Bool) : IO Unit := do
  let start ← IO.monoMsNow
  unless task () do throw (IO.userError label)
  IO.println s!"{label} {(← IO.monoMsNow) - start} ms"

private def syntaxChecks (n : Nat) (body : Octets) : IO Unit := do
  check "token and field" fun _ => isToken body && isFieldValue body
  check "nesting" fun _ => (Comment.parse (List.replicate n 40 ++ List.replicate n 41)).isSome
  check "unclosed" fun _ => (Comment.parse (List.replicate n 40 ++ List.replicate (n-1) 41)).isNone
  check "quote" fun _ => ((unquote (34 :: body ++ [34])).map List.length) == some n
  let padded := bytes "a/b" ++ (List.replicate n [59,32]).flatten
  check "empty slots" fun _ => (parseMediaType padded).map (·.parameters.length) == some n
  check "final error" fun _ => (parseMediaType (padded ++ [0])).isNone
  check "early stop" fun _ => (ListRule.Scanner.token.receive {} 0 (List.replicate n 44)).isNone
  check "date bound" fun _ => (Date.parseTree body).isNone

private def mediaChecks (n : Nat) (body : Octets) : IO Unit := do
  let ps := (List.range n).map (fun i => (bytes s!"p{i}", bytes "V"))
  let m : Media := ⟨⟨[97], [98]⟩, ps⟩
  check "distinct" fun _ => m.uniqueNames
  check "print and parse" fun _ => (m.render.bind parseMedia).map (·.parameters.length) == some n
  check "reordering" fun _ => m.equivalent .standard {m with parameters := ps.reverse}
  let mixed : Media := ⟨⟨bytes "multipart", bytes "mixed"⟩, [(bytes "boundary", bytes "x")]⟩
  check "many parts" fun _ =>
    let parts := List.replicate n [13,10,65,10,13,255]
    (Multipart.compose mixed parts).bind (Multipart.separate .recipient mixed)
      |>.map List.length == some n
  check "folded part" fun _ =>
    let h := Multipart.Header.mk [65] [] (List.replicate n [9, 120])
    let e := Multipart.Entity.mk [h] (some [255])
    let rx := (Multipart.writeEntities mixed [e]).bind (Multipart.readEntities .recipient mixed)
    (rx.bind List.head?).map (fun part => part.part.headerLines.length) == some (n + 1)
  check "agreement" fun _ =>
    let lines := List.replicate n (Field.mk ContentType.name (bytes "A/b;Z=1"))
    (ContentType.agree .standard lines).isSome
  check "long part" fun _ =>
    let parts := [body]
    ((Multipart.compose mixed parts).bind (Multipart.parse .recipient mixed)) == some parts

private def fieldsChecks (n : Nat) : IO Unit := do
  let fs := List.replicate n (Field.mk [97] [98])
  check "index" fun _ => ((index fs).lookup [65]).length == n
  check "aggregate limit" fun _ => Limits.fits {value := fun _ => some (n*3)} fs
  check "streaming limit" fun _ =>
    let limit : Limits := {total := some (2*n), value := fun _ => some (n*3)}
    match limit.meter.feed fs with
    | none => false
    | some state => state.total == 2*n && (state.push ⟨[65], []⟩).isNone
  check "complete" fun _ => (readHeaders (fs.map .line ++ [.finish])).map List.length == some n
  check "pass through" fun _ =>
    (Proxy.forward .reject 64 (fun _ => .pass) {headers := fs}).map (·.headers.length) == some n
  let reg : ListRegistry := fun _ => [.tokens {}]
  have decl : ListAlternative.tokens {} ∈ reg.lookup [65] := List.mem_cons_self
  check "coalesce" fun _ => (coalesce reg [65] decl .token fs).map (·.2.length) == some n
  check "repetition" fun _ => Fields.repetition reg .cookieResponse ⟨fs, fs⟩
  let options := List.replicate n (Field.mk (bytes "Connection") [98])
  check "nominations" fun _ =>
    (Proxy.readOptions 0 options).join.map List.length == some n

def main (args : List String) : IO Unit := do
  let some n := (args.head?.getD "10000").toNat? | throw (IO.userError "expected a count")
  if n == 0 then throw (IO.userError "expected a positive count")
  let body := List.replicate n (97 : UInt8)
  syntaxChecks n body
  mediaChecks n body
  fieldsChecks n
