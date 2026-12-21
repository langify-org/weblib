import Lean.Data.Json

/-! Seeded sequences. An external observer gets only the wire input and
checks the native executable. On disagreement, delete elements and retry. -/
namespace Interop

def pick [Inhabited α] (xs : Array α) : IO α := do
  return xs[← IO.rand 0 (xs.size - 1)]!

def check (label peer : String) (count : Nat) (generate : IO (Array α))
    (encode : Array α → Lean.Json) (minimum := 0) : IO Unit := do
  let seed := (← IO.getEnv "WEBLIB_SEED").getD "20261221"
  let some n := seed.toNat? | throw (IO.userError "expected a natural number for WEBLIB_SEED")
  IO.setRandSeed n
  let run := fun wire => IO.Process.output {cmd := "node", args := #[peer]} wire
  let observe := fun xs => run (encode xs).compress
  let samples ← (Array.range count).mapM fun _ => generate
  let wire := String.intercalate "\n" (samples.toList.map fun xs => (encode xs).compress)
  let batch ← run wire
  if batch.exitCode == 0 then
    IO.println s!"| {label} | {count} matched | generated · seed {seed} |"
    return
  -- Start individual processes only to isolate and shrink a disagreement.
  for sample in samples do
    let mut xs := sample
    let mut result ← observe xs
    if result.exitCode == 0 then continue
    let mut i := 0
    while xs.size > minimum && i < xs.size do
      let smaller := xs.eraseIdx! i
      let retry ← observe smaller
      if retry.exitCode == 0 then
        i := i + 1
      else
        xs := smaller
        result := retry
        i := 0
    throw (IO.userError s!"{label}, WEBLIB_SEED={seed}, reduced input={(encode xs).compress}\n{result.stderr}")
  throw (IO.userError s!"{label}, WEBLIB_SEED={seed}, batch failure\n{batch.stderr}")

end Interop
