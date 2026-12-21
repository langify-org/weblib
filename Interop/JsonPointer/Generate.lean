import WeblibInterop

open Interop

private def key : IO String := do
  let chars ← (List.range (← IO.rand 0 9)).mapM fun _ => pick "a01/~京🌱\n\x00\\\"".toList.toArray
  return String.ofList chars

private def pointer : IO (Array Char) := do
  let mut text := ""
  for _ in [:← IO.rand 0 5] do
    text := text ++ "/" ++ (((← key).replace "~" "~0").replace "/" "~1")
  let value ← pick #[text, text, "x" ++ text, text ++ "/~", text ++ "/~2", "/" ++ (← key)]
  return value.toList.toArray

def main : IO Unit := do
  let peers := if (← IO.getEnv "WEBLIB_POINTER_PEER").isSome then "JS + C++" else "JS"
  check s!"JSON Pointer keys ({peers})" "Interop/JsonPointer/keys.mjs" 128 pointer
    (fun chars => .str (String.ofList chars.toList))
