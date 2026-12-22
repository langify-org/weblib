import WeblibInterop

/-! HTTP differential runners. Shrink by deleting choices, using the
first alternative for any missing draw. No implementation-derived
answers enter the JSON sent to a peer. -/
namespace Interop.Http
open Lean

structure Draw where
  xs : Array Nat

def Draw.n (d : Draw) (i count : Nat) : Nat := d.xs.getD i 0 % count
def Draw.b (d : Draw) (i : Nat) : Bool := d.n i 2 == 1
def Draw.bits (d : Draw) (start count : Nat) : Array Bool :=
  (Array.range count).map fun k => d.b (start + k)
def Draw.pick [Inhabited α] (d : Draw) (i : Nat) (values : Array α) :=
  values[d.n i values.size]!
def Draw.text (d : Draw) (i : Nat) (values : Array String) := d.pick i values
def Draw.letter (d : Draw) (i : Nat) := String.singleton (Char.ofNat (65 + d.n i 26))
def Draw.byte (d : Draw) (i : Nat) := String.singleton (Char.ofNat (d.n i 256))

def run (suite label : String) (count draws : Nat) (sample : Draw → Json) : IO Unit :=
  Interop.check label ("Interop/" ++ suite ++ "/compare.mjs") count
    ((Array.range draws).mapM fun _ => IO.rand 0 65535) (fun xs => sample ⟨xs⟩)

def report [FromJson α] (observe : α → Json) : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let .ok request := Json.parse line >>= fromJson? (α := α)
      | throw (IO.userError s!"invalid HTTP comparison input {line}")
    IO.println (observe request).compress

end Interop.Http
