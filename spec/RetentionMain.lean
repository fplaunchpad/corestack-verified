import Envspec

/-! `retention table`: the OCaml file `native/runoff/table.ml`, for the six land covers.
`retention list`: WATER_RUNS_OFF COVER SOIL BIN DRY AVERAGE WET for all covers, to test the
lookup of the program.
`retention bins`: the largest difference in retention between the ends of a bin, for dry,
average and wet ground, in micrometres. Bin 100 is taken from 0.5 to 5. -/

open Envspec Envspec.Curve Envspec.Table

def pairs {α : Type} (xs : List α) : List (α × Nat) := xs.zip (List.range xs.length)

def main (args : List String) : IO Unit := do
  match args with
  | ["table"] =>
    IO.println "(* Written by Lean: `lake exe retention table` in `spec`. Do not edit.
   Retentions in micrometres for dry, average and wet ground, for each of trees,
   grass, shrub, bare, crops and built, then soils A to D, then slope bins 0 to
   100. See [spec/Envspec/RetentionTable.lean]. *)
let ground : int iarray = [:"
    for k in covers.take 6 do for g in soils do
      let rows := (List.range 101).map fun b =>
        let r := row k g b
        s!"{r.dry}; {r.average}; {r.wet}"
      IO.println (";\n".intercalate rows ++ ";")
    IO.println ":]"
  | ["list"] =>
    for w in [true, false] do for (k, i) in pairs covers do for (g, j) in pairs soils do
      for b in List.range 101 do
        let r := entry w k g b
        IO.println s!"{w} {i} {j} {b} {r.dry} {r.average} {r.wet}"
  | ["bins"] =>
    let mut worst : Row := ⟨0, 0, 0⟩
    for k in covers do for g in soils do for b in List.range 101 do
      let lo : Rat := (b : Rat) / 200
      let hi : Rat := if b < 100 then ((b+1 : Nat) : Rat) / 200 else 5
      let x := retentions expo k g lo
      let y := retentions expo k g hi
      let d := fun (u v : Rat) => micro (u - v)
      worst := ⟨max worst.dry (d x.dry y.dry), max worst.average (d x.average y.average),
        max worst.wet (d x.wet y.wet)⟩
    IO.println s!"dry {worst.dry} average {worst.average} wet {worst.wet}"
  | _ => throw (IO.userError "usage: retention table | list | bins")
