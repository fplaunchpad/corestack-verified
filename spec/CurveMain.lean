import Envspec
import Envspec.Parse

/-! Reference program.
`curve classes`: `dw CLASS COVER` and `indiasat MONTH CLASS COVER`.
`curve soils`: `CODE DRAINED UNDRAINED`.
`curve numbers FILE`: each line is COVER SOIL SLOPE. Prints the corrected number
and the dry, average and wet retentions, rounded down to 12 decimals, without
and then with a least number of 30.
`curve july FILE`: the first line is S1 S2 S3. Each later line is the rain of the
older record, a `|`, and the rain of the new record. Prints the runoff of every
day of the new record. -/

open Envspec Envspec.Curve

def covers : List (String × Cover) :=
  [("trees", .trees), ("grass", .grass), ("shrub", .shrub), ("bare", .bare), ("crops", .crops),
   ("built", .built), ("flooded", .flooded), ("water", .water)]
def soils : List (String × Soil) := [("A", .A), ("B", .B), ("C", .C), ("D", .D)]
def nameIn [BEq α] (l : List (String × α)) (x : Option α) : String :=
  ((l.find? fun p => some p.2 == x).map (·.1)).getD "-"

def decimal (q : Rat) : String := toString (q * 1000000000000).floor

def rain (xs : List Reading) (start : Int) : Series :=
  let a := xs.toArray
  fun d => if d < start then none else (a[(d - start).toNat]?).join

def main (args : List String) : IO Unit := do
  match args with
  | ["classes"] =>
    for c in [0:9] do IO.println s!"dw {c} {nameIn covers (Cover.ofDynamicWorld c)}"
    for m in [1:13] do for c in [0:14] do
      IO.println s!"indiasat {m} {c} {nameIn covers (Cover.ofIndiaSat (seasonOf m) c)}"
  | ["soils"] =>
    for c in [0:15] do
      IO.println s!"{c} {nameIn soils (Soil.ofCode true c)} {nameIn soils (Soil.ofCode false c)}"
  | ["numbers", path] =>
    for line in ← IO.FS.lines path do
      let [k, g, s] := line.splitOn " " | throw (IO.userError "expected COVER SOIL SLOPE")
      let some k := covers.lookup k | throw (IO.userError "bad cover")
      let some g := soils.lookup g | throw (IO.userError "bad soil")
      let some s := parseRat s | throw (IO.userError "bad slope")
      let c := sloped expo (number k g) s
      let three := [dry c, c, wet c]
      IO.println (" ".intercalate ((c :: three.map storage ++ three.map (storage <| floored 30 ·)).map decimal))
  | ["july", path] =>
    let lines ← IO.FS.lines path
    let some [S1, S2, S3] := lines[0]?.bind fun l => (l.splitOn " ").mapM parseRat
      | throw (IO.userError "expected three retentions")
    for line in lines.toList.drop 1 do
      let some [old, new] := (line.splitOn " | ").mapM fun p => (p.splitOn " ").mapM parseReading
        | throw (IO.userError "expected OLD | NEW")
      let s := joined 0 (rain old (-(old.length : Int))) (rain new 0)
      IO.println (" ".intercalate ((List.range new.length).map fun d : Nat =>
        match Runoff.daily s S1 S2 S3 d with | some q => decimal q | none => "-"))
  | _ => throw (IO.userError "usage: curve classes | soils | numbers FILE | july FILE")
