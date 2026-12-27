import Envspec.Terrain
/-! What `Numbers` and the words of `Envspec.Terrain` give, one line for each question of compare.py. -/
open Envspec Envspec.Terrain
def ints (s : String) : List Int := (s.splitOn " ").map String.toInt!
def tie (k : Int) : Tie := if k = 0 then .lowest else if k = 1 then .latest else .noClass
def numbers (l : List Int) : String := ";".intercalate (l.map toString)
def pixel : List Int → Pixel Ground
  | [f, a, b, c, g, i] => ⟨g, ⟨i = 1, readForm f, [Change.read a, Change.read b, Change.read c]⟩⟩
  | _ => ⟨0, ⟨false, none, []⟩⟩
partial def groups (n : Nat) (l : List Int) : List (List Int) := if l.isEmpty then [] else l.take n :: groups n (l.drop n)
def total (l : List (Int × Int)) (g : Int) : Int := (l.map fun p => if p.1 = g then p.2 else 0).sum
/-- `f.safe` is the label's own lead, `flag` whether the answer is safe. -/
def show_ (parts : List Int) (f : Numbers.Figures) (flag : Bool) : String :=
  s!"{f.label},{f.gap},{f.slack},{f.safe},{flag},{f.whole},{numbers parts},{numbers f.shares}"
/-- The centres with their places in the table as names. -/
def centres (t : List (List Int)) : List (Centre Nat) := t.zipIdx.map fun (c, i) => ⟨i, point c⟩
/-- The label in words, for the shares that the program has. -/
def inWords (slopes : Bool) (t : List (List Int)) (f : Numbers.Figures) : Int :=
  ((nearest (centres t) (point (used slopes f.shares))).map fun c => (c.name : Int)).getD (-1)
def answer (line : String) : String :=
  match line.splitOn "|" with
  | ["code", v] => match ints v with
    | [s, t, i, l, a, b, c] =>
      let s := if s = 0 then Side.plains else .slopes
      let n := Numbers.code s (tie t) (i = 1) l a b c
      let w := (spot s (tie t) (pixel [l, a, b, c, 1, i]).value).number
      if n = w then toString n else s!"numbers {n} words {w}"
    | _ => "?"
  | ["labels", rule, forms, pixels, t5, t7, t3, w7, w3] => match ints rule with
    | [t, own, empty, least, size] =>
      let table := fun s : String => (s.splitOn ";").map ints
      let form := total ((groups 3 (ints forms)).map fun p => (if (p.getD 2 0) = 1 then (p.getD 0 0) else 15, (p.getD 1 0)))
      let pixels := groups 6 (ints pixels)
      let p5 := Numbers.terrain_parts form
      let f := Numbers.figured false (table t5) true p5
      let side := fun (s : Side) (cs : List (List Int)) (list : List Int) => Id.run do
        let area := total (pixels.map fun p => (Numbers.code s (tie t) ((p.getD 5 0) = 1) (p.getD 0 0) (p.getD 1 0) (p.getD 2 0) (p.getD 3 0), (p.getD 4 0)))
        let q := Numbers.side_parts (own = 1) (empty = 1) area
        let g := Numbers.figured (s = .slopes) cs (Numbers.asked least size f.label list) q
        let z := pixels.map pixel
        let exact := (landsOf s).mapM (landShare (own = 1) (empty = 1) s (tie t) z)
        let words := if q.2 = 0 then exact.isNone else exact == some (exactShares (used (s = .slopes) q.1) q.2)
        let label := if g.label = -1 then true else inWords (s = .slopes) cs g = g.label
        return show_ q.1 g (safeSide least size f list g) ++ (if words && label then "" else " differs from the words")
      show_ p5.1 f (f.safe || f.whole ≤ 0) ++ (if f.label = -1 || inWords false (table t5) f = f.label then "" else " differs from the words")
        ++ "|" ++ side .plains (table t7) (ints w7) ++ "|" ++ side .slopes (table t3) (ints w3)
    | _ => "?"
  | _ => "?"
partial def go (i o : IO.FS.Stream) : IO Unit := do
  let l ← i.getLine
  if l.isEmpty then return
  o.putStrLn (answer ((l.splitOn "\n").head!))
  go i o
def main : IO Unit := do go (← IO.getStdin) (← IO.getStdout)
