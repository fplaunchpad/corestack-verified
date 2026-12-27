import Answer
/-! Reads the lines that `run check` reads, and says for each whether `bounded` holds: the two definitions side by side. -/
open Answer

def chain : List (ℤ × ℤ) → Chain
  | [] => .stop 1 0
  | [a] => .stop a.1 a.2
  | a :: l => .step a.1 a.2 (chain l)

def pairs : List ℤ → List (ℤ × ℤ) | a :: b :: l => (a, b) :: pairs l | _ => []

def answer (l : List ℤ) : Bool := Id.run do
  let x := l[0]!; let n := l[1]!.toNat; let p := ((l.drop 2).take n).toArray; let l := l.drop (2 + n)
  let two (i : Nat) := (l[i]!, l[i + 1]!)
  let r := l.drop 14; let a := r[0]!.toNat; let r1 := r.drop (1 + 2 * a); let b := r1[0]!.toNat; let r2 := r1.drop (1 + 2 * b)
  let part (r : List ℤ) := chain (pairs ((r.drop 1).take (2 * r[0]!.toNat)))
  let c : Certificate := ⟨l[2]!, l[3]!, two 4, two 6, part r, two 8, two 10, two 12, part r1, part r2⟩
  bounded (fun i => p.getD i 0) n x c l[0]! l[1]!

def main (a : List String) : IO Unit := do
  for l in (← IO.FS.lines a.head!) do
    IO.println (answer ((l.splitOn " ").map String.toInt!))
