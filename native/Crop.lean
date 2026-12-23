import Std

/- A row is one pixel's chronological history, aligned before entering this kernel.
   Each observation is one byte, 255 for no observation, 0..13 for IndiaSAT.
   For the projected uniform grid, cell area cancels from the intensity ratio. -/
structure Totals where
  kh : Nat := 0
  other : Nat := 0
  twice : Nat := 0
  thrice : Nat := 0
  ever : Nat := 0
  missing : Nat := 0
  deriving Repr, DecidableEq

def join (a b : Totals) : Totals :=
  ⟨a.kh+b.kh, a.other+b.other, a.twice+b.twice, a.thrice+b.thrice,
   a.ever+b.ever, a.missing+b.missing⟩

def weighted (a : Totals) := a.kh + a.other + 2*a.twice + 3*a.thrice
def crop (c : Nat) : Bool := 8 ≤ c && c ≤ 11

def one (history : List Nat) (year : Nat) : Totals :=
  let c := history[year]?.getD 255
  ⟨if c = 8 then 1 else 0, if c = 9 then 1 else 0,
   if c = 10 then 1 else 0, if c = 11 then 1 else 0,
   if history.any crop then 1 else 0, if c = 255 then 1 else 0⟩

def reduce (y : Nat) (xs : List (List Nat)) : Totals :=
  xs.foldl (fun t x => join t (one x y)) {}

theorem join_assoc (a b c : Totals) : join (join a b) c = join a (join b c) := by
  simp [join, Nat.add_assoc]

theorem shift (y : Nat) (xs : List (List Nat)) (a b : Totals) :
    xs.foldl (fun t x => join t (one x y)) (join a b) =
    join a (xs.foldl (fun t x => join t (one x y)) b) := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons, join_assoc, ih]

theorem partition (y : Nat) (xs ys : List (List Nat)) :
    reduce y (xs ++ ys) = join (reduce y xs) (reduce y ys) := by
  unfold reduce
  rw [List.foldl_append]
  exact shift y ys (reduce y xs) {}

theorem pixelBound (xs : List Nat) (y : Nat) :
    weighted (one xs y) ≤ 3 * (one xs y).ever := by
  unfold weighted one
  cases h : xs[y]? with
  | none => simp
  | some c =>
    have mem := List.mem_of_getElem? h
    have good : 8 ≤ c → c ≤ 11 → xs.any crop = true := by
      intro h₁ h₂
      exact List.any_eq_true.mpr ⟨c, mem, by simp [crop,h₁,h₂]⟩
    simp only [Option.getD_some]
    by_cases h8 : c = 8
    · subst c; simp [good (by decide) (by decide)]
    by_cases h9 : c = 9
    · subst c; simp [good (by decide) (by decide)]
    by_cases h10 : c = 10
    · subst c; simp [good (by decide) (by decide)]
    by_cases h11 : c = 11
    · subst c; simp [good (by decide) (by decide)]
    simp [h8,h9,h10,h11]

theorem intensityBound (y : Nat) (xs : List (List Nat)) :
    weighted (reduce y xs) ≤ 3 * (reduce y xs).ever := by
  induction xs with
  | nil => simp [reduce, weighted]
  | cons a xs ih =>
    have h := pixelBound a y
    have step : reduce y (a :: xs) = join (one a y) (reduce y xs) := by
      rw [show a :: xs = [a] ++ xs from rfl, partition]
      simp [reduce, join]
    rw [step]
    simp only [weighted, join] at *
    omega

-- A tile traversal can change cell order. This says nothing about whether
-- the mask emitted every cell once. That remains a separate obligation.
theorem reorder (y : Nat) {xs ys : List (List Nat)} (p : xs.Perm ys) :
    reduce y xs = reduce y ys := by
  have cons (x : List Nat) (zs : List (List Nat)) :
      reduce y (x :: zs) = join (one x y) (reduce y zs) := by
    rw [show x :: zs = [x] ++ zs from rfl, partition]
    simp [reduce, join]
  induction p with
  | nil => rfl
  | cons x _ ih => rw [cons, cons, ih]
  | swap x z rest =>
      simp only [cons, join]
      simp [Nat.add_left_comm]
  | trans _ _ h k => exact h.trans k

-- Extending a fixed cell's observation period can only add to its union
-- membership. An old observation keeps its original numerator.
theorem extendHistory (past future : List Nat) (y : Nat) (hy : y < past.length) :
    (one past y).ever ≤ (one (past ++ future) y).ever ∧
    weighted (one past y) = weighted (one (past ++ future) y) := by
  simp only [one, weighted, List.getElem?_append_left hy, List.any_append]
  cases past.any crop <;> simp

-- Compare exact non-negative integer areas in any common scale.
def replayAreas (path : String) : IO Unit := do
  for line in (← IO.FS.lines path) do
    let some [k,o,d,t,e] := (line.splitOn " ").mapM String.toNat?
      | throw (IO.userError "expected five natural numbers")
    let a : Totals := ⟨k,o,d,t,e,0⟩
    IO.println s!"{weighted a} {e} {k+o+d+t}"

-- Reuse the proved reduction on complete histories from one grid row at
-- a time. A frame is a little-endian UInt16 cell count and n × 9 bytes.
-- The caller checks each row before applying latitude-dependent weights.
def reduceRows (path : String) : IO Unit := do
  let data ← IO.FS.readBinFile path
  let mut pos := 0
  while pos < data.size do
    if pos+2 > data.size then throw (IO.userError "truncated size")
    let n := data[pos]!.toNat + 256 * data[pos+1]!.toNat
    pos := pos+2
    if n == 0 || pos+n*9 > data.size then throw (IO.userError "bad row length")
    let mut rows := #[]
    for _ in [:n] do
      let mut row := #[]
      for _ in [:9] do
        let c := data[pos]!.toNat
        if c > 13 && c != 255 then throw (IO.userError "unknown class")
        row := row.push c
        pos := pos+1
      rows := rows.push row.toList
    let xs := rows.toList
    for y in [:9] do
      let a := reduce y xs
      IO.println s!"{a.kh} {a.other} {a.twice} {a.thrice} {a.ever} {a.missing} {weighted a}"

def main (args : List String) : IO Unit := do
  let [path, n] := args | throw (IO.userError "usage: crop FILE YEARS")
  if n == "areas" then return ← replayAreas path
  if n == "rows9" then return ← reduceRows path
  let some k := n.toNat? | throw (IO.userError "invalid years")
  let file ← IO.FS.readBinFile path
  if k == 0 || file.size % k != 0 then throw (IO.userError "incomplete history")
  let mut rows := #[]
  for i in [:file.size/k] do
    let mut row := #[]
    for j in [:k] do
      let c := file[i*k+j]!.toNat
      if c > 13 && c != 255 then throw (IO.userError "unknown class")
      row := row.push c
    rows := rows.push row.toList
  let xs := rows.toList
  for y in [:k] do
    let a := reduce y xs
    IO.println s!"{a.kh} {a.other} {a.twice} {a.thrice} {a.ever} {a.missing} {weighted a}"
