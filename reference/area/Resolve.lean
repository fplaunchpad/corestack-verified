import Std

/- The caller has selected one watershed and one period. Values are exact
   rationals. Names, units and the correspondence of records are trusted.
   Unlike a rounded workbook, the input must distinguish missing from zero. -/
structure Hectares where
  value : Rat
  deriving Repr, DecidableEq

structure SquareMetres where
  value : Rat
  deriving Repr, DecidableEq

inductive Result where
  | missing
  | conflict
  | area (ha : Hectares)
  deriving Repr, DecidableEq

def resolve (tol : Rat) (period : Option Hectares) (legacy : Option SquareMetres) : Result :=
  match period, legacy with
  | none, none => .missing
  | some h, none => .area h
  | none, some m => .area ⟨m.value / 10000⟩
  | some h, some m =>
    if h.value - m.value / 10000 ≤ tol ∧ m.value / 10000 - h.value ≤ tol then
      .area h
    else .conflict

-- The old bug would fail this theorem on every nonzero period-only input.
theorem periodOnly (t : Rat) (h : Hectares) :
    resolve t (some h) none = .area h := by rfl

theorem legacyUnits (t : Rat) (m : SquareMetres) :
    ∃ h, resolve t none (some m) = .area h ∧ h.value * 10000 = m.value := by
  refine ⟨⟨m.value / 10000⟩, rfl, ?_⟩
  change (m.value / 10000) * 10000 = m.value
  grind

theorem missingIff (t : Rat) (p : Option Hectares) (s : Option SquareMetres) :
    resolve t p s = .missing ↔ p = none ∧ s = none := by
  cases p <;> cases s <;> simp [resolve]
  split <;> simp

theorem conflictIff (t : Rat) (h : Hectares) (m : SquareMetres) :
    resolve t (some h) (some m) = .conflict ↔
      h.value > m.value / 10000 + t ∨ m.value / 10000 > h.value + t := by
  unfold resolve
  split <;> grind

-- Whenever both are supplied and accepted, the output is the period value,
-- and conversion back to square metres agrees within the scaled tolerance.
theorem bothSound (t : Rat) (h a : Hectares) (m : SquareMetres)
    (ok : resolve t (some h) (some m) = .area a) :
    a = h ∧ a.value * 10000 - m.value ≤ 10000*t ∧
      m.value - a.value * 10000 ≤ 10000*t := by
  unfold resolve at ok
  split at ok <;> grind

#guard resolve 0 none none == .missing
#guard resolve 0 (some ⟨0⟩) none == .area ⟨0⟩
#guard resolve 0 none (some ⟨750000⟩) == .area ⟨75⟩
#guard resolve 0 (some ⟨75⟩) (some ⟨750000⟩) == .area ⟨75⟩
#guard resolve 0 (some ⟨75⟩) (some ⟨75⟩) == .conflict
theorem compatible (t : Rat) (h : Hectares) (m : SquareMetres)
    (lo : h.value - t ≤ m.value / 10000) (hi : m.value / 10000 ≤ h.value + t) :
    resolve t (some h) (some m) = .area h := by
  unfold resolve
  split <;> grind

-- Replay adapter. Each input line holds two optional nonnegative fractions
-- and the displayed union in hundredths of a hectare. Do not use the
-- comparison with a rounded cell to decide whether two inputs agree.
def parseArea (field : String) : IO (Option Rat) := do
  if field == "-" then return none
  let [s, d] := field.splitOn "/" | throw (IO.userError "Expected n/d")
  let some num := s.toNat? | throw (IO.userError "Invalid numerator")
  let some den := d.toNat? | throw (IO.userError "Invalid denominator")
  if den == 0 then throw (IO.userError "Zero denominator")
  return some ((num : Rat) / (den : Rat))

def main (args : List String) : IO Unit := do
  if args.isEmpty then throw (IO.userError "Expected input files")
  for path in args do
    let mut n := 0
    let mut mismatch := 0
    for line in (← IO.FS.lines path) do
      let [p, s, cell] := line.splitOn "\t" | throw (IO.userError "Invalid row")
      let some u := cell.toNat? | throw (IO.userError "Invalid displayed area")
      let h := (← parseArea p).map Hectares.mk
      let m := (← parseArea s).map SquareMetres.mk
      -- Experimental agreement tolerance in ha, independent of display rounding.
      let .area a := resolve (1/1000000000) h m
        | throw (IO.userError s!"Missing or conflicting area in {path}, row {n+1}")
      n := n + 1
      let diff := 100 * a.value - (u : Rat)
      if diff > 1/2 ∨ diff < -(1/2) then mismatch := mismatch + 1
    if n == 0 then throw (IO.userError "Empty input")
    IO.println s!"{path}   area mismatches {mismatch} of {n}"
