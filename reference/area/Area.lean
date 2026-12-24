import Std

-- All quantities are in hundredths of a hectare. The exact areas are
-- rational. Each displayed component may round upwards by half a unit,
-- and the displayed union may round down by half a unit.
def inconsistent (a b c u : Nat) : Bool := decide (a + b + c > u + 2)

theorem noFalseAlarm (a b c u : Nat) (s d t ever : Rat)
    (hs : (a : Rat) ≤ s + 1/2) (hd : (b : Rat) ≤ d + 1/2)
    (ht : (c : Rat) ≤ t + 1/2) (hu : ever ≤ (u : Rat) + 1/2)
    (covered : s + d + t ≤ ever) : inconsistent a b c u = false := by
  have bound : (a : Rat) + (b : Rat) + (c : Rat) ≤ (u : Rat) + 2 := by grind
  have integral : a + b + c ≤ u + 2 := by
    exact_mod_cast bound
  simp [inconsistent, Nat.not_lt.mpr integral]

-- Zeroes are consistent even if an upstream writer lost the observations.
#guard !inconsistent 0 0 0 0
#guard !inconsistent 100 101 101 300
#guard inconsistent 101 101 101 300

def main (args : List String) : IO Unit := do
  if args.isEmpty then throw (IO.userError "Expected TSV files")
  for path in args do
    let mut n := 0
    let mut failures := 0
    let mut seen : Std.HashSet String := {}
    let mut bad : Std.HashSet String := {}
    for line in (← IO.FS.lines path) do
      let [uid, _year, sa, sb, sc, su] := line.splitOn "\t"
        | throw (IO.userError "Invalid row")
      let [some a, some b, some c, some u] := [sa,sb,sc,su].map String.toNat?
        | throw (IO.userError "Expected natural numbers")
      n := n + 1
      seen := seen.insert uid
      if inconsistent a b c u then
        bad := bad.insert uid
        failures := failures + 1
    IO.println s!"{path}   flagged {bad.size} of {seen.size} watersheds, {failures} of {n} annual rows"
