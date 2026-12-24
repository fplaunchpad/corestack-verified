/-! # Missing values

A reading is `some x` or `none`. Every aggregation says what it does with
`none`. Turning a missing reading into zero is an explicit operation. -/

namespace Envspec

abbrev Reading := Option Rat

/-- The sum of the readings, missing as soon as one of them is. -/
def total : List Reading → Reading
  | [] => some 0
  | x :: xs => do return (← x) + (← total xs)

/-- The sum with every missing reading counted as zero. -/
def totalZeroFilled : List Reading → Rat
  | [] => 0
  | x :: xs => x.getD 0 + totalZeroFilled xs

/-- The mean of the readings that are present, with how many there were.
    Missing when there are none. -/
def meanPresent (xs : List Reading) : Option (Rat × Nat) :=
  let n := (xs.filter Option.isSome).length
  if n = 0 then none else some (totalZeroFilled xs / n, n)

theorem total_isSome (xs : List Reading) :
    (total xs).isSome ↔ ∀ x ∈ xs, x.isSome := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    cases x <;> cases h : total xs <;> simp_all [total]

/-- Zero filling changes nothing when every reading is present. -/
theorem total_eq_zeroFilled (xs : List Reading) (t : Rat) (h : total xs = some t) :
    totalZeroFilled xs = t := by
  induction xs generalizing t with
  | nil => simpa [total, totalZeroFilled] using h
  | cons x xs ih =>
    cases x with
    | none => simp [total] at h
    | some a =>
      cases k : total xs with
      | none => simp [total, k] at h
      | some b =>
        simp [total, k] at h
        simp [totalZeroFilled, ih b k, h]

/-- `ys` fills the gaps of `xs` and keeps every reading that is present. -/
inductive Completes : List Rat → List Reading → Prop
  | nil : Completes [] []
  | present (a : Rat) {ys xs} : Completes ys xs → Completes (a :: ys) (some a :: xs)
  | gap (a : Rat) {ys xs} : 0 ≤ a → Completes ys xs → Completes (a :: ys) (none :: xs)

/-- For quantities that cannot be negative, the zero filled sum is a lower
    bound on the true one, whatever the missing readings were. -/
theorem zeroFilled_le {ys : List Rat} {xs : List Reading} (h : Completes ys xs) :
    totalZeroFilled xs ≤ ys.sum := by
  induction h with
  | nil => simp [totalZeroFilled]
  | present a _ ih => simp only [totalZeroFilled, Option.getD_some, List.sum_cons]; grind
  | gap a ha _ ih => simp only [totalZeroFilled, Option.getD_none, List.sum_cons]; grind

/-- After zero filling, a gap and a true zero look the same. -/
theorem zeroFilled_hides_gaps :
    totalZeroFilled [none] = totalZeroFilled [some 0] ∧ total [none] ≠ total [some 0] := by
  decide +kernel

end Envspec
