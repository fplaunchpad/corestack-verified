import Envspec.Time

/-! # Years, months and other divisions of time

A division is a row of blocks, one after the other, given by the first day and
the length of each block. Months divide a year, and so do weeks. Days are
integers: day 1 is 1 January of year 1 in the Gregorian calendar. -/

namespace Envspec

/-- The days from `a` up to and excluding `b`. -/
def daysFrom (a b : Int) : List Int := (Window.halfOpen a b).days 0

theorem mem_daysFrom (a b x : Int) : x ∈ daysFrom a b ↔ a ≤ x ∧ x < b := by
  rw [daysFrom, Window.mem_days]; simp only [Window.halfOpen]; omega

theorem length_daysFrom (a b : Int) : (daysFrom a b).length = (b - a).toNat := by
  rw [daysFrom, Window.length_days, Window.length_halfOpen]

/-- The days from `a` to `b` with both ends are one more than `b - a`. -/
theorem length_closed (a n : Nat) : (Window.days ⟨a, a + n⟩ 0).length = n + 1 := by
  rw [Window.length_days]; simp only [Window.length]; omega

theorem daysFrom_append {a b c : Int} (h : a ≤ b) (k : b ≤ c) :
    daysFrom a b ++ daysFrom b c = daysFrom a c := by
  have e : (c - a).toNat = (b - a).toNat + (c - b).toNat := by omega
  simp only [daysFrom, Window.days, Window.length_halfOpen, e, List.range_add, List.map_append,
    List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Window.halfOpen, Function.comp]; omega

/-! ## Blocks -/

/-- First day of block `n`, counting blocks from 0. -/
def blockStart (first : Int) (len : Nat → Nat) : Nat → Int
  | 0 => first
  | n+1 => blockStart first len n + len n

def blockDays (first : Int) (len : Nat → Nat) (n : Nat) : List Int :=
  daysFrom (blockStart first len n) (blockStart first len (n+1))

/-- The last of the blocks `0` to `n` that starts on or before the day. -/
def blockOf (first : Int) (len : Nat → Nat) : Nat → Int → Nat
  | 0, _ => 0
  | n+1, d => if blockStart first len (n+1) ≤ d then n+1 else blockOf first len n d

theorem blockStart_mono (a : Int) (len : Nat → Nat) {m n : Nat} (h : m ≤ n) :
    blockStart a len m ≤ blockStart a len n := by
  induction h with
  | refl => exact Int.le_refl _
  | step _ ih => rw [blockStart]; omega

theorem length_blockDays (a : Int) (len : Nat → Nat) (n : Nat) :
    (blockDays a len n).length = len n := by
  rw [blockDays, length_daysFrom, blockStart]; omega

/-- The days of `k` blocks, one after the other, are the days from the start of
    the first to the end of the last, each once and in order. -/
theorem blocks_flatten (a : Int) (len : Nat → Nat) (m k : Nat) :
    (List.range k).flatMap (fun i => blockDays a len (m+i)) =
      daysFrom (blockStart a len m) (blockStart a len (m+k)) := by
  induction k with
  | zero =>
    have : (daysFrom (blockStart a len m) (blockStart a len m)).length = 0 := by
      rw [length_daysFrom]; omega
    simp [List.length_eq_zero_iff.mp this]
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, ih, List.flatMap_singleton, blockDays]
    exact daysFrom_append (blockStart_mono a len (by omega)) (blockStart_mono a len (by omega))

theorem blockOf_le (a : Int) (len : Nat → Nat) (n : Nat) (d : Int) : blockOf a len n d ≤ n := by
  induction n with
  | zero => simp [blockOf]
  | succ n ih => rw [blockOf]; split <;> omega

/-- `blockOf` finds the block that holds the day, and no other block holds it. -/
theorem mem_blockDays_iff (a : Int) (len : Nat → Nat) (n m : Nat) (d : Int)
    (h : a ≤ d) (k : d < blockStart a len (n+1)) (hm : m ≤ n) :
    d ∈ blockDays a len m ↔ blockOf a len n d = m := by
  rw [blockDays, mem_daysFrom]
  induction n with
  | zero =>
    have : m = 0 := by omega
    subst this; simp only [blockOf, iff_true]; exact ⟨h, k⟩
  | succ n ih =>
    rw [blockOf]
    split
    · rename_i s
      constructor
      · rintro ⟨_, r⟩
        rcases Nat.lt_or_ge m (n+1) with l | l
        · have := blockStart_mono a len (show m+1 ≤ n+1 from l); omega
        · omega
      · rintro rfl; exact ⟨s, k⟩
    · rename_i s
      rcases Nat.lt_or_ge m (n+1) with l | l
      · exact ih (by omega) (by omega)
      · have e : m = n+1 := by omega
        subst e
        have := blockOf_le a len n d
        constructor
        · rintro ⟨p, _⟩; exact absurd p s
        · intro q; omega

/-! ## Years and months -/

def isLeap (y : Int) : Bool := y % 4 = 0 && (y % 100 ≠ 0 || y % 400 = 0)

def leapDay (y : Int) : Nat := if isLeap y then 1 else 0

def yearLength (y : Int) : Nat := 365 + leapDay y

/-- 1 January of the year. -/
def newYear (y : Int) : Int := 365*(y-1) + (y-1)/4 - (y-1)/100 + (y-1)/400 + 1

/-- Years follow each other without gap or overlap. -/
theorem newYear_succ (y : Int) : newYear (y+1) = newYear y + yearLength y := by
  simp only [newYear, yearLength, leapDay, isLeap, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  split <;> omega

/-- Length of a month, January being month 0. -/
def monthLength (y : Int) (m : Nat) : Nat :=
  match m with
  | 1 => 28 + leapDay y
  | 3 | 5 | 8 | 10 => 30
  | _ => 31

def monthStart (y : Int) (m : Nat) : Int := blockStart (newYear y) (monthLength y) m

/-- The day of a calendar date, months and days counting from 1. -/
def date (y : Int) (month day : Nat) : Int := monthStart y (month-1) + day - 1

/-- The twelve months fill the year. -/
theorem months_fill_year (y : Int) : monthStart y 12 = newYear (y+1) := by
  rw [newYear_succ]; simp only [monthStart, blockStart, monthLength, yearLength]; omega

/-- Year day of a day of year `y`, from 1. -/
def dayOfYear (y : Int) (d : Int) : Int := d - newYear y + 1

/-- After February a calendar date has a year day one higher in a leap year. -/
theorem dayOfYear_shift (y z : Int) (hy : isLeap y = true) (hz : isLeap z = false) (month day : Nat)
    (h : 3 ≤ month) (k : month ≤ 12) :
    dayOfYear y (date y month day) = dayOfYear z (date z month day) + 1 := by
  have : month = 3 ∨ month = 4 ∨ month = 5 ∨ month = 6 ∨ month = 7 ∨ month = 8 ∨ month = 9 ∨
    month = 10 ∨ month = 11 ∨ month = 12 := by omega
  rcases this with e | e | e | e | e | e | e | e | e | e <;> subst e <;>
    simp [dayOfYear, date, monthStart, blockStart, monthLength, leapDay, hy, hz] <;> omega

end Envspec

#print axioms Envspec.blocks_flatten
#print axioms Envspec.mem_blockDays_iff
#print axioms Envspec.newYear_succ
#print axioms Envspec.months_fill_year
#print axioms Envspec.dayOfYear_shift
