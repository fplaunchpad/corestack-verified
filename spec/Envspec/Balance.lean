import Envspec.Calendar

/-! # Water balance of a watershed

The change of storage in a period is rain less runoff less evapotranspiration,
and the storage is the sum of all changes since the start.

The whole-number definitions are those of `native/balance/balance_spec.ml`,
where -1 stands for a missing value. They are proved to be the definitions with
exact numbers and explicit missing values. The two texts have to be kept equal
by hand.

A period lasts a given number of days, and the last one ends with the series. No
day is left out: a year of 365 days has 26 fortnights and one period of a day. -/

namespace Envspec.Balance

/-! ## The definition -/

/-- What is known of a period. Rain and runoff are given for each day. -/
def change (rain runoff : Series) (et : Reading) (days : List Int) : Reading := do
  return (← total (days.map rain)) - (← total (days.map runoff)) - (← et)

/-- The storage after each of the periods, from the changes and the storage before. It
    is missing from the first missing change on. -/
def storage (start : Reading) : List Reading → List Reading
  | [] => []
  | c :: cs =>
    let now := do return (← start) + (← c)
    now :: storage now cs

/-! ## Periods -/

/-- Start of period `p`: a multiple of the length, or the end of the series. -/
def startOf (n len p : Nat) : Nat := min (p * len) n

/-- The days of period `p`. -/
def days (n len p : Nat) : List Int := daysFrom (startOf n len p) (startOf n len (p+1))

/-- How many periods hold `n` days. -/
def periods (n len : Nat) : Nat := (n + len - 1) / len

theorem startOf_mono (n len p : Nat) : startOf n len p ≤ startOf n len (p+1) := by
  unfold startOf; rw [Nat.succ_mul]; omega

theorem days_upto (n len k : Nat) :
    (List.range k).flatMap (days n len) = daysFrom 0 (startOf n len k) := by
  induction k with
  | zero =>
    have : (daysFrom 0 (startOf n len 0)).length = 0 := by
      rw [length_daysFrom]; simp [startOf]
    simp [List.length_eq_zero_iff.mp this]
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, ih, List.flatMap_singleton, days]
    exact daysFrom_append (by omega) (by exact_mod_cast startOf_mono n len k)

theorem startOf_periods (n len : Nat) (h : 0 < len) : startOf n len (periods n len) = n := by
  unfold startOf periods
  have a := Nat.div_add_mod (n + len - 1) len
  have b := Nat.mod_lt (n + len - 1) h
  rw [Nat.mul_comm] at a
  omega

/-- The periods, one after the other, are the days of the series, each once and
    in order. -/
theorem periods_cover (n len : Nat) (h : 0 < len) :
    (List.range (periods n len)).flatMap (days n len) = daysFrom 0 n := by
  rw [days_upto, startOf_periods n len h]

/-- A year has 26 fortnights and one or two days. -/
theorem fortnights :
    periods 365 14 = 27 ∧ periods 366 14 = 27 ∧
      (days 365 14 26).length = 1 ∧ (days 366 14 26).length = 2 := by decide

/-! ## Whole numbers -/

def plus (a b : Int) : Int := if a < 0 ∨ b < 0 then -1 else a + b

/-- The `k` days from day `a` on. -/
def totalOf (s : Int → Int) (a : Int) : Nat → Int
  | 0 => 0
  | k+1 => plus (totalOf s a k) (s (a + k))

/-- The depth in millimetres that a number of micrometres stands for. -/
def depth (x : Int) : Reading := if x < 0 then none else some (x / 1000)

theorem total_snoc (xs : List Reading) (x : Reading) :
    total (xs ++ [x]) = do return (← total xs) + (← x) := by
  induction xs with
  | nil => cases x <;> simp [total] <;> grind
  | cons y ys ih =>
    rw [List.cons_append, total, ih, total]
    cases y <;> cases total ys <;> cases x <;> simp <;> grind

theorem depth_plus (a b : Int) : depth (plus a b) = do return (← depth a) + (← depth b) := by
  unfold depth plus
  by_cases h : a < 0
  · simp [h]
  by_cases k : b < 0
  · simp [h, k]
  have : ¬ (a + b < 0) := by omega
  simp [h, k, this]; grind

/-- The whole-number sum of days is the sum of their readings. -/
theorem totalOf_eq (s : Int → Int) (a : Int) (k : Nat) :
    depth (totalOf s a k) =
      total ((List.range k).map fun i : Nat => depth (s (a + (i : Int)))) := by
  induction k with
  | zero => simp [totalOf, depth, total]; decide +kernel
  | succ k ih =>
    rw [totalOf, depth_plus, ih, List.range_succ, List.map_append, List.map_singleton, total_snoc]

/-- The sum of a period's days, as `balance_spec.ml` forms it. -/
theorem period_total (s : Int → Int) (a b : Nat) (h : a ≤ b) :
    depth (totalOf s a (b - a)) = total ((daysFrom a b).map fun d => depth (s d)) := by
  rw [totalOf_eq]
  have e : ((b : Int) - (a : Int)).toNat = b - a := by omega
  simp only [daysFrom, Window.days, Window.length_halfOpen, e, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp, Window.halfOpen]
  congr 2
  omega

/-- The change of a period: known when all three parts are. -/
def changeOf (r q e : Int) : Reading :=
  if 0 ≤ r ∧ 0 ≤ q ∧ 0 ≤ e then some ((r - q - e : Int) / 1000) else none

theorem changeOf_eq (r q e : Int) :
    changeOf r q e = do return (← depth r) - (← depth q) - (← depth e) := by
  unfold changeOf depth
  by_cases a : r < 0
  · have : ¬ (0 ≤ r) := by omega
    simp [a, this]
  by_cases b : q < 0
  · have : ¬ (0 ≤ q) := by omega
    simp [a, b, this]
  by_cases c : e < 0
  · have : ¬ (0 ≤ e) := by omega
    simp [a, b, c, this]
  have p : 0 ≤ r ∧ 0 ≤ q ∧ 0 ≤ e := by omega
  simp [a, b, c, p]; grind

/-- The change of period `p` is the one of the definition. -/
theorem change_eq (rain runoff : Int → Int) (e : Int) (n len p : Nat) :
    changeOf (totalOf rain (startOf n len p) (startOf n len (p+1) - startOf n len p))
        (totalOf runoff (startOf n len p) (startOf n len (p+1) - startOf n len p)) e =
      change (fun d => depth (rain d)) (fun d => depth (runoff d)) (depth e) (days n len p) := by
  rw [changeOf_eq, period_total _ _ _ (startOf_mono n len p),
    period_total _ _ _ (startOf_mono n len p)]
  rfl

/-! ## Storage -/

/-- A storage in micrometres with the flag that says whether it is known. -/
def stored (ok : Bool) (w : Int) : Reading := if ok then some (w / 1000) else none

/-- One step of the storage in `balance_spec.ml` is one step of `storage`. -/
theorem stored_step (ok : Bool) (w r q e : Int) :
    stored (ok && decide (0 ≤ r ∧ 0 ≤ q ∧ 0 ≤ e)) (w + (r - q - e)) =
      do return (← stored ok w) + (← changeOf r q e) := by
  unfold stored changeOf
  cases ok <;> by_cases h : 0 ≤ r ∧ 0 ≤ q ∧ 0 ≤ e <;> simp [h]
  grind

/-- After a missing change, or without a known start, no storage is known. -/
theorem storage_none (cs : List Reading) : ∀ x ∈ storage none cs, x = none := by
  induction cs with
  | nil => simp [storage]
  | cons c cs ih => simpa [storage] using ih

theorem storage_append (start : Reading) (xs ys : List Reading) :
    storage start (xs ++ ys) =
      storage start xs ++ storage (do return (← start) + (← total xs)) ys := by
  induction xs generalizing start with
  | nil =>
    have : (do return (← start) + (← total []) : Reading) = start := by
      cases start <;> simp [total] <;> grind
    rw [this]; rfl
  | cons x xs ih =>
    simp only [List.cons_append, storage, ih, total]
    congr 3
    cases start <;> cases x <;> cases total xs <;> simp <;> grind

/-- The storage after any period is the storage at the start with the changes up to
    that period added, and it is missing when one of them is. -/
theorem storage_at (start : Reading) (xs ys : List Reading) (c : Reading) :
    (storage start (xs ++ c :: ys))[xs.length]? =
      some (do return (← start) + (← total (xs ++ [c]))) := by
  have l : ∀ (s : Reading) (zs : List Reading), (storage s zs).length = zs.length := by
    intro s zs
    induction zs generalizing s with
    | nil => rfl
    | cons z zs ih => simp [storage, ih]
  rw [storage_append, List.getElem?_append_right (by rw [l]; omega), l, Nat.sub_self, total_snoc]
  simp only [storage, List.getElem?_cons_zero, Option.some.injEq]
  cases start <;> cases total xs <;> cases c <;> simp <;> grind

end Envspec.Balance

#print axioms Envspec.Balance.periods_cover
#print axioms Envspec.Balance.change_eq
#print axioms Envspec.Balance.storage_at
#print axioms Envspec.Balance.storage_none
