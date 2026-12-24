import Envspec.Missing

/-! # Days and windows

Days are integers. A window is given by offsets from the current day, both
ends included, so `previous 5` and `throughToday 5` are different values. -/

namespace Envspec

structure Window where
  first : Int
  last : Int
deriving DecidableEq, Repr

namespace Window

/-- The `n` days before the current day. -/
def previous (n : Nat) : Window := ⟨-n, -1⟩

/-- The `n` days that end with the current day. -/
def throughToday (n : Nat) : Window := ⟨1 - n, 0⟩

/-- Offsets from `start` up to and excluding `stop`, as date filters take them. -/
def halfOpen (start stop : Int) : Window := ⟨start, stop - 1⟩

def length (w : Window) : Nat := (w.last + 1 - w.first).toNat

def days (w : Window) (d : Int) : List Int :=
  (List.range w.length).map fun i : Nat => d + w.first + (i : Int)

theorem mem_days (w : Window) (d x : Int) :
    x ∈ w.days d ↔ d + w.first ≤ x ∧ x ≤ d + w.last := by
  simp only [days, length, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, h, rfl⟩; omega
  · intro h; exact ⟨(x - d - w.first).toNat, by omega, by omega⟩

theorem length_days (w : Window) (d : Int) : (w.days d).length = w.length := by simp [days]

theorem length_previous (n : Nat) : (previous n).length = n := by simp only [previous, length]; omega

theorem length_halfOpen (a b : Int) : (halfOpen a b).length = (b - a).toNat := by
  simp only [halfOpen, length]; congr 1; omega

/-- Two nonempty windows that pick the same days are the same window. -/
theorem eq_of_same_days (v w : Window) (hv : v.first ≤ v.last) (hw : w.first ≤ w.last)
    (h : ∀ x, x ∈ v.days 0 ↔ x ∈ w.days 0) : v = w := by
  simp only [mem_days] at h
  have a := h v.first; have b := h v.last; have c := h w.first; have e := h w.last
  cases v; cases w; simp only [Window.mk.injEq] at *; omega

/-- A window of earlier days never reads the current day or a later one. -/
theorem previous_lt (n : Nat) (d x : Int) (h : x ∈ (previous n).days d) : x < d := by
  rw [mem_days] at h; simp only [previous] at h; omega

end Window

/-- One reading a day. -/
abbrev Series := Int → Reading

/-- One series from two records: `old` before day `start`, `new` from it on. -/
def joined (start : Int) (old new : Series) : Series := fun x => if x < start then old x else new x

/-- The sum over a window, missing when any of its days is. -/
def windowTotal (w : Window) (s : Series) (d : Int) : Reading := total ((w.days d).map s)

theorem windowTotal_isSome (w : Window) (s : Series) (d : Int) :
    (windowTotal w s d).isSome ↔ ∀ x, d + w.first ≤ x → x ≤ d + w.last → (s x).isSome := by
  simp only [windowTotal, total_isSome, List.mem_map, Window.mem_days]
  constructor
  · intro h x a b; exact h _ ⟨x, ⟨a, b⟩, rfl⟩
  · rintro h _ ⟨x, ⟨a, b⟩, rfl⟩; exact h x a b

/-- The window sum depends only on the days in the window. -/
theorem windowTotal_congr (w : Window) (s t : Series) (d : Int)
    (h : ∀ x ∈ w.days d, s x = t x) : windowTotal w s d = windowTotal w t d := by
  unfold windowTotal; rw [List.map_congr_left h]

/-! ## Running totals -/

/-- The sum of `n` days from day `a`, all present. -/
def sumFrom (r : Int → Rat) (a : Int) : Nat → Rat
  | 0 => 0
  | n+1 => r a + sumFrom r (a+1) n

theorem sumFrom_last (r : Int → Rat) (a : Int) (n : Nat) :
    sumFrom r a (n+1) = sumFrom r a n + r (a+n) := by
  induction n generalizing a with
  | zero => simp [sumFrom]; grind
  | succ n ih =>
    rw [sumFrom, ih (a+1), sumFrom]
    have : a + 1 + (n : Int) = a + ((n+1 : Nat) : Int) := by omega
    rw [this]; grind

/-- Dropping the oldest day and adding the next one moves the window by a day.
    This holds for exact numbers. Rounded addition does not satisfy it. -/
theorem slide (r : Int → Rat) (a : Int) (n : Nat) :
    sumFrom r a n - r a + r (a+n) = sumFrom r (a+1) n := by
  have h := sumFrom_last r a n
  rw [sumFrom] at h; grind

theorem sumFrom_nonneg (r : Int → Rat) (hr : ∀ d, 0 ≤ r d) (a : Int) (n : Nat) :
    0 ≤ sumFrom r a n := by
  induction n generalizing a with
  | zero => simp [sumFrom]
  | succ n ih => have := ih (a+1); have := hr a; rw [sumFrom]; grind

theorem total_range (r : Int → Rat) (a : Int) (n : Nat) :
    total ((List.range n).map fun i : Nat => some (r (a + (i : Int)))) = some (sumFrom r a n) := by
  induction n generalizing a with
  | zero => simp [total, sumFrom]
  | succ n ih =>
    have e : (fun i : Nat => some (r (a + ((i+1 : Nat) : Int)))) =
        fun i : Nat => some (r (a + 1 + (i : Int))) := by
      funext i; congr 2; omega
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    change total (some (r (a + ((0 : Nat) : Int))) :: (List.range n).map
      (fun i : Nat => some (r (a + ((i+1 : Nat) : Int))))) = _
    rw [e]; simp [total, ih (a+1), sumFrom]

theorem windowTotal_present (w : Window) (r : Int → Rat) (d : Int) :
    windowTotal w (fun x => some (r x)) d = some (sumFrom r (d + w.first) w.length) := by
  simp only [windowTotal, Window.days, List.map_map]
  exact total_range r (d + w.first) w.length

/-! ## July to June years -/

/-- The year in which the July to June year containing this month starts. -/
def hydrologicalYear (year : Int) (month : Nat) : Int := if 7 ≤ month then year else year - 1

end Envspec
