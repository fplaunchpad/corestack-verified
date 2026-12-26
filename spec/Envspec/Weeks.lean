import Envspec.Calendar
import Envspec.Drought

/-! # Standard weeks and the windows of a drought season

The 52 standard meteorological weeks of the India Meteorological Department, as
CoRE Stack's local drought code documents them. Week 1 starts on 1 January.
Every week has 7 days, except that week 9 also takes 29 February and week 52
also takes 31 December. Weeks are numbered from 1. -/

namespace Envspec.Weeks

/-- Length of the week with index `i`, which is week `i + 1`. -/
def lengthAt (y : Int) (i : Nat) : Nat :=
  if i = 8 then 7 + leapDay y else if i = 51 then 8 else 7

/-- First day of week `w`. Week 53 stands for the next 1 January. -/
def weekStart (y : Int) (w : Nat) : Int := blockStart (newYear y) (lengthAt y) (w-1)

def weekDays (y : Int) (w : Nat) : List Int := daysFrom (weekStart y w) (weekStart y (w+1))

/-- The week of a day of year `y`. -/
def weekOf (y : Int) (d : Int) : Nat := blockOf (newYear y) (lengthAt y) 51 d + 1

/-- The four weeks from week `s`, from the first day to the last. -/
def windowDays (y : Int) (s : Nat) : List Int := daysFrom (weekStart y s) (weekStart y (s+4))

theorem blockDays_eq (y : Int) (i : Nat) : blockDays (newYear y) (lengthAt y) i = weekDays y (i+1) := rfl

/-! ## The weeks of a year -/

/-- Weeks up to 9 count from 1 January, later ones from 5 March. -/
theorem weekStart_eq (y : Int) (w : Nat) (h : 1 ≤ w) (k : w ≤ 52) :
    weekStart y w = if w ≤ 9 then newYear y + 7*((w : Int)-1) else date y 3 5 + 7*((w : Int)-10) := by
  have a : ∀ i, i ≤ 8 → blockStart (newYear y) (lengthAt y) i = newYear y + 7*(i : Int) := by
    intro i hi
    induction i with
    | zero => simp [blockStart]
    | succ i ih =>
      rw [blockStart, ih (by omega), lengthAt, if_neg (by omega), if_neg (by omega)]; omega
  have b : ∀ i, blockStart (newYear y) (lengthAt y) (9+0) = newYear y + 63 + leapDay y →
      9 + i ≤ 51 → blockStart (newYear y) (lengthAt y) (9+i) = newYear y + 63 + leapDay y + 7*(i : Int) := by
    intro i h0 hi
    induction i with
    | zero => simpa using h0
    | succ i ih =>
      rw [← Nat.add_assoc, blockStart, ih (by omega), lengthAt, if_neg (by omega), if_neg (by omega)]
      omega
  have nine : blockStart (newYear y) (lengthAt y) (9+0) = newYear y + 63 + leapDay y := by
    show blockStart _ _ 8 + (lengthAt y 8 : Int) = _
    rw [a 8 (by omega)]; simp only [lengthAt, if_true]; omega
  have m : date y 3 5 = newYear y + 63 + leapDay y := by
    simp only [date, monthStart, blockStart, monthLength]; omega
  split
  · rw [weekStart, a _ (by omega)]; omega
  · have e : w - 1 = 9 + (w-10) := by omega
    rw [weekStart, e, b _ nine (by omega), m]; omega

/-- The weeks end with the year. -/
theorem weeks_end (y : Int) : weekStart y 53 = newYear (y+1) := by
  have h := weekStart_eq y 52 (by omega) (by omega)
  have m : date y 3 5 = newYear y + 63 + leapDay y := by
    simp only [date, monthStart, blockStart, monthLength]; omega
  have s : weekStart y 53 = weekStart y 52 + 8 := rfl
  rw [s, h, newYear_succ, if_neg (by omega), m, yearLength]; omega

/-- The 52 weeks, one after the other, are the days of the year, each once and
    in order. -/
theorem weeks_cover_year (y : Int) :
    (List.range 52).flatMap (fun i => weekDays y (i+1)) = daysFrom (newYear y) (newYear (y+1)) := by
  have h := blocks_flatten (newYear y) (lengthAt y) 0 52
  simp only [Nat.zero_add, blockDays_eq] at h
  rw [h, ← weeks_end]; rfl

/-- A day of the year is in week `w` exactly when `weekOf` says so. -/
theorem mem_weekDays_iff (y d : Int) (w : Nat) (h : 1 ≤ w) (k : w ≤ 52)
    (a : newYear y ≤ d) (b : d < newYear (y+1)) : d ∈ weekDays y w ↔ weekOf y d = w := by
  have e : weekDays y w = blockDays (newYear y) (lengthAt y) (w-1) := by
    rw [blockDays_eq, Nat.sub_add_cancel h]
  rw [← weeks_end] at b
  rw [e, mem_blockDays_iff _ _ 51 (w-1) d a b (by omega), weekOf]; omega

theorem length_weekDays (y : Int) (w : Nat) (h : 1 ≤ w) :
    (weekDays y w).length = if w = 9 then 7 + leapDay y else if w = 52 then 8 else 7 := by
  have e := blockDays_eq y (w-1)
  rw [Nat.sub_add_cancel h] at e
  rw [← e, length_blockDays, lengthAt]
  simp only [show (w - 1 = 8) = (w = 9) from propext (by omega), show (w - 1 = 51) = (w = 52) from propext (by omega)]

/-- From week 10 on a week starts on the same calendar date in every year. -/
theorem same_dates (y z : Int) (w : Nat) (h : 10 ≤ w) (k : w ≤ 52) :
    weekStart y w - date y 3 1 = weekStart z w - date z 3 1 := by
  rw [weekStart_eq y w (by omega) k, weekStart_eq z w (by omega) k, if_neg (by omega), if_neg (by omega)]
  simp only [date]; omega

/-! ## Windows of four weeks -/

/-- A window's days are the days of its four weeks, one after the other. -/
theorem windowDays_eq (y : Int) (s : Nat) (h : 1 ≤ s) :
    windowDays y s = weekDays y s ++ weekDays y (s+1) ++ weekDays y (s+2) ++ weekDays y (s+3) := by
  obtain ⟨i, rfl⟩ : ∃ i, s = i+1 := ⟨s-1, by omega⟩
  have := blocks_flatten (newYear y) (lengthAt y) i 4
  rw [show List.range 4 = [0, 1, 2, 3] from rfl] at this
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, blockDays_eq] at this
  simp only [List.append_assoc]
  exact this.symm

/-- A window has 28 days, and 29 when it holds 29 February or 31 December. -/
theorem length_windowDays (y : Int) (s : Nat) (h : 1 ≤ s) (k : s ≤ 49) :
    (windowDays y s).length =
      28 + (if 6 ≤ s ∧ s ≤ 9 then leapDay y else 0) + (if s = 49 then 1 else 0) := by
  rw [windowDays_eq y s h]
  simp only [List.length_append]
  rw [length_weekDays y s h, length_weekDays y (s+1) (by omega), length_weekDays y (s+2) (by omega),
    length_weekDays y (s+3) (by omega)]
  repeat' split
  all_goals omega

/-! ## The season -/

def firstWeek : Nat := 19
def lastWeek : Nat := 43

/-- The weeks of the season, from the week of the onset or week 19 if that is later. -/
def inSeason (onset w : Nat) : Prop := onset ≤ w ∧ firstWeek ≤ w ∧ w ≤ lastWeek

instance (onset w : Nat) : Decidable (inSeason onset w) := by unfold inSeason; infer_instance

def seasonWeeks (onset : Nat) : List Nat := (List.range 53).filter fun w => inSeason onset w

/-- Start weeks of the windows whose four weeks are all in the season. -/
def windowStarts (onset : Nat) : List Nat :=
  (List.range 53).filter fun s => (List.range 4).all fun i => inSeason onset (s+i)

/-- Start weeks of the season's windows that contain week `w`. -/
def windowsOf (onset w : Nat) : List Nat :=
  (windowStarts onset).filter fun s => decide ((w : Int) ∈ Drought.fourWeeks.days s)

theorem mem_windowStarts (onset s : Nat) :
    s ∈ windowStarts onset ↔ onset ≤ s ∧ 19 ≤ s ∧ s ≤ 40 := by
  simp only [windowStarts, List.mem_filter, List.mem_range, List.all_eq_true, decide_eq_true_eq]
  simp only [inSeason, firstWeek, lastWeek]
  constructor
  · rintro ⟨_, h⟩; have a := h 0 (by omega); have b := h 3 (by omega); omega
  · intro h; refine ⟨by omega, ?_⟩; intro i hi; omega

/-- A window counts for a week exactly when it starts at most three weeks
    before it, not before the onset or week 19, and not after week 40. -/
theorem mem_windowsOf (onset w s : Nat) :
    s ∈ windowsOf onset w ↔ (s ≤ w ∧ w ≤ s + 3) ∧ onset ≤ s ∧ 19 ≤ s ∧ s ≤ 40 := by
  simp only [windowsOf, List.mem_filter, mem_windowStarts, decide_eq_true_eq, Window.mem_days,
    Drought.fourWeeks]
  omega

/-- Every week of a season with an onset by week 40 is in some window. -/
theorem season_week_covered (onset w : Nat) (h : onset ≤ 40) (k : inSeason onset w) :
    ∃ s, s ∈ windowsOf onset w := by
  simp only [inSeason, firstWeek, lastWeek] at k
  exact ⟨min w 40, by rw [mem_windowsOf]; omega⟩

/-- How many windows judge each week when the onset is in weeks 19 to 40: up to
    four, fewer in the first three weeks and in weeks 41 to 43. -/
theorem windows_per_week : ∀ o : Fin 41, ∀ w : Fin 44, 19 ≤ o.val → o.val ≤ w.val →
    (windowsOf o w).length = min w.val 40 + 1 - max o.val (w.val - 3) := by
  decide +kernel

/-- With an onset after week 40 the season has weeks but no window. -/
theorem late_onset_has_no_window (onset s : Nat) (h : 40 < onset) : s ∉ windowStarts onset := by
  rw [mem_windowStarts]; omega

/-- Every window of the season has 28 days in every year. -/
theorem season_window_28 (y : Int) (onset s : Nat) (h : s ∈ windowStarts onset) :
    (windowDays y s).length = 28 := by
  rw [mem_windowStarts] at h
  rw [length_windowDays y s (by omega) (by omega), if_neg (by omega), if_neg (by omega)]

/-- The label of the drought rules for a week looks at the season's windows. -/
theorem label_windows (w s : Nat) :
    ((s : Int) ∈ Drought.containing.days w ∧ 19 ≤ (s : Int) ∧ (s : Int) ≤ 40) ↔ s ∈ windowsOf 0 w := by
  rw [mem_windowsOf, Window.mem_days]; simp only [Drought.containing]; omega

/-! ## Weeks counted from the onset, as CoRE Stack's Earth Engine code does -/

/-- First day of week `k` counted from the onset day, from 0. -/
def rollingStart (onset : Int) (k : Nat) : Int := onset + 7*k

/-- From 5 March to 24 December, weeks counted from the onset match the standard weeks only
    when the onset is itself the first day of a standard week. -/
theorem rolling_matches (y onset : Int) (k w v : Nat) (h : 10 ≤ w) (hw : w ≤ 52)
    (hv : 10 ≤ v) (hv' : v ≤ 52) (e : rollingStart onset k = weekStart y w) :
    (onset - weekStart y v) % 7 = 0 := by
  rw [weekStart_eq y w (by omega) hw, if_neg (by omega)] at e
  rw [weekStart_eq y v (by omega) hv', if_neg (by omega)]
  simp only [rollingStart] at e; omega

/-- When windows start every 7 days up to a last date `stop`, the last one of 28
    days ends 21 to 27 days after it. -/
theorem last_window_overruns (onset stop : Int) (k : Nat) (h : rollingStart onset k ≤ stop)
    (l : stop < rollingStart onset (k+1)) :
    21 ≤ rollingStart onset k + 27 - stop ∧ rollingStart onset k + 27 - stop ≤ 27 := by
  simp only [rollingStart] at *; omega

/-- Year days `a` to `a + 28` with both ends are 29 days. -/
theorem closed_28_is_29 (a : Nat) : (Window.days ⟨a, a + 28⟩ 0).length = 29 := length_closed a 28

end Envspec.Weeks

#print axioms Envspec.Weeks.weekStart_eq
#print axioms Envspec.Weeks.weeks_cover_year
#print axioms Envspec.Weeks.mem_weekDays_iff
#print axioms Envspec.Weeks.windowDays_eq
#print axioms Envspec.Weeks.length_windowDays
#print axioms Envspec.Weeks.same_dates
#print axioms Envspec.Weeks.mem_windowsOf
#print axioms Envspec.Weeks.windows_per_week
#print axioms Envspec.Weeks.season_window_28
#print axioms Envspec.Weeks.label_windows
#print axioms Envspec.Weeks.rolling_matches
