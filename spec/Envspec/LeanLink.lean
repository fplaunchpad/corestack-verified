import Envspec.VoxLeanRunoff
import Envspec.VoxLink

/-! # The runoff stage with the day's runoff from Lean

`DayRunoff.scs` is the function that is compiled into the program. It is proved to be
`Whole.scsInt`, so the printed equation rounded down. `VoxLeanRunoff.lean` is written from
the Vox specification that uses it. For all input that the program accepts, its series are
those of the specification in `native/runoff`, so everything proved about those holds here. -/

namespace Envspec.LeanLink
open Envspec.Int63 Envspec.Vox

/-- The compiled function is the exact definition, rounded down. No bound is needed. -/
theorem scs_whole (p s : Nat) : ((_root_.scs p s : Nat) : Int) = Whole.scsInt p s := by
  unfold _root_.scs Whole.scsInt
  by_cases h : 5 * p ≤ s
  · rw [if_pos h, if_pos (by omega)]; rfl
  · rw [if_neg h, if_neg (by omega)]
    have e : ((5 * p - s : Nat) : Int) = 5 * p - s := by omega
    push_cast; rw [e]

theorem scs_floor (p s : Nat) : ((_root_.scs p s : Nat) : Int) = (Envspec.Runoff.scs p s).floor := by
  rw [scs_whole, Whole.scsInt_floor _ _ (by omega) (by omega)]; rfl

theorem scs_eq (p s : Int) (hp : 0 ≤ p ∧ p ≤ 2000000) (hs : 0 ≤ s ∧ s ≤ 10000000) :
    LeanRunoff.scs p s = Vox.Runoff.scs p s := by
  rw [VoxLink.scs_eq p s hp hs]; unfold LeanRunoff.scs
  rw [if_pos (by omega)]
  have := scs_whole p.toNat s.toNat
  rw [show ((p.toNat : Nat) : Int) = p by omega, show ((s.toNat : Nat) : Int) = s by omega] at this
  exact this

/-! The definitions that do not use the day's runoff are the same text. -/

theorem at_same : LeanRunoff.at = Vox.Runoff.at := rfl
theorem held_same : LeanRunoff.held = Vox.Runoff.held := rfl
theorem part_same : LeanRunoff.part_at = Vox.Runoff.part_at := rfl
theorem five_same : LeanRunoff.five = Vox.Runoff.five := rfl
theorem gaps_same : LeanRunoff.gaps = Vox.Runoff.gaps := rfl

theorem times_same (x y : Int) : LeanRunoff.times x y = Vox.Runoff.times x y := by
  fun_induction Vox.Runoff.times x y with
  | case1 _ h ih => unfold LeanRunoff.times; rw [if_pos h, ih]
  | case2 _ h => unfold LeanRunoff.times; rw [if_neg h]

theorem over_same (n m : Int) : LeanRunoff.over n m = Vox.Runoff.over n m := by
  fun_induction Vox.Runoff.over n m with
  | case1 _ h ih => unfold LeanRunoff.over; rw [if_pos h, ih]
  | case2 _ h => unfold LeanRunoff.over; rw [if_neg h]

theorem area_same (a : Array Int) (n : Int) : LeanRunoff.area a n = Vox.Runoff.area a n := by
  fun_induction Vox.Runoff.area a n with
  | case1 _ h ih => unfold LeanRunoff.area; rw [if_pos h, ih, part_same]
  | case2 _ h => unfold LeanRunoff.area; rw [if_neg h]

theorem retained_same (dry average wet p5 : Int) :
    LeanRunoff.retained dry average wet (LeanRunoff.wetness p5) =
      Vox.Runoff.retained dry average wet (Vox.Runoff.wetness p5) := by
  unfold LeanRunoff.wetness Vox.Runoff.wetness; split
  · rfl
  · split <;> rfl

theorem unit_day_eq (rain : Array Int) (dry average wet d : Int)
    (h1 : 0 ≤ dry ∧ dry ≤ 10000000) (h2 : 0 ≤ average ∧ average ≤ 10000000)
    (h3 : 0 ≤ wet ∧ wet ≤ 10000000) :
    LeanRunoff.unit_day rain dry average wet d = Vox.Runoff.unit_day rain dry average wet d := by
  unfold LeanRunoff.unit_day Vox.Runoff.unit_day
  rw [at_same, gaps_same, five_same, retained_same]
  split
  · rfl
  · have := VoxLink.at_cases rain d
    refine scs_eq _ _ (by omega) ?_
    rw [VoxLink.retained_eq]; unfold VoxLink.chosen; split <;> (try split) <;> assumption

theorem unit_days_eq (rain : Array Int) (dry average wet d : Int)
    (h1 : 0 ≤ dry ∧ dry ≤ 10000000) (h2 : 0 ≤ average ∧ average ≤ 10000000)
    (h3 : 0 ≤ wet ∧ wet ≤ 10000000) :
    LeanRunoff.unit_days rain dry average wet d = Vox.Runoff.unit_days rain dry average wet d := by
  fun_induction Vox.Runoff.unit_days rain dry average wet d <;>
    (unfold LeanRunoff.unit_days; simp_all [unit_day_eq])

theorem volume_eq (s a : Array Int) (p n : Int) (hp : 0 ≤ p ∧ p ≤ 2000000) :
    LeanRunoff.volume s a p n = Vox.Runoff.volume s a p n := by
  fun_induction Vox.Runoff.volume s a p n with
  | case1 n h ih =>
    unfold LeanRunoff.volume
    rw [if_pos h, ih, held_same, part_same, times_same, scs_eq _ _ hp (VoxLink.held_range s _)]
  | case2 n h => unfold LeanRunoff.volume; rw [if_neg h]

theorem depth_eq (s a : Array Int) (p : Int) (hp : 0 ≤ p ∧ p ≤ 2000000) :
    LeanRunoff.depth s a p = Vox.Runoff.depth s a p := by
  unfold LeanRunoff.depth Vox.Runoff.depth
  rw [area_same, volume_eq s a p _ hp, over_same]

theorem watershed_day_eq (rain dry average wet a : Array Int) (d : Int) :
    LeanRunoff.watershed_day rain dry average wet a d =
      Vox.Runoff.watershed_day rain dry average wet a d := by
  unfold LeanRunoff.watershed_day Vox.Runoff.watershed_day
  rw [at_same, gaps_same, five_same]
  split
  · rfl
  · have := VoxLink.at_cases rain d
    have e := fun s => depth_eq s a (Vox.Runoff.at rain d) (by omega)
    unfold LeanRunoff.wetness Vox.Runoff.wetness
    by_cases c : Vox.Runoff.five rain d ≤ 35000
    · simp only [if_pos c]; exact e dry
    · by_cases g : Vox.Runoff.five rain d ≤ 52500
      · simp only [if_neg c, if_pos g]; exact e average
      · simp only [if_neg c, if_neg g]; exact e wet

/-- No condition: numbers out of range count as missing rain, no area or the largest retention. -/
theorem watershed_days_eq (rain dry average wet a : Array Int) (d : Int) :
    LeanRunoff.watershed_days rain dry average wet a d =
      Vox.Runoff.watershed_days rain dry average wet a d := by
  fun_induction Vox.Runoff.watershed_days rain dry average wet a d <;>
    (unfold LeanRunoff.watershed_days; simp_all [watershed_day_eq])

/-! ## What the types of `runoff_entry.ml` also use -/

theorem between_same (l : Array Int) (low high n : Int) :
    LeanRunoff.between l low high n = Vox.Runoff.between l low high n := by
  fun_induction Vox.Runoff.between l low high n with
  | case1 n h j v ih => unfold LeanRunoff.between; rw [if_pos h]; dsimp only; rw [ih]
  | case2 n h => unfold LeanRunoff.between; rw [if_neg h]

theorem known_same : LeanRunoff.known = Vox.Runoff.known := rfl
theorem entry_same : LeanRunoff.entry = Vox.Runoff.entry := rfl

end Envspec.LeanLink

#print axioms Envspec.LeanLink.scs_floor
#print axioms Envspec.LeanLink.unit_days_eq
#print axioms Envspec.LeanLink.watershed_days_eq
#print axioms Envspec.LeanLink.between_same
