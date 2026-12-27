import Envspec.Int63

/-! Written by `native/lean/vox2lean.py` from arith.ml, day.ml, spec.ml. Do not edit. -/

namespace Envspec.Vox.Runoff
open Envspec.Int63

def times (x : Int) (y : Int) : Int :=
  (if (0 < y) then (wrap ((times x (wrap (y - 1))) + x)) else 0)
termination_by ((let y := y; (if (0 < y) then y else 0))).toNat
decreasing_by all_goals (simp only [wrap, length] at *; (repeat' split) <;> omega)

def over (n : Int) (m : Int) : Int :=
  (if ((0 < m) ∧ (m ≤ n)) then (wrap (1 + (over (wrap (n - m)) m))) else 0)
termination_by ((let n := n; (let m := m; (if ((0 < m) ∧ (m ≤ n)) then n else 0)))).toNat
decreasing_by all_goals (simp only [wrap, length] at *; (repeat' split) <;> omega)

def scs (p : Int) (s : Int) : Int :=
  (if ((wrap (5 * p)) ≤ s) then 0 else (over (times (wrap ((wrap (5 * p)) - s)) (wrap ((wrap (5 * p)) - s))) (wrap (5 * (wrap ((wrap (5 * p)) + (wrap (4 * s))))))))

def between (l : Array Int) (low : Int) (high : Int) (n : Int) : Bool :=
  (if ((0 < n) ∧ (n ≤ (length l))) then (let j := (wrap (n - 1)); (let v := (get l j); (decide ((low ≤ v) ∧ ((v ≤ high) ∧ ((between l low high (wrap (n - 1))) = true)))))) else true)
termination_by ((let n := n; (if (0 < n) then n else 0))).toNat
decreasing_by all_goals (simp only [wrap, length] at *; (repeat' split) <;> omega)

def read (l : Array Int) (low : Int) (high : Int) (other : Int) (i : Int) : Int :=
  (if ((0 ≤ i) ∧ (i < (length l))) then (let j := i; (let v := (get l j); (if ((low ≤ v) ∧ (v ≤ high)) then v else other))) else other)

def «at» (rain : Array Int) (d : Int) : Int :=
  (read rain 0 2000000 (-1) d)

def amount (r : Int) : Int :=
  (if (r < 0) then 0 else r)

def gap (r : Int) : Int :=
  (if (r < 0) then 1 else 0)

def five (rain : Array Int) (d : Int) : Int :=
  (wrap ((wrap ((wrap ((wrap ((amount («at» rain (wrap (d - 5)))) + (amount («at» rain (wrap (d - 4)))))) + (amount («at» rain (wrap (d - 3)))))) + (amount («at» rain (wrap (d - 2)))))) + (amount («at» rain (wrap (d - 1))))))

def gaps (rain : Array Int) (d : Int) : Int :=
  (wrap ((wrap ((wrap ((wrap ((gap («at» rain (wrap (d - 5)))) + (gap («at» rain (wrap (d - 4)))))) + (gap («at» rain (wrap (d - 3)))))) + (gap («at» rain (wrap (d - 2)))))) + (gap («at» rain (wrap (d - 1))))))

inductive Wetness | dry | average | wet
deriving DecidableEq, Repr

def wetness (p5 : Int) : Wetness :=
  (if (p5 ≤ 35000) then Wetness.dry else (if (p5 ≤ 52500) then Wetness.average else Wetness.wet))

def retained (dry : Int) (average : Int) (wet : Int) (w : Wetness) : Int :=
  (match w with | .dry => dry | .average => average | .wet => wet)

def unit_day (rain : Array Int) (dry : Int) (average : Int) (wet : Int) (d : Int) : Int :=
  (if (((«at» rain d) < 0) ∨ ((gaps rain d) > 0)) then (-1) else (scs («at» rain d) (retained dry average wet (wetness (five rain d)))))

def held (s : Array Int) (i : Int) : Int :=
  (read s 0 10000000 10000000 i)

def part_at (a : Array Int) (i : Int) : Int :=
  (read a 0 2000000000000 0 i)

def area (a : Array Int) (n : Int) : Int :=
  (if (0 < n) then (wrap ((area a (wrap (n - 1))) + (part_at a (wrap (n - 1))))) else 0)
termination_by ((let n := n; (if (0 < n) then n else 0))).toNat
decreasing_by all_goals (simp only [wrap, length] at *; (repeat' split) <;> omega)

def volume (s : Array Int) (a : Array Int) (p : Int) (n : Int) : Int :=
  (if (0 < n) then (wrap ((volume s a p (wrap (n - 1))) + (times (scs p (held s (wrap (n - 1)))) (part_at a (wrap (n - 1)))))) else 0)
termination_by ((let n := n; (if (0 < n) then n else 0))).toNat
decreasing_by all_goals (simp only [wrap, length] at *; (repeat' split) <;> omega)

def depth (s : Array Int) (a : Array Int) (p : Int) : Int :=
  (if ((area a (length a)) ≤ 0) then (-1) else (over (volume s a p (length a)) (area a (length a))))

def depth_when (dry : Array Int) (average : Array Int) (wet : Array Int) (a : Array Int) (p : Int) (w : Wetness) : Int :=
  (match w with | .dry => (depth dry a p) | .average => (depth average a p) | .wet => (depth wet a p))

def watershed_day (rain : Array Int) (dry : Array Int) (average : Array Int) (wet : Array Int) (a : Array Int) (d : Int) : Int :=
  (if (((«at» rain d) < 0) ∨ ((gaps rain d) > 0)) then (-1) else (depth_when dry average wet a («at» rain d) (wetness (five rain d))))

def unit_days (rain : Array Int) (dry : Int) (average : Int) (wet : Int) (d : Int) : List Int :=
  (if ((0 ≤ d) ∧ (d < (length rain))) then ((unit_day rain dry average wet d) :: (unit_days rain dry average wet (wrap (d + 1)))) else [])
termination_by ((let d := d; (if ((0 ≤ d) ∧ (d < (length rain))) then ((length rain) - d) else 0))).toNat
decreasing_by all_goals (simp only [wrap, length] at *; (repeat' split) <;> omega)

def watershed_days (rain : Array Int) (dry : Array Int) (average : Array Int) (wet : Array Int) (a : Array Int) (d : Int) : List Int :=
  (if ((0 ≤ d) ∧ (d < (length rain))) then ((watershed_day rain dry average wet a d) :: (watershed_days rain dry average wet a (wrap (d + 1)))) else [])
termination_by ((let d := d; (if ((0 ≤ d) ∧ (d < (length rain))) then ((length rain) - d) else 0))).toNat
decreasing_by all_goals (simp only [wrap, length] at *; (repeat' split) <;> omega)

def known (cover : Int) (soil : Int) (slope : Int) : Bool :=
  (decide ((0 ≤ cover) ∧ ((cover ≤ 7) ∧ ((0 ≤ soil) ∧ ((soil ≤ 3) ∧ (0 ≤ slope))))))

def bin (slope : Int) : Int :=
  (if (slope ≥ 5000) then 100 else (wrap (Int.tdiv slope 50)))

def place (cover : Int) (soil : Int) (bin : Int) : Int :=
  (wrap (3 * (wrap ((wrap (101 * (wrap ((wrap (4 * cover)) + soil)))) + bin))))

def entry (table : Array Int) (water_runs_off : Bool) (cover : Int) (soil : Int) (slope : Int) (column : Int) : Int :=
  (if (cover ≥ 6) then (if (water_runs_off = true) then 0 else 10000000) else (read table 0 10000000 (-1) (wrap ((place cover soil (bin slope)) + column))))

end Envspec.Vox.Runoff
