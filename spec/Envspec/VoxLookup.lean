import Envspec.Slices.Trees
import Envspec.Slices.Grass
import Envspec.Slices.Shrub
import Envspec.Slices.Bare
import Envspec.Slices.Crops
import Envspec.Slices.Built
import Envspec.VoxLink

/-! # The lookup of a retention

The lookup of `spec.ml`, which the shipped code is proved to compute, finds the row of
its cover, soil and slope. It refuses no known cover, soil and slope. -/

namespace Envspec.VoxLink
open Envspec.Int63 Envspec.Vox.Runoff Envspec.Curve Envspec.Table

/-- Codes of the program. -/
def coverCode : Cover → Int
  | .trees => 0 | .grass => 1 | .shrub => 2 | .bare => 3 | .crops => 4 | .built => 5
  | .flooded => 6 | .water => 7
def soilCode : Soil → Int | .A => 0 | .B => 1 | .C => 2 | .D => 3

/-- The bin of a slope in ten thousandths. -/
def binOf (slope : Int) : Nat := if 5000 ≤ slope then 100 else (slope / 50).toNat

theorem binOf_most (slope : Int) : binOf slope ≤ 100 := by unfold binOf; split <;> omega

/-- A bin has the slopes from 0.005 times its number to the next. -/
theorem binOf_slopes (slope : Int) (h : 0 ≤ slope) (h' : slope < 5000) :
    50 * (binOf slope : Int) ≤ slope ∧ slope < 50 * (binOf slope : Int) + 50 := by
  unfold binOf; rw [if_neg (by omega)]; omega

theorem flat_get (f : Nat → List Int) (h : ∀ b, (f b).length = 3) (n b c : Nat) (hb : b < n)
    (hc : c < 3) : ((List.range n).flatMap f)[3*b+c]? = (f b)[c]? := by
  have len : ∀ n, ((List.range n).flatMap f).length = 3 * n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp [h]; omega
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    by_cases e : b < n
    · rw [List.getElem?_append_left (by rw [len]; omega)]; exact ih e
    · have : b = n := by omega
      subst this
      rw [List.getElem?_append_right (by rw [len]; omega), len,
        show 3 * b + c - 3 * b = c by omega]
      simp

theorem slice_get (i m : Nat) (h : m < 303) :
    (slice i)[m]? = Vox.RunoffTable.ground.toList[303*i+m]? := by
  unfold slice; rw [List.getElem?_take_of_lt h, List.getElem?_drop]

theorem table_get (k : Cover) (g : Soil) (i b c : Nat) (hs : slice i = ofSoil k g) (hb : b ≤ 100)
    (hc : c < 3) : Vox.RunoffTable.ground.toList[303*i+(3*b+c)]? = (cells (row k g b))[c]? := by
  rw [← slice_get i _ (by omega), hs]
  exact flat_get (fun b => cells (row k g b)) (fun _ => rfl) 101 b c (by omega) hc

theorem read_table (n : Nat) (v : Int) (h : Vox.RunoffTable.ground.toList[n]? = some v) :
    Vox.Runoff.read Vox.RunoffTable.ground 0 10000000 (-1) n = v := by
  have hn : n < 7272 := by
    have := (List.getElem?_eq_some_iff.mp h).1; rwa [Array.length_toList, table_size] at this
  have r := List.all_eq_true.mp table_range v (List.mem_of_getElem? h)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at r
  have e : Int63.get Vox.RunoffTable.ground n = v := by
    unfold Int63.get
    rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, Int.toNat_natCast, h]; rfl
  unfold Vox.Runoff.read
  rw [length_eq _ (by rw [table_size]; omega), table_size, if_pos (by omega)]
  dsimp only; rw [e, if_pos r]

theorem bin_eq (slope : Int) (h : 0 ≤ slope) : Vox.Runoff.bin slope = binOf slope := by
  unfold Vox.Runoff.bin binOf; split
  · rfl
  · rename_i a
    rw [Int.tdiv_eq_ediv_of_nonneg h, wrap_id _ (by omega)]; omega

theorem land_eq (w : Bool) (k : Cover) (g : Soil) (i j : Nat) (hi : i < 6) (hj : j < 4)
    (hk : coverCode k = i) (hg : soilCode g = j) (hs : slice (4*i+j) = ofSoil k g)
    (nw : ¬ (k = .water ∨ k = .flooded)) (slope : Int) (h : 0 ≤ slope) :
    let e := Vox.Runoff.entry Vox.RunoffTable.ground w (coverCode k) (soilCode g) slope
    let r := Table.entry w k g (binOf slope)
    e 0 = r.dry ∧ e 1 = r.average ∧ e 2 = r.wet := by
  intro e r
  have b := binOf_most slope
  have hr : r = row k g (binOf slope) := by simp only [r]; unfold Table.entry; rw [if_neg (by simp [nw])]
  have one : ∀ c : Nat, c < 3 → ∀ v, (cells (row k g (binOf slope)))[c]? = some v → e c = v := by
    intro c hc v hv
    simp only [e]; unfold Vox.Runoff.entry place
    rw [if_neg (by omega), bin_eq slope h, hk, hg]
    have p : wrap (wrap (3 * wrap (wrap (101 * wrap (wrap (4 * (i:Int)) + j)) + (binOf slope : Int))) + c) =
        ((303*(4*i+j)+(3*binOf slope+c) : Nat) : Int) := by
      rw [wrap_id (4 * (i:Int)) (by omega), wrap_id (4 * (i:Int) + j) (by omega),
        wrap_id (101 * (4 * (i:Int) + j)) (by omega), wrap_id (101 * (4 * (i:Int) + j) + _) (by omega),
        wrap_id (3 * (101 * (4 * (i:Int) + j) + _)) (by omega), wrap_id _ (by omega)]
      omega
    rw [p]; exact read_table _ _ (by rw [table_get k g _ _ c hs b hc]; exact hv)
  rw [hr]; exact ⟨one 0 (by omega) _ rfl, one 1 (by omega) _ rfl, one 2 (by omega) _ rfl⟩

/-- **The lookup.** For every cover, soil and slope the program reads the row of the
    table for that cover, that soil and the bin of that slope. -/
theorem lookup_eq (w : Bool) (k : Cover) (g : Soil) (slope : Int) (h : 0 ≤ slope) :
    let e := Vox.Runoff.entry Vox.RunoffTable.ground w (coverCode k) (soilCode g) slope
    let r := Table.entry w k g (binOf slope)
    e 0 = r.dry ∧ e 1 = r.average ∧ e 2 = r.wet := by
  have wet : ∀ k, k = .water ∨ k = .flooded → coverCode k ≥ 6 →
      let e := Vox.Runoff.entry Vox.RunoffTable.ground w (coverCode k) (soilCode g) slope
      let r := Table.entry w k g (binOf slope)
      e 0 = r.dry ∧ e 1 = r.average ∧ e 2 = r.wet := by
    intro k hk c
    have z := water_holds_nothing k hk g (binOf slope)
    dsimp only; unfold Vox.Runoff.entry Table.entry; simp only [if_pos c]
    cases w <;> simp [hk, z]
  cases k
  case water => exact wet _ (by simp) (by decide)
  case flooded => exact wet _ (by simp) (by decide)
  case trees =>
    cases g
    · exact land_eq w _ _ 0 0 (by omega) (by omega) rfl rfl treesA (by simp) slope h
    · exact land_eq w _ _ 0 1 (by omega) (by omega) rfl rfl treesB (by simp) slope h
    · exact land_eq w _ _ 0 2 (by omega) (by omega) rfl rfl treesC (by simp) slope h
    · exact land_eq w _ _ 0 3 (by omega) (by omega) rfl rfl treesD (by simp) slope h
  case grass =>
    cases g
    · exact land_eq w _ _ 1 0 (by omega) (by omega) rfl rfl grassA (by simp) slope h
    · exact land_eq w _ _ 1 1 (by omega) (by omega) rfl rfl grassB (by simp) slope h
    · exact land_eq w _ _ 1 2 (by omega) (by omega) rfl rfl grassC (by simp) slope h
    · exact land_eq w _ _ 1 3 (by omega) (by omega) rfl rfl grassD (by simp) slope h
  case shrub =>
    cases g
    · exact land_eq w _ _ 2 0 (by omega) (by omega) rfl rfl shrubA (by simp) slope h
    · exact land_eq w _ _ 2 1 (by omega) (by omega) rfl rfl shrubB (by simp) slope h
    · exact land_eq w _ _ 2 2 (by omega) (by omega) rfl rfl shrubC (by simp) slope h
    · exact land_eq w _ _ 2 3 (by omega) (by omega) rfl rfl shrubD (by simp) slope h
  case bare =>
    cases g
    · exact land_eq w _ _ 3 0 (by omega) (by omega) rfl rfl bareA (by simp) slope h
    · exact land_eq w _ _ 3 1 (by omega) (by omega) rfl rfl bareB (by simp) slope h
    · exact land_eq w _ _ 3 2 (by omega) (by omega) rfl rfl bareC (by simp) slope h
    · exact land_eq w _ _ 3 3 (by omega) (by omega) rfl rfl bareD (by simp) slope h
  case crops =>
    cases g
    · exact land_eq w _ _ 4 0 (by omega) (by omega) rfl rfl cropsA (by simp) slope h
    · exact land_eq w _ _ 4 1 (by omega) (by omega) rfl rfl cropsB (by simp) slope h
    · exact land_eq w _ _ 4 2 (by omega) (by omega) rfl rfl cropsC (by simp) slope h
    · exact land_eq w _ _ 4 3 (by omega) (by omega) rfl rfl cropsD (by simp) slope h
  case built =>
    cases g
    · exact land_eq w _ _ 5 0 (by omega) (by omega) rfl rfl builtA (by simp) slope h
    · exact land_eq w _ _ 5 1 (by omega) (by omega) rfl rfl builtB (by simp) slope h
    · exact land_eq w _ _ 5 2 (by omega) (by omega) rfl rfl builtC (by simp) slope h
    · exact land_eq w _ _ 5 3 (by omega) (by omega) rfl rfl builtD (by simp) slope h

/-- The condition under which the lookup gives a result holds for every cover, soil and
    slope, so none is refused. -/
theorem lookup_accepts (w : Bool) (k : Cover) (g : Soil) (slope : Int) (h : 0 ≤ slope) :
    let e := Vox.Runoff.entry Vox.RunoffTable.ground w (coverCode k) (soilCode g) slope
    known (coverCode k) (soilCode g) slope = true ∧ 0 ≤ e 2 ∧ e 2 ≤ e 1 ∧ e 1 ≤ e 0 := by
  intro e
  have l := lookup_eq w k g slope h
  dsimp only at l; simp only [e]; rw [l.1, l.2.1, l.2.2]
  constructor
  · unfold known; cases k <;> cases g <;> simp [coverCode, soilCode, h]
  · unfold Table.entry; split
    · decide
    · have := row_order k g (binOf slope); omega

end Envspec.VoxLink

#print axioms Envspec.VoxLink.lookup_eq
#print axioms Envspec.VoxLink.lookup_accepts
