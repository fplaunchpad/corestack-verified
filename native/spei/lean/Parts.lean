import Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Divisions, the logarithm, pi and the sine. `W` is 10^36, the first unit. -/
open Finset
namespace Spei
open Vox

noncomputable def W : ℝ := 10 ^ 36
theorem W_pos : 0 < W := by unfold W; positivity
theorem one_real : ((one36 : ℤ) : ℝ) = W := by unfold one36 W; norm_num
theorem one_pos : 0 < one36 := by decide

/-! ### Divisions -/
theorem div_le (x y : ℤ) (h : 0 < y) : ((x / y : ℤ) : ℝ) ≤ (x : ℝ) / y := by
  have hy : (0 : ℝ) < y := by exact_mod_cast h
  rw [le_div_iff₀ hy]; exact_mod_cast Int.ediv_mul_le x h.ne'
theorem lt_div (x y : ℤ) (h : 0 < y) : (x : ℝ) / y < ((x / y : ℤ) : ℝ) + 1 := by
  have hy : (0 : ℝ) < y := by exact_mod_cast h
  rw [div_lt_iff₀ hy]; exact_mod_cast Int.lt_ediv_add_one_mul_self x h
theorem div_near (x y : ℤ) (h : 0 < y) : |((x / y : ℤ) : ℝ) - (x : ℝ) / y| ≤ 1 := by
  have a := div_le x y h; have b := lt_div x y h; rw [abs_le]; constructor <;> linarith

/-! ### A sum from its last term on
`tail c k` is 1 + c k (1 + c (k + 1) (1 + ...)). -/
noncomputable def part (c : ℕ → ℝ) : ℕ → ℕ → ℝ
  | _, 0 => 1
  | k, i + 1 => c k * part c (k + 1) i
noncomputable def tail (c : ℕ → ℝ) (k : ℕ) : ℝ := ∑' i, part c k i
theorem part_small (c : ℕ → ℝ) (q : ℝ) (q0 : 0 ≤ q) (h : ∀ k, |c k| ≤ q) (i : ℕ) : ∀ k, |part c k i| ≤ q ^ i := by
  induction i with
  | zero => intro k; simp [part]
  | succ i ih => intro k; rw [part, abs_mul, pow_succ']; exact mul_le_mul (h k) (ih _) (abs_nonneg _) q0
theorem part_sums (c : ℕ → ℝ) (q : ℝ) (q0 : 0 ≤ q) (q1 : q < 1) (h : ∀ k, |c k| ≤ q) (k : ℕ) : Summable (part c k) :=
  Summable.of_norm_bounded (summable_geometric_of_lt_one q0 q1) (fun i => by rw [Real.norm_eq_abs]; exact part_small c q q0 h i k)
theorem tail_step (c : ℕ → ℝ) (q : ℝ) (q0 : 0 ≤ q) (q1 : q < 1) (h : ∀ k, |c k| ≤ q) (k : ℕ) : tail c k = 1 + c k * tail c (k + 1) := by
  unfold tail; rw [(part_sums c q q0 q1 h k).tsum_eq_zero_add]; simp only [part]; rw [tsum_mul_left]
theorem tail_small (c : ℕ → ℝ) (q : ℝ) (q0 : 0 ≤ q) (q1 : q < 1) (h : ∀ k, |c k| ≤ q) (k : ℕ) : |tail c k| ≤ 1 / (1 - q) := by
  rw [← Real.norm_eq_abs, one_div]
  exact tsum_of_norm_bounded (hasSum_geometric_of_lt_one q0 q1) (fun i => by rw [Real.norm_eq_abs]; exact part_small c q q0 h i k)

/-! ### The logarithm -/
/-- 1 / j + x / (j + 2) + x^2 / (j + 4) + ... -/
noncomputable def odds (x : ℝ) (j : ℕ) : ℝ := ∑' i : ℕ, x ^ i / ((j : ℝ) + 2 * i)
theorem odds_part (x : ℝ) (h : 0 ≤ x) (j : ℕ) (hj : 0 < j) (i : ℕ) : 0 ≤ x ^ i / ((j : ℝ) + 2 * i) ∧ x ^ i / ((j : ℝ) + 2 * i) ≤ x ^ i := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  exact ⟨by positivity, div_le_self (by positivity) (by linarith)⟩
theorem odds_sums (x : ℝ) (h : 0 ≤ x) (h1 : x < 1) (j : ℕ) (hj : 0 < j) : Summable (fun i : ℕ => x ^ i / ((j : ℝ) + 2 * i)) :=
  Summable.of_nonneg_of_le (fun i => (odds_part x h j hj i).1) (fun i => (odds_part x h j hj i).2) (summable_geometric_of_lt_one h h1)
theorem odds_step (x : ℝ) (h : 0 ≤ x) (h1 : x < 1) (j : ℕ) (hj : 0 < j) : odds x j = 1 / j + x * odds x (j + 2) := by
  unfold odds; rw [(odds_sums x h h1 j hj).tsum_eq_zero_add, ← tsum_mul_left]; congr 1
  · simp
  · refine tsum_congr fun i => ?_
    push_cast; rw [pow_succ', mul_div_assoc]; congr 2; ring
theorem odds_range (x : ℝ) (h : 0 ≤ x) (h1 : x ≤ 1 / 9) (j : ℕ) (hj : 0 < j) : 0 ≤ odds x j ∧ odds x j ≤ 9 / 8 := by
  have h2 : x < 1 := by linarith
  refine ⟨tsum_nonneg fun i => (odds_part x h j hj i).1, ?_⟩
  have a : odds x j ≤ ∑' i : ℕ, x ^ i := (odds_sums x h h2 j hj).tsum_le_tsum (fun i => (odds_part x h j hj i).2) (summable_geometric_of_lt_one h h2)
  rw [tsum_geometric_of_lt_one h h2] at a
  refine a.trans ?_; rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
theorem log_odds (w : ℝ) (h : 0 ≤ w) (h1 : w < 1) : Real.log ((1 + w) / (1 - w)) = 2 * (w * odds (w ^ 2) 1) := by
  have a := (Real.hasSum_log_sub_log_of_abs_lt_one (x := w) (by rw [abs_lt]; constructor <;> linarith)).tsum_eq
  rw [Real.log_div (by linarith) (by linarith), ← a]; unfold odds; rw [← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun i => ?_
  push_cast; rw [pow_succ, pow_mul]; field_simp; ring

theorem odd_parts_zero (x j : ℤ) : odd_parts x j 0 = one36 / j := by rw [odd_parts]; simp
theorem odd_parts_succ (x j : ℤ) (n : ℕ) : odd_parts x j ((n + 1 : ℕ) : ℤ) = one36 / j + x * odd_parts x (j + 2) n / one36 := by
  rw [odd_parts, dif_neg (by push_cast; omega)]; congr 4; push_cast; ring
theorem odd_parts_near (x : ℝ) (h : 0 ≤ x) (h1 : x ≤ 1 / 9) (X : ℤ) (X0 : 0 ≤ X) (X1 : (X : ℝ) ≤ x * W) (X2 : x * W ≤ X + 2) (n : ℕ) :
    ∀ j : ℕ, 0 < j → |(odd_parts X j n : ℝ) - odds x j * W| ≤ 5 + (1 / 9) ^ n * (1 / 8) * W := by
  have hW := W_pos
  induction n with
  | zero =>
    intro j hj
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    rw [Nat.cast_zero, odd_parts_zero, odds_step x h (by linarith) j hj]
    have a := div_near one36 j (by exact_mod_cast hj); rw [one_real] at a; push_cast at a
    obtain ⟨b, c⟩ := odds_range x h h1 (j + 2) (by omega)
    have d : x * odds x (j + 2) ≤ 1 / 9 * (9 / 8) := mul_le_mul h1 c b (by norm_num)
    have e := mul_nonneg h b
    rw [abs_le] at *
    have f : (1 / j + x * odds x (j + 2)) * W = W / j + x * odds x (j + 2) * W := by ring
    have g := mul_le_mul_of_nonneg_right d hW.le
    have g' := mul_nonneg e hW.le
    rw [f, pow_zero]; constructor <;> linarith [a.1, a.2]
  | succ n ih =>
    intro j hj
    have i := ih (j + 2) (by omega); push_cast at i
    rw [odd_parts_succ, odds_step x h (by linarith) j hj]
    have a := div_near one36 j (by exact_mod_cast hj); rw [one_real] at a; push_cast at a
    have b := div_near (X * odd_parts X (j + 2) n) one36 one_pos; rw [one_real] at b; push_cast at b
    obtain ⟨c, d⟩ := odds_range x h h1 (j + 2) (by omega)
    set o := odds x (j + 2); set O : ℝ := (odd_parts X (j + 2) n : ℝ)
    have X0' : (0 : ℝ) ≤ X := by exact_mod_cast X0
    have q0 : 0 ≤ (X : ℝ) / W := div_nonneg X0' hW.le
    have q1 : (X : ℝ) / W ≤ 1 / 9 := by rw [div_le_iff₀ hW]; nlinarith
    have s : (X : ℝ) * O / W = X / W * (O - o * W) + X * o := by field_simp; ring
    have m : |(X : ℝ) / W * (O - o * W)| ≤ 1 / 9 * (5 + (1 / 9) ^ n * (1 / 8) * W) := by
      rw [abs_mul, abs_of_nonneg q0]; exact mul_le_mul q1 i (abs_nonneg _) (by norm_num)
    have t1 : (X : ℝ) * o ≤ x * W * o := mul_le_mul_of_nonneg_right X1 c
    have t2 : x * W * o ≤ X * o + 2 * o := by nlinarith
    have f : (1 / j + x * o) * W = W / j + x * W * o := by ring
    rw [f, pow_succ]; push_cast; rw [s] at b; rw [abs_le] at *
    constructor <;> nlinarith [a.1, a.2, b.1, b.2, m.1, m.2]
/-- Up to a quotient of 2. -/
theorem ln_small_near (p q : ℤ) (hq : 0 < q) (h : q ≤ p) (h2 : p ≤ 2 * q) : |(ln_small p q : ℝ) - Real.log ((p : ℝ) / q) * W| ≤ 25 := by
  have hW := W_pos
  have q' : (0 : ℝ) < q := by exact_mod_cast hq
  have h' : (q : ℝ) ≤ p := by exact_mod_cast h
  have h2' : (p : ℝ) ≤ 2 * q := by exact_mod_cast h2
  have pq : (0 : ℝ) < (p : ℝ) + q := by linarith
  set w : ℝ := ((p : ℝ) - q) / (p + q) with hw
  have w0 : 0 ≤ w := div_nonneg (by linarith) pq.le
  have w1 : w ≤ 1 / 3 := by rw [hw, div_le_iff₀ pq]; linarith
  have x1 : w ^ 2 ≤ 1 / 9 := by nlinarith
  have e : (p : ℝ) / q = (1 + w) / (1 - w) := by
    have a : 1 + w = 2 * p / (p + q) := by rw [hw]; field_simp; ring
    have b : 1 - w = 2 * q / (p + q) := by rw [hw]; field_simp; ring
    rw [a, b]; field_simp
  rw [e, log_odds w w0 (by linarith)]
  unfold ln_small ln_turned
  set v : ℤ := (p - q) * one36 / (p + q) with hv
  have v' : ((p - q) * one36 : ℤ) / ((p + q : ℤ) : ℝ) = w * W := by push_cast; rw [one_real, hw]; field_simp
  have va := div_le ((p - q) * one36) (p + q) (by omega); have vb := lt_div ((p - q) * one36) (p + q) (by omega)
  rw [v'] at va vb; rw [← hv] at va vb
  have v0 : 0 ≤ v := Int.ediv_nonneg (mul_nonneg (by omega) one_pos.le) (by omega)
  have v0' : (0 : ℝ) ≤ v := by exact_mod_cast v0
  have xa := div_le (v * v) one36 one_pos; have xb := lt_div (v * v) one36 one_pos; rw [one_real] at xa xb; push_cast at xa xb
  set X : ℤ := v * v / one36
  have X0 : 0 ≤ X := Int.ediv_nonneg (mul_self_nonneg v) one_pos.le
  have r1 : (v : ℝ) * v / W ≤ w ^ 2 * W := by rw [div_le_iff₀ hW]; nlinarith [mul_nonneg w0 hW.le]
  have r2 : w ^ 2 * W ≤ (v : ℝ) * v / W + 1 := by
    rw [← sub_le_iff_le_add, le_div_iff₀ hW]
    have : (w * W) ^ 2 ≤ (v + 1) ^ 2 := pow_le_pow_left₀ (mul_nonneg w0 hW.le) vb.le 2
    have : (v : ℝ) ≤ 1 / 3 * W := va.trans (mul_le_mul_of_nonneg_right w1 hW.le)
    have : (1 : ℝ) ≤ 1 / 3 * W := by unfold W; norm_num
    nlinarith
  have n := odd_parts_near (w ^ 2) (by positivity) x1 X X0 (xa.trans r1) (by linarith) 36 1 Nat.one_pos
  obtain ⟨o0, o1⟩ := odds_range (w ^ 2) (by positivity) x1 1 Nat.one_pos
  have n' : |(odd_parts X 1 36 : ℝ) - odds (w ^ 2) 1 * W| ≤ 11 := by
    push_cast at n; refine n.trans ?_; unfold W; norm_num
  set o := odds (w ^ 2) 1; set O : ℤ := odd_parts X 1 36
  have z := div_near (2 * (v * O)) one36 one_pos; rw [one_real] at z; push_cast at z
  have s : 2 * ((v : ℝ) * O) / W = 2 * (v / W) * (O - o * W) + 2 * v * o := by field_simp; ring
  have u0 : 0 ≤ 2 * ((v : ℝ) / W) := by positivity
  have u1 : 2 * ((v : ℝ) / W) ≤ 1 := by have : (v : ℝ) / W ≤ 1 / 3 := by { rw [div_le_iff₀ hW]; nlinarith }
                                        linarith
  have m : |2 * ((v : ℝ) / W) * (O - o * W)| ≤ 1 * 11 := by rw [abs_mul, abs_of_nonneg u0]; exact mul_le_mul u1 n' (abs_nonneg _) (by norm_num)
  have t1 : (v : ℝ) * o ≤ w * W * o := mul_le_mul_of_nonneg_right va o0
  have t2 : w * W * o ≤ v * o + o := by nlinarith
  rw [s] at z; rw [abs_le] at *
  constructor <;> nlinarith [z.1, z.2, m.1, m.2]
theorem ln_two_near : |(ln_two : ℝ) - Real.log 2 * W| ≤ 40 := by
  have a := ln_small_near 2 1 (by norm_num) (by norm_num) (by norm_num)
  have b : ∀ x : ℤ, x = (ln_small 2 1) → |(ln_two : ℝ) - x| ≤ 15 := by
    intro x h
    have : x = 693147180559945309417232121458176566 := by
      rw [h]; unfold ln_small ln_turned; simp [odd_parts, one36]
    rw [this]; unfold ln_two; norm_num
  have b := b _ rfl
  have c : ((2 : ℤ) : ℝ) / ((1 : ℤ) : ℝ) = 2 := by norm_num
  rw [c] at a; rw [abs_le] at *; constructor <;> linarith [a.1, a.2, b.1, b.2]
end Spei
