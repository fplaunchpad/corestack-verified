import Parts

/-! The logarithm of any fraction, pi, and the sine. -/
open Finset
namespace Spei
open Vox

/-! ### The logarithm of a fraction -/
theorem ln_up_zero (p q : ℤ) : ln_up p q 0 = ln_small p q := by rw [ln_up]; simp
theorem ln_up_succ (p q : ℤ) (n : ℕ) : ln_up p q ((n + 1 : ℕ) : ℤ) = if p < 2 * q then ln_small p q else ln_two + ln_up p (2 * q) n := by
  rw [ln_up, dif_neg (by push_cast; omega)]; congr 3; push_cast; ring
theorem ln_up_near (n : ℕ) : ∀ p q : ℤ, 0 < q → q ≤ p → p < 2 ^ (n + 1) * q → |(ln_up p q n : ℝ) - Real.log ((p : ℝ) / q) * W| ≤ 25 + 40 * n := by
  induction n with
  | zero => intro p q hq h h2; rw [Nat.cast_zero, ln_up_zero, Nat.cast_zero]; rw [zero_add, pow_one] at h2; have := ln_small_near p q hq h h2.le; linarith
  | succ n ih =>
    intro p q hq h h2; rw [ln_up_succ]; have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n; push_cast
    split_ifs with s
    · have := ln_small_near p q hq h s.le; linarith
    · have i := ih p (2 * q) (by omega) (by omega) (by rw [pow_succ] at h2; linarith)
      have q' : (0 : ℝ) < q := by exact_mod_cast hq
      have p' : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
      have e : Real.log ((p : ℝ) / q) = Real.log 2 + Real.log ((p : ℝ) / ((2 * q : ℤ) : ℝ)) := by
        rw [← Real.log_mul (by norm_num) (by push_cast; positivity)]; congr 1; push_cast; field_simp
      have t := ln_two_near
      rw [e]; push_cast at *; rw [abs_le] at *; constructor <;> linarith [i.1, i.2, t.1, t.2]
/-- The distance that is allowed for one logarithm. -/
theorem ln_of_near (p q : ℤ) (hp : 0 < p) (hq : 0 < q) (h : p < 2 ^ 161 * q) (h2 : q < 2 ^ 161 * p) :
    |(ln_of p q : ℝ) - Real.log ((p : ℝ) / q) * W| ≤ 6425 := by
  unfold ln_of; split_ifs with s
  · have := ln_up_near 160 p q hq s h; push_cast at this; linarith
  · have := ln_up_near 160 q p hp (by omega) h2; push_cast at this
    have e : Real.log ((p : ℝ) / q) = - Real.log ((q : ℝ) / p) := by rw [← Real.log_inv, inv_div]
    rw [e]; push_cast; rw [abs_le] at *; constructor <;> linarith [this.1, this.2]

/-! ### pi -/
noncomputable def arcs (x : ℝ) (n : ℕ) : ℝ := ∑ i ∈ range n, (-1) ^ i * x ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)
theorem arcs_near (x : ℝ) (h : 0 ≤ x) (h1 : x ≤ 1 / 2) (n : ℕ) : |Real.arctan x - arcs x n| ≤ 2 * x ^ (2 * n + 1) := by
  have s := Real.hasSum_arctan (x := x) (by rw [Real.norm_eq_abs, abs_of_nonneg h]; linarith)
  have e := s.summable.sum_add_tsum_nat_add n
  rw [s.tsum_eq] at e
  have d : Real.arctan x - arcs x n = ∑' i : ℕ, (-1) ^ (i + n) * x ^ (2 * (i + n) + 1) / ((2 * (i + n) + 1 : ℕ) : ℝ) := by unfold arcs; linarith
  have x2 : x ^ 2 ≤ 1 / 2 := by nlinarith
  have x2' : 0 ≤ x ^ 2 := by positivity
  have g := (hasSum_geometric_of_lt_one x2' (by linarith)).mul_left (x ^ (2 * n + 1))
  rw [d, ← Real.norm_eq_abs]
  refine (tsum_of_norm_bounded g fun i => ?_).trans ?_
  · rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by positivity : 0 ≤ x ^ (2 * (i + n) + 1)), Nat.abs_cast]
    have : x ^ (2 * (i + n) + 1) = x ^ (2 * n + 1) * (x ^ 2) ^ i := by rw [← pow_mul, ← pow_add]; congr 1; ring
    rw [← this]; exact div_le_self (by positivity) (by exact_mod_cast Nat.le_add_left 1 _)
  · rw [mul_comm]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
theorem pi_near : (314159265358979323846264338327950288419716939937510582097494459229 / 10 ^ 65 : ℝ) < Real.pi ∧
    Real.pi < (314159265358979323846264338327950288419716939937510582097494459232 / 10 ^ 65 : ℝ) := by
  have m := Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  have a := arcs_near (5 : ℝ)⁻¹ (by norm_num) (by norm_num) 48
  have b := arcs_near (239 : ℝ)⁻¹ (by norm_num) (by norm_num) 15
  have p : (314159265358979323846264338327950288419716939937510582097494459229 / 10 ^ 65 : ℝ) <
      4 * (4 * arcs (5 : ℝ)⁻¹ 48 - arcs (239 : ℝ)⁻¹ 15) - 40 * (2 * (5 : ℝ)⁻¹ ^ (2 * 48 + 1)) - 40 * (2 * (239 : ℝ)⁻¹ ^ (2 * 15 + 1)) := by
    unfold arcs; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have q : 4 * (4 * arcs (5 : ℝ)⁻¹ 48 - arcs (239 : ℝ)⁻¹ 15) + 40 * (2 * (5 : ℝ)⁻¹ ^ (2 * 48 + 1)) + 40 * (2 * (239 : ℝ)⁻¹ ^ (2 * 15 + 1)) <
      (314159265358979323846264338327950288419716939937510582097494459232 / 10 ^ 65 : ℝ) := by
    unfold arcs; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  rw [abs_le] at a b
  have a0 : (0 : ℝ) ≤ (5 : ℝ)⁻¹ ^ (2 * 48 + 1) := by positivity
  have b0 : (0 : ℝ) ≤ (239 : ℝ)⁻¹ ^ (2 * 15 + 1) := by positivity
  constructor <;> linarith [a.1, a.2, b.1, b.2]
theorem pi_square_near : (pi_square : ℝ) ≤ Real.pi ^ 2 * W ∧ Real.pi ^ 2 * W ≤ pi_square + 1 := by
  obtain ⟨a, b⟩ := pi_near
  have c := pow_le_pow_left₀ (by norm_num) a.le 2; have d := pow_le_pow_left₀ Real.pi_pos.le b.le 2
  have c' := mul_le_mul_of_nonneg_right c W_pos.le; have d' := mul_le_mul_of_nonneg_right d W_pos.le
  refine ⟨le_trans ?_ c', d'.trans ?_⟩ <;> · unfold pi_square W; norm_num

/-! ### The sine -/
/-- What stands before the bracket in step k. -/
noncomputable def turn (x : ℝ) (k : ℕ) : ℝ := -(x / ((2 * k) * (2 * k + 1)))
theorem turn_le (x : ℝ) (h : 0 ≤ x) (h1 : x ≤ 3) (k : ℕ) : |turn x k| ≤ 1 / 2 := by
  unfold turn; rw [abs_neg, abs_of_nonneg (by positivity)]
  rcases k.eq_zero_or_pos with k0 | k0
  · rw [k0]; norm_num
  · have : (1 : ℝ) ≤ k := by exact_mod_cast k0
    rw [div_le_iff₀ (by positivity)]; nlinarith
theorem turn_part (x : ℝ) (i : ℕ) : ∀ j : ℕ, part (turn x) (j + 1) i = (-x) ^ i * (2 * j + 1).factorial / (2 * j + 1 + 2 * i).factorial := by
  induction i with
  | zero => intro j; have : ((2 * j + 1).factorial : ℝ) ≠ 0 := by positivity
            simp [part, this]
  | succ i ih =>
    intro j; rw [part, ih (j + 1)]; unfold turn
    have a : (2 * (j + 1) + 1).factorial = (2 * j + 3) * ((2 * j + 2) * (2 * j + 1).factorial) := by
      rw [show 2 * (j + 1) + 1 = (2 * j + 1 + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
    have b : 2 * (j + 1) + 1 + 2 * i = 2 * j + 1 + 2 * (i + 1) := by ring
    have c : ((2 * j + 1 + 2 * (i + 1)).factorial : ℝ) ≠ 0 := by positivity
    rw [a, b]; push_cast; field_simp; ring
theorem sine_tail (y : ℝ) : y * tail (turn (y ^ 2)) 1 = Real.sin y := by
  rw [← (Real.hasSum_sin y).tsum_eq]; unfold tail; rw [← tsum_mul_left]
  refine tsum_congr fun i => ?_
  have := turn_part (y ^ 2) i 0; rw [zero_add] at this; rw [this]
  have e : (2 * 0 + 1 + 2 * i) = 2 * i + 1 := by ring
  rw [e, neg_pow, ← pow_mul]; simp; ring

theorem sine_parts_zero (x k : ℤ) : sine_parts x k 0 = one36 := by rw [sine_parts]; simp
theorem sine_parts_succ (x k : ℤ) (n : ℕ) : sine_parts x k ((n + 1 : ℕ) : ℤ) = one36 - x * sine_parts x (k + 1) n / (2 * k * (2 * k + 1) * one36) := by
  rw [sine_parts, dif_neg (by push_cast; omega)]; congr 4; push_cast; ring
/-- What is left of an error behind n steps from the step k on. -/
noncomputable def left : ℕ → ℕ → ℝ
  | _, 0 => 1
  | k, n + 1 => 5 / 2 / ((2 * k) * (2 * k + 1)) * left (k + 1) n
theorem left_pos (n : ℕ) : ∀ k, 0 ≤ left k n := by
  induction n with
  | zero => intro k; simp [left]
  | succ n ih => intro k; rw [left]; exact mul_nonneg (by positivity) (ih _)
theorem sine_parts_near (x : ℝ) (h : 0 ≤ x) (h1 : x ≤ 3) (X : ℤ) (X0 : 0 ≤ X) (X1 : (X : ℝ) ≤ 5 / 2 * W) (X2 : |(X : ℝ) - x * W| ≤ 3 / 2) (n : ℕ) :
    ∀ k : ℕ, 0 < k → |(sine_parts X k n : ℝ) - tail (turn x) k * W| ≤ 3 + 3 * left k n * W := by
  have hW := W_pos
  have half : 1 / (1 - (1 / 2 : ℝ)) = 2 := by norm_num
  have T2 := tail_small (turn x) (1 / 2) (by norm_num) (by norm_num) (turn_le x h h1); rw [half] at T2
  induction n with
  | zero =>
    intro k hk; rw [Nat.cast_zero, sine_parts_zero, one_real, left]
    have a := T2 k; rw [abs_le] at a; rw [abs_le]; constructor <;> nlinarith [a.1, a.2]
  | succ n ih =>
    intro k hk
    have i := ih (k + 1) (by omega); push_cast at i
    have a := T2 (k + 1)
    rw [sine_parts_succ, tail_step (turn x) (1 / 2) (by norm_num) (by norm_num) (turn_le x h h1), left]
    have k1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have t : turn x k = -(x / ((2 * k) * (2 * k + 1))) := rfl
    rw [t]
    have dz : 0 < 2 * (k : ℤ) * (2 * k + 1) * one36 := by have := one_pos; positivity
    have z := div_near (X * sine_parts X (k + 1) n) _ dz
    push_cast at z; rw [one_real] at z; push_cast; rw [one_real]
    set D : ℝ := (2 * k) * (2 * k + 1) with hD
    have D6 : 6 ≤ D := by rw [hD]; nlinarith
    have Dp : 0 < D := by linarith
    set T := tail (turn x) (k + 1); set O : ℝ := (sine_parts X (k + 1) n : ℝ)
    have L := left_pos n (k + 1); set l := left (k + 1) n
    have X0' : (0 : ℝ) ≤ X := by exact_mod_cast X0
    have s : (X : ℝ) * O / (D * W) = X / W / D * (O - T * W) + (X - x * W) * T / D + x / D * T * W := by field_simp; ring
    have x0 : 0 ≤ (X : ℝ) / W / D := by positivity
    have x1 : (X : ℝ) / W / D ≤ 5 / 2 / D := div_le_div_of_nonneg_right (by rw [div_le_iff₀ hW]; exact X1) Dp.le
    have x2 : 5 / 2 / D ≤ 5 / 12 := by rw [div_le_iff₀ Dp]; linarith
    have m : |(X : ℝ) / W / D * (O - T * W)| ≤ 5 / 2 / D * (3 + 3 * l * W) := by
      rw [abs_mul, abs_of_nonneg x0]; exact mul_le_mul x1 i (abs_nonneg _) (by positivity)
    have m2 : |((X : ℝ) - x * W) * T / D| ≤ 1 / 2 := by
      rw [abs_div, abs_mul, abs_of_pos Dp, div_le_iff₀ Dp]
      have := mul_le_mul X2 a (abs_nonneg _) (by norm_num); linarith
    have e : 5 / 2 / D * (3 + 3 * l * W) = 3 * (5 / 2 / D) + 3 * (5 / 2 / D * l) * W := by ring
    rw [e] at m; rw [s] at z; rw [abs_le] at *
    constructor <;> linarith [z.1, z.2, m.1, m.2, m2.1, m2.2]
theorem left_end : 3 * left 1 20 * W ≤ 1 := by
  simp only [left]; unfold W; norm_num
theorem sine_of_near (top low : ℤ) (h0 : 0 < top) (h : 2 * top ≤ low) :
    |(sine_of top low : ℝ) - Real.sin (Real.pi * (top / low)) / (Real.pi * (top / low)) * W| ≤ 4 := by
  have hW := W_pos
  have t' : (0 : ℝ) < top := by exact_mod_cast h0
  have l' : (0 : ℝ) < low := by exact_mod_cast (by omega : 0 < low)
  have h' : 2 * (top : ℝ) ≤ low := by exact_mod_cast h
  set v : ℝ := (top : ℝ) / low with hv
  have v0 : 0 < v := div_pos t' l'
  have v1 : v ≤ 1 / 2 := by rw [hv, div_le_iff₀ l']; linarith
  have v2 : v ^ 2 ≤ 1 / 4 := by nlinarith
  have v2' : 0 ≤ v ^ 2 := by positivity
  obtain ⟨p, q⟩ := pi_square_near
  have ps : (pi_square : ℝ) ≤ 987 / 100 * W := by unfold pi_square W; norm_num
  have y0 : 0 < Real.pi * v := mul_pos Real.pi_pos v0
  have llz : 0 < low * low := mul_pos (by omega) (by omega)
  have d := div_near (pi_square * (top * top)) (low * low) llz
  have d' := div_le (pi_square * (top * top)) (low * low) llz
  have e : ((pi_square * (top * top) : ℤ) : ℝ) / ((low * low : ℤ) : ℝ) = pi_square * v ^ 2 := by push_cast; rw [hv]; field_simp
  rw [e] at d d'
  have W1 : 1 ≤ 1 / 100 * W := by unfold W; norm_num
  have ex : (Real.pi * v) ^ 2 * W = Real.pi ^ 2 * W * v ^ 2 := by ring
  have g1 : pi_square * v ^ 2 ≤ Real.pi ^ 2 * W * v ^ 2 := mul_le_mul_of_nonneg_right p v2'
  have g2 : Real.pi ^ 2 * W * v ^ 2 ≤ (pi_square + 1) * v ^ 2 := mul_le_mul_of_nonneg_right q v2'
  have ps0 : (0 : ℝ) ≤ pi_square := by unfold pi_square; norm_num
  have g3 : (pi_square : ℝ) * v ^ 2 ≤ pi_square * (1 / 4) := mul_le_mul_of_nonneg_left v2 ps0
  have x3 : (Real.pi * v) ^ 2 ≤ 3 := by
    have : (Real.pi * v) ^ 2 * W ≤ 3 * W := by rw [ex]; nlinarith
    exact le_of_mul_le_mul_right this hW
  have n := sine_parts_near ((Real.pi * v) ^ 2) (by positivity) x3 (pi_square * (top * top) / (low * low))
    (Int.ediv_nonneg (mul_nonneg (by decide) (mul_self_nonneg _)) llz.le) (by linarith)
    (by rw [ex]; rw [abs_le] at *; constructor <;> nlinarith [d.1, d.2]) 20 1 Nat.one_pos
  have le := left_end
  have st := sine_tail (Real.pi * v)
  have : tail (turn ((Real.pi * v) ^ 2)) 1 = Real.sin (Real.pi * v) / (Real.pi * v) := by rw [eq_div_iff y0.ne']; linarith
  rw [this] at n; unfold sine_of; push_cast at n; linarith
end Spei
