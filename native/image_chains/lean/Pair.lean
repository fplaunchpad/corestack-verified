import Defs
import Tanh
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt

/-! The proofs. Tanh.lean of native/image_values has the bounds of the exponential, and is used unchanged. -/
namespace Values
open Vox

/-! ### Two more squarings -/
/-- One squaring: the relative difference grows to three times as much and a little. -/
theorem square_near (l h : ℤ) (c : ℝ) (p : unit60 ≤ l) (c0 : 0 ≤ c) (c1 : c ≤ 1000000) (le : l ≤ h) (q : ((h : ℝ) - l) * W ≤ c * l) :
    unit60 ≤ l * l / unit60 ∧ l * l / unit60 ≤ h * h / unit60 + 1 ∧ (((h * h / unit60 + 1 : ℤ) : ℝ) - ((l * l / unit60 : ℤ) : ℝ)) * W ≤ (3 * c + 3) * ((l * l / unit60 : ℤ) : ℝ) := by
  have hW := W_pos; have ho := one_pos
  have w3 : (10 : ℝ) ^ 20 ≤ W := by unfold W; norm_num
  have a := div_le (h * h) unit60 one_pos; have b := lt_div (l * l) unit60 one_pos; rw [square_real] at a b
  have mono : l * l / unit60 ≤ h * h / unit60 := Int.ediv_le_ediv one_pos (by nlinarith)
  refine ⟨square_low l p, by omega, ?_⟩
  push_cast; set K : ℝ := ((l * l / unit60 : ℤ) : ℝ); set H : ℝ := ((h * h / unit60 : ℤ) : ℝ)
  set x : ℝ := (l : ℝ) / W with hx
  set y : ℝ := (h : ℝ) / W with hy
  have x1 : 1 ≤ x := by rw [hx, le_div_iff₀ hW, one_mul, ← one_real]; exact_mod_cast p
  have xy : x ≤ y := by rw [hx, hy]; exact div_le_div_of_nonneg_right (by exact_mod_cast le) hW.le
  have d : (y - x) * W ≤ c * x := by
    have e : (y - x) * W = (h : ℝ) - l := by rw [hx, hy]; field_simp
    rw [e, hx, ← mul_div_assoc, le_div_iff₀ hW]; exact q
  -- the difference before the rounding
  have s : (y - x) * W * (y + x) ≤ c * x * (2 * x + (y - x)) := by
    have := mul_le_mul_of_nonneg_right d (by linarith : 0 ≤ y + x); linarith [this, (by ring : c * x * (y + x) = c * x * (2 * x + (y - x)))]
  have s2 : c * (y - x) ≤ x := by
    have t : c * (y - x) * W ≤ x * W := by
      have u := mul_le_mul_of_nonneg_left d c0
      have v : c * c ≤ W := by nlinarith
      have w := mul_le_mul_of_nonneg_right v (by linarith : 0 ≤ x)
      linarith [(by ring : c * ((y - x) * W) = c * (y - x) * W), (by ring : c * (c * x) = c * c * x), (by ring : W * x = x * W)]
    exact le_of_mul_le_mul_right t hW
  have s3 : (y ^ 2 - x ^ 2) * W ≤ 2 * c * x ^ 2 + x ^ 2 := by
    have := mul_le_mul_of_nonneg_left s2 (by linarith : 0 ≤ x)
    linarith [(by ring : (y ^ 2 - x ^ 2) * W = (y - x) * W * (y + x)), (by ring : c * x * (2 * x + (y - x)) = 2 * c * x ^ 2 + x * (c * (y - x))), (by ring : x * x = x ^ 2)]
  have g : H + 1 - K ≤ 2 * c * x ^ 2 + x ^ 2 + 2 := by linarith [(by ring : (y ^ 2 - x ^ 2) * W = W * y ^ 2 - W * x ^ 2)]
  have x2 : 1 ≤ x ^ 2 := by nlinarith
  have k : W * x ^ 2 ≤ K + 1 := b.le
  have r : (3 * c + 3) * (W * x ^ 2 - 1) ≤ (3 * c + 3) * K := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have z : (H + 1 - K) * W ≤ (2 * c + 3) * x ^ 2 * W - x ^ 2 * W * 0 := by
    have : H + 1 - K ≤ (2 * c + 3) * x ^ 2 := by linarith [(by ring : (2 * c + 3) * x ^ 2 = 2 * c * x ^ 2 + x ^ 2 + 2 * x ^ 2)]
    have := mul_le_mul_of_nonneg_right this hW.le; linarith
  rcases c0.eq_or_lt with c00 | cp
  · -- without a difference only the rounding is left
    have e0 : y = x := by have : (y - x) * W ≤ 0 := by rw [← c00] at d; linarith
                          have : y - x ≤ 0 := by by_contra n; have := mul_pos (not_le.1 n) hW; linarith
                          linarith
    have g0 : H + 1 - K ≤ 2 := by rw [e0] at a; linarith
    have := mul_le_mul_of_nonneg_right g0 hW.le
    have W2 : W ≤ W * x ^ 2 := by nlinarith
    rw [← c00] at r ⊢; linarith
  · have W2 : W ≤ W * x ^ 2 := by nlinarith
    have g1 : H + 1 - K ≤ (2 * c + 1) * x ^ 2 + 2 := by linarith [(by ring : (2 * c + 1) * x ^ 2 = 2 * c * x ^ 2 + x ^ 2)]
    have g2 := mul_le_mul_of_nonneg_right g1 hW.le
    have g3 : ((2 * c + 1) * x ^ 2 + 2) * W = (2 * c + 1) * (W * x ^ 2) + 2 * W := by ring
    have g4 : (3 * c + 3) * (W * x ^ 2 - 1) = (2 * c + 1) * (W * x ^ 2) + (c + 2) * (W * x ^ 2) - (3 * c + 3) := by ring
    have g5 : c * W ≤ c * (W * x ^ 2) := mul_le_mul_of_nonneg_left W2 c0
    have g6 : (c + 2) * (W * x ^ 2) = c * (W * x ^ 2) + 2 * (W * x ^ 2) := by ring
    have g7 : 3 * c ≤ c * W := by nlinarith
    nlinarith
/-- The bounds of exp (2 x) for x below 64, and how far they are apart. -/
theorem wide_between (n m : ℤ) (hm : m ≠ 0) (h : ¬ far_out n m = true) :
    unit60 ≤ low_wide n m ∧ unit60 ≤ high_wide n m ∧ (low_wide n m : ℝ) / W ≤ Real.exp (2 * ((n : ℝ) / m) ^ 2) ∧ Real.exp (2 * ((n : ℝ) / m) ^ 2) ≤ (high_wide n m : ℝ) / W ∧
      ((high_wide n m : ℝ) - low_wide n m) * W ≤ 10000 * low_wide n m := by
  have m2 : (2 * m) ≠ 0 := by omega
  have h' : ¬ far n (2 * m) = true := by
    have q : ¬ (64 * (m * m) ≤ n * n) := by simpa [far_out] using h
    unfold far; rw [decide_eq_true_iff]; intro r; apply q; nlinarith
  obtain ⟨l1, g1, l, g⟩ := exp_between n (2 * m) m2 h'; have near := bounds_near n (2 * m) m2 h'; have hW := W_pos
  have le : low_exp n (2 * m) ≤ high_exp n (2 * m) := by have := l.trans g; rw [div_le_div_iff_of_pos_right hW] at this; exact_mod_cast this
  have lp := low_power_real 2 _ _ l1 l; have gp := high_power_real 2 _ _ g1 (Real.exp_pos _).le g
  have e : Real.exp (2 * ((n : ℝ) / ((2 * m : ℤ) : ℝ)) ^ 2) ^ 2 ^ 2 = Real.exp (2 * ((n : ℝ) / m) ^ 2) := by
    have mr : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp; ring
  rw [e] at lp gp
  obtain ⟨a1, a2, a3⟩ := square_near _ _ 1000 l1 (by norm_num) (by norm_num) le near
  obtain ⟨_, _, b3⟩ := square_near _ _ (3 * 1000 + 3) a1 (by norm_num) (by norm_num) a2 a3
  have lo : low_power (low_exp n (2 * m)) ((2 : ℕ) : ℤ) = low_exp n (2 * m) * low_exp n (2 * m) / unit60 * (low_exp n (2 * m) * low_exp n (2 * m) / unit60) / unit60 := by
    rw [low_power_succ _ 1, low_power_succ _ 0, Nat.cast_zero, low_power_zero]
  have hi : high_power (high_exp n (2 * m)) ((2 : ℕ) : ℤ) = (high_exp n (2 * m) * high_exp n (2 * m) / unit60 + 1) * (high_exp n (2 * m) * high_exp n (2 * m) / unit60 + 1) / unit60 + 1 := by
    rw [high_power_succ _ 1, high_power_succ _ 0, Nat.cast_zero, high_power_zero]
  rw [← lo, ← hi] at b3
  have k : (0 : ℝ) ≤ low_power (low_exp n (2 * m)) ((2 : ℕ) : ℤ) := by have := one_pos; exact_mod_cast (by omega : (0 : ℤ) ≤ low_power (low_exp n (2 * m)) ((2 : ℕ) : ℤ))
  unfold low_wide high_wide; push_cast at lp gp b3 k ⊢
  exact ⟨lp.1, gp.1, lp.2, gp.2, by linarith⟩

/-! ### One tanh between two fractions -/
theorem far_out_real (n m : ℤ) (hm : m ≠ 0) (h : far_out n m = true) : 64 ≤ ((n : ℝ) / m) ^ 2 := by
  have h' : 64 * (m * m) ≤ n * n := by simpa [far_out] using h
  have mr : (0 : ℝ) < (m : ℝ) ^ 2 := by have : (m : ℝ) ≠ 0 := by exact_mod_cast hm
                                        positivity
  rw [div_pow, le_div_iff₀ mr]; have : (64 * (m * m) : ℝ) ≤ n * n := by exact_mod_cast h'
  linarith
theorem exp_far_out (x : ℝ) (h : 64 ≤ x) : (10 : ℝ) ^ 50 < Real.exp (2 * x) := by
  have a : Real.exp 1 ^ 128 ≤ Real.exp (2 * x) := by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by push_cast; linarith)
  have b := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 27 / 10) (by linarith [Real.exp_one_gt_d9] : (27 : ℝ) / 10 ≤ Real.exp 1) 128
  have c : (10 : ℝ) ^ 50 < (27 / 10) ^ 128 := by norm_num
  exact lt_of_lt_of_le c (b.trans a)
/-- The lower and the upper fraction, with numbers above 0 below them, the second one never reached from 64 on, and both within 10^-40. -/
theorem tanh_in (n m : ℤ) (hm : m ≠ 0) :
    0 < low_under n m ∧ 0 < high_under n m ∧ (low_top n m : ℝ) / low_under n m ≤ Real.tanh (((n : ℝ) / m) ^ 2) ∧ Real.tanh (((n : ℝ) / m) ^ 2) ≤ (high_top n m : ℝ) / high_under n m ∧
      (far_out n m = true → Real.tanh (((n : ℝ) / m) ^ 2) < (high_top n m : ℝ) / high_under n m) ∧ (high_top n m : ℝ) / high_under n m - (low_top n m : ℝ) / low_under n m ≤ 1 / 10 ^ 40 := by
  by_cases h : far_out n m = true
  · have x := far_out_real n m hm h; have e := exp_far_out _ x; have t := Real.tanh_lt_one (((n : ℝ) / m) ^ 2)
    have p : ((power50 : ℤ) : ℝ) = 10 ^ 50 := by unfold power50; norm_num
    unfold low_under high_under low_top high_top; rw [if_pos h, if_pos h, if_pos h, if_pos h]; push_cast; rw [p]
    refine ⟨by unfold power50; norm_num, by norm_num, ?_, by linarith [(by norm_num : (1 : ℝ) / 1 = 1)], fun _ => by linarith [(by norm_num : (1 : ℝ) / 1 = 1)], by norm_num⟩
    rw [tanh_exp]
    have u := under_two ((10 : ℝ) ^ 50) _ (by positivity) e.le
    have v : ((10 : ℝ) ^ 50 - 1) / (10 ^ 50 + 1) = 1 - 2 / (10 ^ 50 + 1) := by norm_num
    rw [v]; exact u
  · obtain ⟨l1, g1, l, g, near⟩ := wide_between n m hm h; have hW := W_pos; have ho := one_pos
    unfold low_under high_under low_top high_top; rw [if_neg h, if_neg h, if_neg h, if_neg h]; push_cast; rw [one_real]
    set L : ℝ := (low_wide n m : ℝ) / W with hL
    set H : ℝ := (high_wide n m : ℝ) / W with hH
    have L1 : 1 ≤ L := by rw [hL, le_div_iff₀ hW, one_mul, ← one_real]; exact_mod_cast l1
    have H1 : 1 ≤ H := by rw [hH, le_div_iff₀ hW, one_mul, ← one_real]; exact_mod_cast g1
    have el : (low_wide n m : ℝ) = L * W := by rw [hL]; field_simp
    have eh : (high_wide n m : ℝ) = H * W := by rw [hH]; field_simp
    have fl : ((low_wide n m : ℝ) - W) / (low_wide n m + W) = 1 - 2 / (L + 1) := by
      rw [el]; have : L + 1 ≠ 0 := by linarith
      field_simp; ring
    have fh : ((high_wide n m : ℝ) - W) / (high_wide n m + W) = 1 - 2 / (H + 1) := by
      rw [eh]; have : H + 1 ≠ 0 := by linarith
      field_simp; ring
    rw [fl, fh, tanh_exp]
    refine ⟨by omega, by omega, under_two _ _ (by linarith) l, under_two _ _ (Real.exp_pos _) g, fun f => absurd f h, ?_⟩
    have near' : (H - L) * W ≤ 10000 * L := by rw [el, eh] at near; have : (H * W - L * W) * W = ((H - L) * W) * W := by ring
                                               rw [this] at near; exact le_of_mul_le_mul_right (by linarith) hW
    have e : 1 - 2 / (H + 1) - (1 - 2 / (L + 1)) = 2 * (H - L) / ((H + 1) * (L + 1)) := by
      have a : L + 1 ≠ 0 := by linarith
      have b : H + 1 ≠ 0 := by linarith
      field_simp; ring
    have x : 2 * (H - L) / ((H + 1) * (L + 1)) ≤ 20000 / W := by
      rw [div_le_div_iff₀ (by positivity) hW]
      have : L ≤ (H + 1) * (L + 1) := by nlinarith
      linarith
    rw [e]; refine x.trans ?_; unfold W; norm_num

/-! ### The half sum -/
theorem near_real (v w : ℤ) (hw : 0 < w) : near v w = ⌊(v : ℝ) / w + 1 / 2⌋ := by
  have w' : (0 : ℝ) < w := by exact_mod_cast hw
  unfold near; rw [floor_div _ _ (by omega)]; congr 1; push_cast; field_simp
theorem near_below_le (v w : ℤ) (hw : 0 < w) : near_below v w ≤ near v w := by unfold near_below near; exact Int.ediv_le_ediv (by omega) (by omega)
/-- What is below v / w has no greater number nearest to it. -/
theorem near_below_real (v w : ℤ) (hw : 0 < w) (x : ℝ) (h : x < (v : ℝ) / w) : ⌊x + 1 / 2⌋ ≤ near_below v w := by
  have w' : (0 : ℝ) < w := by exact_mod_cast hw
  unfold near_below; rw [Int.le_ediv_iff_mul_le (by omega)]
  have f := Int.floor_le (x + 1 / 2); set k := ⌊x + 1 / 2⌋
  have a : (k : ℝ) < (v : ℝ) / w + 1 / 2 := by linarith
  have b : (v : ℝ) / w + 1 / 2 = (2 * v + w) / (2 * w) := by field_simp
  rw [b, lt_div_iff₀ (by positivity)] at a
  have : k * (2 * w) < 2 * v + w := by exact_mod_cast a
  omega
theorem half_real (t d u e a b : ℤ) (hd : 0 < d) (he : 0 < e) (hb : 0 < b) :
    0 < half_under d e b ∧ (half_top t d u e a : ℝ) / half_under d e b = ((t : ℝ) / d + (u : ℝ) / e) / 2 * a / b := by
  have d' : (0 : ℝ) < d := by exact_mod_cast hd
  have e' : (0 : ℝ) < e := by exact_mod_cast he
  have b' : (0 : ℝ) < b := by exact_mod_cast hb
  unfold half_under half_top; refine ⟨by positivity, ?_⟩; push_cast; field_simp
/-- The figures have the nearest number between them, and they are the numbers nearest to two ends that are less than 10^-30 apart. -/
theorem pair_ends (n m p q a b : ℤ) (hm : m ≠ 0) (hq : q ≠ 0) (ha : 1 ≤ a) (ha' : a ≤ 1000000000) (hb : 1 ≤ b) :
    ∃ x y : ℝ, let v := (Real.tanh (((n : ℝ) / m) ^ 2) + Real.tanh (((p : ℝ) / q) ^ 2)) / 2 * a / b
      x ≤ v ∧ v ≤ y ∧ y - x ≤ 1 / 10 ^ 30 ∧ low_pair n m p q a b = ⌊x + 1 / 2⌋ ∧ ⌊v + 1 / 2⌋ ≤ high_pair n m p q a b ∧ high_pair n m p q a b ≤ ⌊y + 1 / 2⌋ := by
  obtain ⟨l1, g1, l, g, s, c⟩ := tanh_in n m hm; obtain ⟨l1', g1', l', g', s', c'⟩ := tanh_in p q hq
  obtain ⟨u, eu⟩ := half_real (low_top n m) (low_under n m) (low_top p q) (low_under p q) a b l1 l1' (by omega)
  obtain ⟨w, ew⟩ := half_real (high_top n m) (high_under n m) (high_top p q) (high_under p q) a b g1 g1' (by omega)
  have a' : (0 : ℝ) < a := by exact_mod_cast (by omega : (0 : ℤ) < a)
  have a1 : (a : ℝ) ≤ 1000000000 := by exact_mod_cast ha'
  have b1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have b' : (0 : ℝ) < b := by linarith
  set T := Real.tanh (((n : ℝ) / m) ^ 2); set S := Real.tanh (((p : ℝ) / q) ^ 2)
  set A := (low_top n m : ℝ) / low_under n m; set B := (low_top p q : ℝ) / low_under p q
  set C := (high_top n m : ℝ) / high_under n m; set D := (high_top p q : ℝ) / high_under p q
  have up : (T + S) / 2 * a / b ≤ (C + D) / 2 * a / b := scaled_le _ _ a b (by omega) (by omega) (by linarith)
  refine ⟨(A + B) / 2 * a / b, (C + D) / 2 * a / b, scaled_le _ _ a b (by omega) (by omega) (by linarith), up, ?_, ?_, ?_, ?_⟩
  · have r : (a : ℝ) / b ≤ 1000000000 := by rw [div_le_iff₀ b']; nlinarith
    have r0 : 0 < (a : ℝ) / b := by positivity
    have e : (C + D) / 2 * a / b - (A + B) / 2 * a / b = ((C - A) + (D - B)) / 2 * (a / b) := by ring
    have f : ((C - A) + (D - B)) / 2 ≤ 1 / 10 ^ 40 := by linarith
    rw [e]; refine (mul_le_mul_of_nonneg_right f r0.le).trans ((mul_le_mul_of_nonneg_left r (by positivity)).trans ?_); norm_num
  · unfold low_pair; rw [near_real _ _ u, eu]
  · unfold high_pair; split_ifs with h
    · rw [near_real _ _ w, ew]; exact Int.floor_le_floor (by linarith)
    · refine near_below_real _ _ w _ ?_; rw [ew]
      have lt : T + S < C + D := by
        by_cases k : far_out n m = true
        · linarith [s k]
        · by_cases j : far_out p q = true
          · linarith [s' j]
          · exact absurd ⟨k, j⟩ h
      have := mul_lt_mul_of_pos_right (by linarith : (T + S) / 2 < (C + D) / 2) (div_pos a' b')
      rw [mul_div_assoc, mul_div_assoc]; exact this
  · unfold high_pair; split_ifs with h
    · rw [near_real _ _ w, ew]
    · refine (near_below_le _ _ w).trans ?_; rw [near_real _ _ w, ew]
end Values
