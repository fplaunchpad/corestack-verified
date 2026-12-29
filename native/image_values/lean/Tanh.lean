import Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt

/-! The proofs. `W` is 10^60, the unit of the bounds. -/
open Finset
namespace Values
open Vox

noncomputable def W : ℝ := 10 ^ 60
theorem W_pos : 0 < W := by unfold W; positivity
theorem one_real : ((unit60 : ℤ) : ℝ) = W := by unfold unit60 W; norm_num
theorem one_pos : 0 < unit60 := by decide

/-! ### Divisions -/
theorem div_le (x y : ℤ) (h : 0 < y) : ((x / y : ℤ) : ℝ) ≤ (x : ℝ) / y := by
  have hy : (0 : ℝ) < y := by exact_mod_cast h
  rw [le_div_iff₀ hy]; exact_mod_cast Int.ediv_mul_le x h.ne'
theorem lt_div (x y : ℤ) (h : 0 < y) : (x : ℝ) / y < ((x / y : ℤ) : ℝ) + 1 := by
  have hy : (0 : ℝ) < y := by exact_mod_cast h
  rw [div_lt_iff₀ hy]; exact_mod_cast Int.lt_ediv_add_one_mul_self x h
theorem floor_div (x y : ℤ) (h : 0 < y) : x / y = ⌊(x : ℝ) / y⌋ := by
  symm; rw [Int.floor_eq_iff]; exact ⟨div_le x y h, lt_div x y h⟩

/-! ### The series -/
/-- 1 + u / j (1 + u / (j + 1) (...)), with `r` behind the last of `n` terms. -/
noncomputable def horner (u r : ℝ) : ℕ → ℕ → ℝ
  | _, 0 => r
  | j, n + 1 => 1 + u / j * horner u r (j + 1) n
theorem horner_sum (u r : ℝ) (k n : ℕ) :
    u ^ k / k.factorial * horner u r (k + 1) n = (∑ i ∈ range n, u ^ (k + i) / (k + i).factorial) + u ^ (k + n) / (k + n).factorial * r := by
  induction n generalizing k with
  | zero => simp [horner]
  | succ n ih =>
    have h := ih (k + 1)
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hf : (k.factorial : ℝ) ≠ 0 := by positivity
    have e : u ^ k / k.factorial * horner u r (k + 1) (n + 1) = u ^ k / k.factorial + u ^ (k + 1) / (k + 1).factorial * horner u r (k + 1 + 1) n := by
      rw [horner, Nat.factorial_succ]; push_cast; field_simp; ring
    rw [e, h, Finset.sum_range_succ']
    have s : ∀ i, k + 1 + i = k + (i + 1) := by intro i; omega
    simp only [s, Nat.add_zero]; ring
theorem horner_one (u r : ℝ) (n : ℕ) : horner u r 1 n = (∑ i ∈ range n, u ^ i / i.factorial) + u ^ n / n.factorial * r := by
  have h := horner_sum u r 0 n; simpa using h
theorem horner_low (u : ℝ) (h : 0 ≤ u) (n : ℕ) : horner u 1 1 n ≤ Real.exp u := by
  have := Real.sum_le_exp_of_nonneg h (n + 1); rw [Finset.sum_range_succ] at this; rw [horner_one, mul_one]; exact this
theorem horner_high (u : ℝ) (h : 0 ≤ u) (h1 : u ≤ 1) (n : ℕ) (hn : 0 < n) : Real.exp u ≤ horner u 2 1 n := by
  have := Real.exp_bound' h h1 hn; rw [horner_one]
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have : u ^ n * (n + 1) / (n.factorial * n) ≤ u ^ n / n.factorial * 2 := by
    have hf : (0 : ℝ) < n.factorial := by positivity
    have e : u ^ n * (n + 1) / (n.factorial * n) = u ^ n / n.factorial * ((n + 1) / n) := by field_simp
    rw [e]; apply mul_le_mul_of_nonneg_left _ (by positivity); rw [div_le_iff₀ (by linarith)]; linarith
  linarith

theorem low_sum_zero (u j : ℤ) : low_sum u j 0 = unit60 := by rw [low_sum]; simp
theorem low_sum_succ (u j : ℤ) (n : ℕ) : low_sum u j ((n + 1 : ℕ) : ℤ) = unit60 + u * low_sum u (j + 1) n / (j * unit60) := by
  rw [low_sum, dif_neg (by push_cast; omega)]; congr 4; push_cast; ring
theorem high_sum_zero (u j : ℤ) : high_sum u j 0 = 2 * unit60 := by rw [high_sum]; simp
theorem high_sum_succ (u j : ℤ) (n : ℕ) : high_sum u j ((n + 1 : ℕ) : ℤ) = unit60 + u * high_sum u (j + 1) n / (j * unit60) + 1 := by
  rw [high_sum, dif_neg (by push_cast; omega)]; congr 5; push_cast; ring

/-- A step without its rounding. -/
theorem step_real (u s : ℤ) (j : ℕ) (hj : 0 < j) : ((u * s : ℤ) : ℝ) / ((j * unit60 : ℤ) : ℝ) = W * ((u : ℝ) / W / j * ((s : ℝ) / W)) := by
  have := W_pos; have : (0 : ℝ) < j := by exact_mod_cast hj
  push_cast; rw [one_real]; field_simp
theorem low_sum_real (u : ℤ) (h : 0 ≤ u) (n : ℕ) : ∀ j : ℕ, 0 < j → unit60 ≤ low_sum u j n ∧ (low_sum u j n : ℝ) / W ≤ horner ((u : ℝ) / W) 1 j n := by
  have hW := W_pos; have ho := one_pos
  induction n with
  | zero => intro j _; rw [Nat.cast_zero, low_sum_zero, one_real, horner, div_self hW.ne']; simp
  | succ n ih =>
    intro j hj; obtain ⟨p, q⟩ := ih (j + 1) (by omega); push_cast at p q
    rw [low_sum_succ, horner]
    have hd : 0 < (j : ℤ) * unit60 := by positivity
    have hs : 0 ≤ u * low_sum u (j + 1) n / (j * unit60) := Int.ediv_nonneg (mul_nonneg h (by omega)) hd.le
    refine ⟨by omega, ?_⟩
    have a := div_le (u * low_sum u (j + 1) n) (j * unit60) hd
    rw [step_real _ _ _ hj] at a; push_cast; rw [one_real, div_le_iff₀ hW]
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    have hu : (0 : ℝ) ≤ u := by exact_mod_cast h
    have b : (u : ℝ) / W / j * ((low_sum u (j + 1) n : ℝ) / W) ≤ (u : ℝ) / W / j * horner ((u : ℝ) / W) 1 (j + 1) n := mul_le_mul_of_nonneg_left q (by positivity)
    nlinarith
theorem high_sum_real (u : ℤ) (h : 0 ≤ u) (n : ℕ) : ∀ j : ℕ, 0 < j → unit60 ≤ high_sum u j n ∧ horner ((u : ℝ) / W) 2 j n ≤ (high_sum u j n : ℝ) / W := by
  have hW := W_pos; have ho := one_pos
  induction n with
  | zero => intro j _; rw [Nat.cast_zero, high_sum_zero, horner]; push_cast; rw [one_real, mul_div_assoc, div_self hW.ne']; exact ⟨by omega, by norm_num⟩
  | succ n ih =>
    intro j hj; obtain ⟨p, q⟩ := ih (j + 1) (by omega); push_cast at p q
    rw [high_sum_succ, horner]
    have hd : 0 < (j : ℤ) * unit60 := by positivity
    have hs : 0 ≤ u * high_sum u (j + 1) n / (j * unit60) := Int.ediv_nonneg (mul_nonneg h (by omega)) hd.le
    refine ⟨by omega, ?_⟩
    have a := lt_div (u * high_sum u (j + 1) n) (j * unit60) hd
    rw [step_real _ _ _ hj] at a; push_cast; rw [one_real, le_div_iff₀ hW]
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    have hu : (0 : ℝ) ≤ u := by exact_mod_cast h
    have b : (u : ℝ) / W / j * horner ((u : ℝ) / W) 2 (j + 1) n ≤ (u : ℝ) / W / j * ((high_sum u (j + 1) n : ℝ) / W) := mul_le_mul_of_nonneg_left q (by positivity)
    nlinarith

/-! ### The squarings -/
theorem low_power_zero (h : ℤ) : low_power h 0 = h := by rw [low_power]; simp
theorem low_power_succ (h : ℤ) (n : ℕ) : low_power h ((n + 1 : ℕ) : ℤ) = low_power (h * h / unit60) n := by
  rw [low_power, dif_neg (by push_cast; omega)]; congr 1; push_cast; ring
theorem high_power_zero (h : ℤ) : high_power h 0 = h := by rw [high_power]; simp
theorem high_power_succ (h : ℤ) (n : ℕ) : high_power h ((n + 1 : ℕ) : ℤ) = high_power (h * h / unit60 + 1) n := by
  rw [high_power, dif_neg (by push_cast; omega)]; congr 1; push_cast; ring
theorem square_real (h : ℤ) : ((h * h : ℤ) : ℝ) / ((unit60 : ℤ) : ℝ) = W * ((h : ℝ) / W) ^ 2 := by have := W_pos; push_cast; rw [one_real]; field_simp
theorem square_low (h : ℤ) (p : unit60 ≤ h) : unit60 ≤ h * h / unit60 := by rw [Int.le_ediv_iff_mul_le one_pos]; exact mul_le_mul p p one_pos.le (by have := one_pos; omega)
theorem low_power_real (n : ℕ) : ∀ (h : ℤ) (y : ℝ), unit60 ≤ h → (h : ℝ) / W ≤ y → unit60 ≤ low_power h n ∧ (low_power h n : ℝ) / W ≤ y ^ 2 ^ n := by
  have hW := W_pos
  induction n with
  | zero => intro h y p q; rw [Nat.cast_zero, low_power_zero]; exact ⟨p, by simpa using q⟩
  | succ n ih =>
    intro h y p q; rw [low_power_succ, pow_succ', pow_mul]
    refine ih _ _ (square_low h p) ?_
    have a := div_le (h * h) unit60 one_pos; rw [square_real] at a; rw [div_le_iff₀ hW]
    have h0 : (0 : ℝ) ≤ h := by have := one_pos; exact_mod_cast (by omega : (0 : ℤ) ≤ h)
    have := pow_le_pow_left₀ (div_nonneg h0 hW.le) q 2; nlinarith
theorem high_power_real (n : ℕ) : ∀ (h : ℤ) (y : ℝ), unit60 ≤ h → 0 ≤ y → y ≤ (h : ℝ) / W → unit60 ≤ high_power h n ∧ y ^ 2 ^ n ≤ (high_power h n : ℝ) / W := by
  have hW := W_pos
  induction n with
  | zero => intro h y p _ q; rw [Nat.cast_zero, high_power_zero]; exact ⟨p, by simpa using q⟩
  | succ n ih =>
    intro h y p y0 q; rw [high_power_succ, pow_succ', pow_mul]
    refine ih _ _ (by have := square_low h p; omega) (by positivity) ?_
    have a := lt_div (h * h) unit60 one_pos; rw [square_real] at a; rw [le_div_iff₀ hW]; push_cast
    have := pow_le_pow_left₀ y0 q 2; nlinarith

/-! ### The exponential between its bounds -/
/-- What is below 16 is meant: the share is below 1. -/
theorem part_small (n m : ℤ) (hm : m ≠ 0) (h : ¬ far n m = true) : 0 ≤ part n m ∧ part n m + 1 ≤ unit60 := by
  have m2 : 0 < 16 * (m * m) := by have := mul_self_pos.2 hm; omega
  have h' : n * n < 16 * (m * m) := by simpa [far] using h
  have ho := one_pos
  refine ⟨Int.ediv_nonneg (mul_nonneg (mul_self_nonneg n) ho.le) m2.le, ?_⟩
  have : part n m < unit60 := by unfold part; rw [Int.ediv_lt_iff_lt_mul m2, mul_comm unit60]; exact mul_lt_mul_of_pos_right h' ho
  omega
theorem part_real (n m : ℤ) (hm : m ≠ 0) :
    (part n m : ℝ) / W ≤ ((n : ℝ) / m) ^ 2 / 16 ∧ ((n : ℝ) / m) ^ 2 / 16 ≤ ((part n m + 1 : ℤ) : ℝ) / W := by
  have m2 : 0 < 16 * (m * m) := by have := mul_self_pos.2 hm; omega
  have hW := W_pos; have mr : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have e : ((n * n * unit60 : ℤ) : ℝ) / ((16 * (m * m) : ℤ) : ℝ) = ((n : ℝ) / m) ^ 2 / 16 * W := by push_cast; rw [one_real]; field_simp
  have a := div_le (n * n * unit60) (16 * (m * m)) m2; have b := lt_div (n * n * unit60) (16 * (m * m)) m2
  rw [e] at a b; unfold part; push_cast at *
  exact ⟨by rw [div_le_iff₀ hW]; exact a, by rw [le_div_iff₀ hW]; exact b.le⟩
theorem exp_parts (x : ℝ) : Real.exp (2 * x) = Real.exp (x / 16) ^ 2 ^ 5 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
theorem exp_between (n m : ℤ) (hm : m ≠ 0) (h : ¬ far n m = true) :
    unit60 ≤ low_exp n m ∧ unit60 ≤ high_exp n m ∧ (low_exp n m : ℝ) / W ≤ Real.exp (2 * ((n : ℝ) / m) ^ 2) ∧ Real.exp (2 * ((n : ℝ) / m) ^ 2) ≤ (high_exp n m : ℝ) / W := by
  obtain ⟨p0, p1⟩ := part_small n m hm h; obtain ⟨a, b⟩ := part_real n m hm; have hW := W_pos
  have p0' : (0 : ℝ) ≤ part n m := by exact_mod_cast p0
  have p1' : ((part n m + 1 : ℤ) : ℝ) / W ≤ 1 := by rw [div_le_one hW, ← one_real]; exact_mod_cast p1
  have l := low_sum_real (part n m) p0 60 1 Nat.one_pos; have g := high_sum_real (part n m + 1) (by omega) 60 1 Nat.one_pos
  have l' := l.2.trans ((horner_low _ (by positivity) 60).trans (Real.exp_le_exp.2 a))
  have g' := (Real.exp_le_exp.2 b).trans ((horner_high _ (by have : (0 : ℤ) ≤ part n m + 1 := by omega
                                                             have : (0 : ℝ) ≤ ((part n m + 1 : ℤ) : ℝ) := by exact_mod_cast this
                                                             positivity) p1' 60 (by norm_num)).trans g.2)
  have lp := low_power_real 5 _ _ l.1 l'; have gp := high_power_real 5 _ _ g.1 (Real.exp_pos _).le g'
  rw [← exp_parts] at lp gp; exact ⟨lp.1, gp.1, lp.2, gp.2⟩

/-! ### tanh -/
theorem tanh_exp (x : ℝ) : Real.tanh x = 1 - 2 / (Real.exp (2 * x) + 1) := by
  have e : Real.exp (2 * x) = Real.exp x * Real.exp x := by rw [← Real.exp_add]; ring_nf
  have p := Real.exp_pos x
  rw [Real.tanh_eq, e, Real.exp_neg]; field_simp; ring
theorem tanh_lt (x y : ℝ) (h : x < y) : Real.tanh x < Real.tanh y := by
  rw [tanh_exp, tanh_exp]; have a : Real.exp (2 * x) < Real.exp (2 * y) := Real.exp_lt_exp.2 (by linarith)
  have p := Real.exp_pos (2 * x)
  have := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 2) (by linarith : 0 < Real.exp (2 * x) + 1) (by linarith : Real.exp (2 * x) + 1 < Real.exp (2 * y) + 1)
  linarith
theorem tanh_le (x y : ℝ) (h : x ≤ y) : Real.tanh x ≤ Real.tanh y := by rcases h.eq_or_lt with h | h; · rw [h]
                                                                        · exact (tanh_lt x y h).le
theorem tanh_square (x : ℝ) : 0 ≤ Real.tanh (x ^ 2) := by have := tanh_le 0 (x ^ 2) (sq_nonneg x); rwa [Real.tanh_zero] at this

/-- The figure that is made from a bound `h` of the exponential. -/
theorem figure_real (h a b : ℤ) (hh : unit60 ≤ h) (hb : 0 < b) : figure_from h a b = ⌊(1 - 2 / ((h : ℝ) / W + 1)) * a / b + 1 / 2⌋ := by
  have ho := one_pos; have hW := W_pos
  have d : 0 < 2 * (b * (h + unit60)) := by have : 0 < b * (h + unit60) := mul_pos hb (by omega); omega
  unfold figure_from; rw [floor_div _ _ d]; congr 1
  have h' : (0 : ℝ) < h := by exact_mod_cast (by omega : (0 : ℤ) < h)
  have b' : (0 : ℝ) < b := by exact_mod_cast hb
  push_cast; rw [one_real]; field_simp; ring
theorem scaled_le (s t : ℝ) (a b : ℤ) (ha : 0 < a) (hb : 0 < b) (h : s ≤ t) : s * a / b ≤ t * a / b := by
  have a' : (0 : ℝ) < a := by exact_mod_cast ha
  have b' : (0 : ℝ) < b := by exact_mod_cast hb
  gcongr
theorem under_two (s t : ℝ) (hs : 0 < s) (h : s ≤ t) : 1 - 2 / (s + 1) ≤ 1 - 2 / (t + 1) := by
  have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by linarith : 0 < s + 1) (by linarith : s + 1 ≤ t + 1); linarith

/-! ### Far from 0 -/
theorem exp_far (x : ℝ) (h : 16 ≤ x) : 4000000000 < Real.exp (2 * x) := by
  have a : Real.exp 1 ^ 32 ≤ Real.exp (2 * x) := by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by push_cast; linarith)
  have b := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) Real.exp_one_gt_two.le 32
  have c : (4000000000 : ℝ) < 2 ^ 32 := by norm_num
  exact lt_of_lt_of_le c (b.trans a)
theorem far_real (n m : ℤ) (hm : m ≠ 0) (h : far n m = true) : 16 ≤ ((n : ℝ) / m) ^ 2 := by
  have h' : 16 * (m * m) ≤ n * n := by simpa [far] using h
  have mr : (0 : ℝ) < (m : ℝ) ^ 2 := by have : (m : ℝ) ≠ 0 := by exact_mod_cast hm
                                        positivity
  rw [div_pow, le_div_iff₀ mr]; have : (16 * (m * m) : ℝ) ≤ n * n := by exact_mod_cast h'
  linarith
theorem far_right (x : ℝ) (a b : ℤ) (h : 16 ≤ x) (ha : 0 < a) (ha' : a ≤ 1000000000) (hb : 0 < b) : far_figure a b = ⌊Real.tanh x * a / b + 1 / 2⌋ := by
  have a' : (0 : ℝ) < a := by exact_mod_cast ha
  have a1 : (a : ℝ) ≤ 1000000000 := by exact_mod_cast ha'
  have b' : (0 : ℝ) < b := by exact_mod_cast hb
  have t1 := Real.tanh_lt_one x
  have t2 : 1 - 2 / 4000000000 < Real.tanh x := by
    rw [tanh_exp]; have e := exp_far x h
    have := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 2) (by norm_num) (by linarith : (4000000000 : ℝ) < Real.exp (2 * x) + 1); linarith
  have d : 0 < 2 * b := by omega
  have p := Int.ediv_mul_le (2 * a + b - 1) d.ne'; have q := Int.lt_ediv_add_one_mul_self (2 * a + b - 1) d
  symm; rw [Int.floor_eq_iff]; unfold far_figure; set k := (2 * a + b - 1) / (2 * b)
  have p' : k * (2 * b) + 1 ≤ 2 * a + b := by omega
  have q' : 2 * a + b ≤ (k + 1) * (2 * b) := by omega
  have p1 : (k : ℝ) * (2 * b) + 1 ≤ 2 * a + b := by exact_mod_cast p'
  have q1 : 2 * (a : ℝ) + b ≤ (k + 1) * (2 * b) := by exact_mod_cast q'
  have e : Real.tanh x * a / b + 1 / 2 = (2 * (Real.tanh x * a) + b) / (2 * b) := by field_simp
  rw [e, le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor <;> nlinarith

/-! ### The figures -/
/-- The nearest number lies between the two figures. -/
theorem between (n m a b : ℤ) (hm : m ≠ 0) (ha : 0 < a) (ha' : a ≤ 1000000000) (hb : 0 < b) :
    low_figure n m a b ≤ ⌊Real.tanh (((n : ℝ) / m) ^ 2) * a / b + 1 / 2⌋ ∧ ⌊Real.tanh (((n : ℝ) / m) ^ 2) * a / b + 1 / 2⌋ ≤ high_figure n m a b := by
  unfold low_figure high_figure
  by_cases h : far n m = true
  · rw [if_pos h, if_pos h, ← far_right _ a b (far_real n m hm h) ha ha' hb]; exact ⟨le_rfl, le_rfl⟩
  · obtain ⟨l1, g1, l, g⟩ := exp_between n m hm h; have hW := W_pos
    rw [if_neg h, if_neg h, figure_real _ a b l1 hb, figure_real _ a b g1 hb, tanh_exp]
    have l0 : (0 : ℝ) < (low_exp n m : ℝ) / W := by have := one_pos; have : (0 : ℝ) < low_exp n m := by exact_mod_cast (by omega : (0 : ℤ) < low_exp n m)
                                                    positivity
    exact ⟨Int.floor_le_floor (by linarith [scaled_le _ _ a b ha hb (under_two _ _ l0 l)]), Int.floor_le_floor (by linarith [scaled_le _ _ a b ha hb (under_two _ _ (Real.exp_pos _) g)])⟩

/-! ### How far the bounds are apart -/
/-- What is left of the first difference, `W`, after `n` divisions by j, j + 1, ... -/
noncomputable def rest : ℕ → ℕ → ℝ
  | _, 0 => W
  | j, n + 1 => rest (j + 1) n / j
theorem high_sum_small (u : ℤ) (h0 : 0 ≤ u) (h : u ≤ unit60) (n : ℕ) : ∀ j : ℕ, 2 ≤ j → (high_sum u j n : ℝ) ≤ 3 * W := by
  have hW := W_pos
  have w3 : 2 ≤ W := by unfold W; norm_num
  induction n with
  | zero => intro j _; rw [Nat.cast_zero, high_sum_zero]; push_cast; rw [one_real]; linarith
  | succ n ih =>
    intro j hj; have q := ih (j + 1) (by omega); push_cast at q; rw [high_sum_succ]
    have hd : 0 < (j : ℤ) * unit60 := by have := one_pos; positivity
    have a := div_le (u * high_sum u (j + 1) n) (j * unit60) hd; rw [step_real _ _ _ (by omega)] at a; push_cast; rw [one_real]
    have hj' : (2 : ℝ) ≤ j := by exact_mod_cast hj
    have u1 : (u : ℝ) / W ≤ 1 := by rw [div_le_one hW, ← one_real]; exact_mod_cast h
    have u0 : (0 : ℝ) ≤ (u : ℝ) / W := div_nonneg (by exact_mod_cast h0) hW.le
    have v : (u : ℝ) / W / j ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    have v0 : (0 : ℝ) ≤ (u : ℝ) / W / j := by positivity
    have s : (high_sum u (j + 1) n : ℝ) / W ≤ 3 := by rw [div_le_iff₀ hW]; exact q
    have t := mul_le_mul v s (by have := (high_sum_real u h0 n (j + 1) (by omega)).1; push_cast at this
                                 have o := one_pos
                                 have : (0 : ℝ) ≤ high_sum u (j + 1) n := by exact_mod_cast (by omega : (0 : ℤ) ≤ high_sum u (j + 1) n)
                                 positivity) (by norm_num)
    nlinarith
theorem sums_near (u : ℤ) (h0 : 0 ≤ u) (h : u + 1 ≤ unit60) (n : ℕ) : ∀ j : ℕ, 1 ≤ j → (high_sum (u + 1) j n : ℝ) - low_sum u j n ≤ rest j n + (if j = 1 then 20 else 15) := by
  have hW := W_pos
  induction n with
  | zero => intro j _; rw [Nat.cast_zero, high_sum_zero, low_sum_zero, rest]; push_cast; rw [one_real]; split_ifs <;> linarith
  | succ n ih =>
    intro j hj; have q := ih (j + 1) (by omega); rw [if_neg (by omega)] at q; push_cast at q
    have s := high_sum_small (u + 1) (by omega) h n (j + 1) (by omega); push_cast at s
    have hd : 0 < (j : ℤ) * unit60 := by have := one_pos; positivity
    have a := div_le ((u + 1) * high_sum (u + 1) (j + 1) n) (j * unit60) hd; have b := lt_div (u * low_sum u (j + 1) n) (j * unit60) hd
    rw [step_real _ _ _ (by omega)] at a b; rw [high_sum_succ, low_sum_succ, rest]; push_cast at a ⊢
    set H : ℝ := (high_sum (u + 1) (j + 1) n : ℝ) with hH
    set L : ℝ := (low_sum u (j + 1) n : ℝ) with hL
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have u0 : (0 : ℝ) ≤ u := by exact_mod_cast h0
    have u1 : (u : ℝ) ≤ W := by rw [← one_real]; exact_mod_cast (by omega : u ≤ unit60)
    have r0 : 0 ≤ rest (j + 1) n + 15 := by
      have : ∀ (n j : ℕ), 0 ≤ rest j n := by intro n; induction n with
        | zero => intro j; exact hW.le
        | succ n ih => intro j; rw [rest]; exact div_nonneg (ih _) (by positivity)
      linarith [this n (j + 1)]
    -- the difference of the two steps before they are rounded
    have e : W * (((u : ℝ) + 1) / W / j * (H / W)) - W * ((u : ℝ) / W / j * (L / W)) = ((u : ℝ) / W * (H - L) + H / W) / j := by field_simp; ring
    have f : (u : ℝ) / W * (H - L) ≤ rest (j + 1) n + 15 := by
      have v : (u : ℝ) / W ≤ 1 := by rw [div_le_one hW]; exact u1
      have v0 : (0 : ℝ) ≤ (u : ℝ) / W := by positivity
      calc (u : ℝ) / W * (H - L) ≤ (u : ℝ) / W * (rest (j + 1) n + 15) := mul_le_mul_of_nonneg_left q v0
        _ ≤ 1 * (rest (j + 1) n + 15) := mul_le_mul_of_nonneg_right v r0
        _ = _ := one_mul _
    have g : H / W ≤ 3 := by rw [div_le_iff₀ hW]; exact s
    have k : ((u : ℝ) / W * (H - L) + H / W) / j ≤ (rest (j + 1) n + 18) / j := div_le_div_of_nonneg_right (by linarith) (by linarith)
    have m : (rest (j + 1) n + 18) / j = rest (j + 1) n / j + 18 / j := by ring
    have o : (18 : ℝ) / j ≤ (if j = 1 then 18 else 9) := by
      split_ifs with c
      · rw [c]; norm_num
      · have : (2 : ℝ) ≤ j := by exact_mod_cast (by omega : 2 ≤ j)
        rw [div_le_iff₀ (by linarith)]; linarith
    split_ifs at o ⊢ <;> linarith
theorem rest_small : rest 1 60 ≤ 1 := by simp only [rest, W]; norm_num
/-- One squaring doubles the relative difference, and its rounding adds a little. -/
theorem powers_near (n : ℕ) : ∀ (l h : ℤ) (c : ℝ), unit60 ≤ l → 0 ≤ c → c ≤ 2000 → 2 ^ n * (c + 4) ≤ 2004 → l ≤ h → ((h : ℝ) - l) * W ≤ c * l →
    ((high_power h n : ℝ) - low_power l n) * W ≤ (2 ^ n * (c + 4)) * low_power l n := by
  have hW := W_pos
  have w3 : (10 : ℝ) ^ 20 ≤ W := by unfold W; norm_num
  induction n with
  | zero => intro l h c p c0 _ _ _ q; rw [Nat.cast_zero, high_power_zero, low_power_zero]
            have : (0 : ℝ) ≤ l := by have := one_pos; exact_mod_cast (by omega : (0 : ℤ) ≤ l)
            nlinarith
  | succ n ih =>
    intro l h c p c0 c1 c2 le q; rw [high_power_succ, low_power_succ]
    have l0 : W ≤ (l : ℝ) := by rw [← one_real]; exact_mod_cast p
    have le' : (l : ℝ) ≤ h := by exact_mod_cast le
    have p1 := square_low l p
    have a := div_le (h * h) unit60 one_pos; have b := lt_div (l * l) unit60 one_pos; rw [square_real] at a b
    set L : ℤ := l * l / unit60 with hL
    have L0 : W ≤ (L : ℝ) := by rw [← one_real]; exact_mod_cast p1
    have mono : L ≤ h * h / unit60 + 1 := by
      have : l * l ≤ h * h := by have o := one_pos; nlinarith
      have := Int.ediv_le_ediv one_pos this; omega
    have two : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have c3 : 2 ^ n * (2 * c + 8) ≤ 2004 := by have e : (2 : ℝ) ^ (n + 1) * (c + 4) = 2 ^ n * (2 * c + 8) := by ring
                                               linarith
    have r := ih L (h * h / unit60 + 1) (2 * c + 4) p1 (by linarith) (by nlinarith) (by linarith) mono ?_
    · have e : (2 : ℝ) ^ (n + 1) * (c + 4) = 2 ^ n * (2 * c + 4 + 4) := by ring
      rw [e]; exact r
    · -- H = h / W and K = l / W are at least 1, and W (H - K) <= c K
      push_cast
      set K : ℝ := (l : ℝ) / W with hK
      set H : ℝ := (h : ℝ) / W with hH
      have K1 : 1 ≤ K := by rw [hK, le_div_iff₀ hW]; linarith
      have HK : K ≤ H := by rw [hK, hH]; gcongr
      have q' : (H - K) * W ≤ c * K := by
        have : (H - K) * W = ((h : ℝ) - l) := by rw [hH, hK]; field_simp
        rw [this, hK, ← mul_div_assoc, le_div_iff₀ hW]; exact q
      have small : H - K ≤ K := by nlinarith
      have s : (H - K) * W * (H + K) ≤ c * K * (2 * K + (H - K)) := by nlinarith
      have s2 : c * K * (H - K) * 1000 ≤ K ^ 2 := by
        have c4 : c * c * 1000 ≤ W := by nlinarith
        have : c * (H - K) * 1000 * W ≤ K * W := by
          have x := mul_le_mul_of_nonneg_left q' (by linarith : 0 ≤ c * 1000)
          have y := mul_le_mul_of_nonneg_right c4 (by linarith : 0 ≤ K)
          linarith
        have := le_of_mul_le_mul_right this hW
        nlinarith
      have t : W * H ^ 2 - W * K ^ 2 ≤ 2 * c * K ^ 2 + K ^ 2 / 1000 := by nlinarith
      have L1 : W * K ^ 2 ≤ (L : ℝ) + 1 := b.le
      nlinarith [mul_nonneg c0 (sq_nonneg K)]
theorem bounds_near (n m : ℤ) (hm : m ≠ 0) (h : ¬ far n m = true) : ((high_exp n m : ℝ) - low_exp n m) * W ≤ 1000 * low_exp n m := by
  obtain ⟨p0, p1⟩ := part_small n m hm h; have hW := W_pos
  have a := sums_near (part n m) p0 p1 60 1 le_rfl; rw [if_pos rfl] at a; have r := rest_small
  have l := low_sum_real (part n m) p0 60 1 Nat.one_pos; push_cast at a l
  have l0 : W ≤ (low_sum (part n m) 1 60 : ℝ) := by rw [← one_real]; exact_mod_cast l.1
  have o := exp_between n m hm h
  have le : low_sum (part n m) 1 60 ≤ high_sum (part n m + 1) 1 60 := by
    have g := high_sum_real (part n m + 1) (by omega) 60 1 Nat.one_pos; push_cast at g
    obtain ⟨x, y⟩ := part_real n m hm
    have p0' : (0 : ℝ) ≤ part n m := by exact_mod_cast p0
    have p1' : ((part n m + 1 : ℤ) : ℝ) / W ≤ 1 := by rw [div_le_one hW, ← one_real]; exact_mod_cast p1
    have l' := l.2.trans ((horner_low _ (by positivity) 60).trans (Real.exp_le_exp.2 (x.trans y)))
    push_cast at l' p1'
    have g' := l'.trans ((horner_high _ (by positivity) p1' 60 (by norm_num)).trans g.2)
    rw [div_le_div_iff_of_pos_right hW] at g'; exact_mod_cast g'
  have b := powers_near 5 (low_sum (part n m) 1 60) (high_sum (part n m + 1) 1 60) 21 l.1 (by norm_num) (by norm_num) (by norm_num) le (by nlinarith)
  unfold high_exp low_exp
  have k := (low_power_real 5 _ _ l.1 le_rfl).1
  have k' : (0 : ℝ) ≤ low_power (low_sum (part n m) 1 60) ((5 : ℕ) : ℤ) := by have := one_pos; exact_mod_cast (by omega : (0 : ℤ) ≤ low_power (low_sum (part n m) 1 60) ((5 : ℕ) : ℤ))
  push_cast at b k'; norm_num at b; nlinarith

/-- When the figures differ, a half lies between the numbers that they are nearest to, and so does the real one. -/
theorem open_close (n m a b : ℤ) (hm : m ≠ 0) (ha : 0 < a) (ha' : a ≤ 1000000000) (hb : 0 < b) (d : low_figure n m a b ≠ high_figure n m a b) :
    ∃ k : ℤ, |Real.tanh (((n : ℝ) / m) ^ 2) * a / b - ((k : ℝ) + 1 / 2)| ≤ 1 / 10 ^ 30 := by
  have w := between n m a b hm ha ha' hb
  by_cases h : far n m = true
  · exact absurd (by unfold low_figure high_figure; rw [if_pos h, if_pos h]) d
  · obtain ⟨l1, g1, l, g⟩ := exp_between n m hm h; have near := bounds_near n m hm h; have hW := W_pos
    unfold low_figure high_figure at d w; rw [if_neg h, if_neg h, figure_real _ a b l1 hb, figure_real _ a b g1 hb] at d w
    set L : ℝ := (low_exp n m : ℝ) / W with hL
    set H : ℝ := (high_exp n m : ℝ) / W with hH
    have L1 : 1 ≤ L := by rw [hL, le_div_iff₀ hW, one_mul, ← one_real]; exact_mod_cast l1
    have near' : (H - L) * W ≤ 1000 * L := by
      have : (H - L) * W = (high_exp n m : ℝ) - low_exp n m := by rw [hH, hL]; field_simp
      rw [this, hL, ← mul_div_assoc, le_div_iff₀ hW]; exact near
    have HL := l.trans g
    have a' : (0 : ℝ) < a := by exact_mod_cast ha
    have a1 : (a : ℝ) ≤ 1000000000 := by exact_mod_cast ha'
    have b1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    have low := scaled_le _ _ a b ha hb (under_two _ _ (by linarith) l); have high := scaled_le _ _ a b ha hb (under_two _ _ (Real.exp_pos _) g)
    rw [tanh_exp]; set E := Real.exp (2 * ((n : ℝ) / m) ^ 2)
    have L0 : 0 < L := by linarith
    have H0 : 0 < H := by linarith
    have b0 : (0 : ℝ) < b := by linarith
    -- the two ends are less than 10^-30 apart
    have gap : (1 - 2 / (H + 1)) * a / b - (1 - 2 / (L + 1)) * a / b ≤ 1 / 10 ^ 30 := by
      have e : (1 - 2 / (H + 1)) * a / b - (1 - 2 / (L + 1)) * a / b = 2 * (H - L) / ((H + 1) * (L + 1)) * (a / b) := by field_simp; ring
      have x : 2 * (H - L) / ((H + 1) * (L + 1)) ≤ 1000 / W := by rw [div_le_div_iff₀ (by positivity) hW]; nlinarith
      have x0 : 0 ≤ 2 * (H - L) / ((H + 1) * (L + 1)) := by have : 0 ≤ H - L := by linarith
                                                            positivity
      have y : (a : ℝ) / b ≤ 1000000000 := by rw [div_le_iff₀ (by linarith)]; nlinarith
      have z := mul_le_mul x y (by positivity) (by positivity)
      rw [e]; refine z.trans ?_; unfold W; norm_num
    have lt := lt_of_le_of_ne (w.1.trans w.2) d
    refine ⟨⌊(1 - 2 / (L + 1)) * a / b + 1 / 2⌋, ?_⟩
    have f1 := Int.lt_floor_add_one ((1 - 2 / (L + 1)) * a / b + 1 / 2)
    have f2 : ((⌊(1 - 2 / (L + 1)) * a / b + 1 / 2⌋ : ℝ)) + 1 ≤ (1 - 2 / (H + 1)) * a / b + 1 / 2 := by
      have : ⌊(1 - 2 / (L + 1)) * (a : ℝ) / b + 1 / 2⌋ + 1 ≤ ⌊(1 - 2 / (H + 1)) * (a : ℝ) / b + 1 / 2⌋ := lt
      exact le_trans (by exact_mod_cast this) (Int.floor_le _)
    rw [abs_le]; constructor <;> linarith

/-! ### The root -/
theorem up_to_real (a b d g u k : ℤ) (ha : 0 < a) (hb : 0 < b) (hg : 0 < g) (hu : 0 ≤ u) :
    up_to a b d g u k = true ↔ (k : ℝ) ≤ ((d : ℝ) / g - √((u : ℝ) / (g : ℝ) ^ 2)) / 2 * a / b + 1 / 2 := by
  have a' : (0 : ℝ) < a := by exact_mod_cast ha
  have b' : (0 : ℝ) < b := by exact_mod_cast hb
  have g' : (0 : ℝ) < g := by exact_mod_cast hg
  have u' : (0 : ℝ) ≤ u := by exact_mod_cast hu
  have s : √((u : ℝ) / (g : ℝ) ^ 2) = √u / g := by rw [Real.sqrt_div u', Real.sqrt_sq g'.le]
  have r : (a : ℝ) * √u = √(a * a * u) := by rw [Real.sqrt_mul (by positivity), Real.sqrt_mul_self a'.le]
  have t : ((turn a b d g k : ℤ) : ℝ) = a * d - (2 * k - 1) * (b * g) := by unfold turn; push_cast; ring
  have q : up_to a b d g u k = true ↔ √((a : ℝ) * a * u) ≤ (turn a b d g k : ℝ) := by
    rw [Real.sqrt_le_iff]; unfold up_to; rw [decide_eq_true_iff]
    constructor
    · rintro ⟨x, y⟩; exact ⟨by exact_mod_cast x, by rw [sq]; exact_mod_cast y⟩
    · rintro ⟨x, y⟩; rw [sq] at y; exact ⟨by exact_mod_cast x, by exact_mod_cast y⟩
  rw [q, ← r, t, s]
  have e : ((d : ℝ) / g - √u / g) / 2 * a / b + 1 / 2 = (a * d - a * √u + b * g) / (2 * (b * g)) := by field_simp
  rw [e, le_div_iff₀ (by positivity)]; constructor <;> intro h <;> nlinarith
theorem root_right (a b d g u k : ℤ) (ha : 0 < a) (hb : 0 < b) (hg : 0 < g) (hu : 0 ≤ u) :
    is_largest a b d g u k = true ↔ k = ⌊((d : ℝ) / g - √((u : ℝ) / (g : ℝ) ^ 2)) / 2 * a / b + 1 / 2⌋ := by
  unfold is_largest; rw [decide_eq_true_iff, up_to_real a b d g u k ha hb hg hu, up_to_real a b d g u (k + 1) ha hb hg hu, eq_comm (a := k), Int.floor_eq_iff, not_le]; push_cast; rfl
end Values
