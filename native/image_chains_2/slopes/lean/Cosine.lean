import Defs
import Asked
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Niven
import Mathlib.Tactic

/-! The proofs. `waves_sum`, `sine_low`, `sine_high` and `pi_near` are the texts of native/watershed_texts/lean/Logarithms.lean, which can't be used itself, as it
speaks of the statements of its own folder. -/
namespace Values
open Vox Real

/-! ### The series, and pi -/
theorem waves_sum (x : ℝ) (n : ℕ) (hx : |x| / (2 * n + 1) ≤ 1 / 2) :
    |∑ k ∈ Finset.range n, (-1) ^ k * x ^ (2 * k) / (2 * k).factorial - cos x| ≤ |x| ^ (2 * n) / (2 * n).factorial * 2 ∧
    |∑ k ∈ Finset.range n, (-1) ^ k * x ^ (2 * k + 1) / (2 * k + 1).factorial - sin x| ≤ |x| ^ (2 * n) / (2 * n).factorial * 2 := by
  have hn : ‖(x : ℂ) * Complex.I‖ = |x| := by simp
  have b := Complex.exp_bound' (x := x * Complex.I) (n := 2 * n) (by rw [hn]; push_cast; exact hx)
  rw [hn] at b
  have hp (k : ℕ) : Complex.I ^ (2 * k) = (((-1 : ℝ) ^ k : ℝ) : ℂ) ∧ Complex.I ^ (2 * k + 1) = (((-1 : ℝ) ^ k : ℝ) : ℂ) * Complex.I := by
    rw [pow_succ, pow_mul, Complex.I_sq]; push_cast; exact ⟨rfl, rfl⟩
  have hs : ∑ m ∈ Finset.range (2 * n), ((x : ℂ) * Complex.I) ^ m / m.factorial =
      ((∑ k ∈ Finset.range n, (-1) ^ k * x ^ (2 * k) / (2 * k).factorial : ℝ) : ℂ) +
      ((∑ k ∈ Finset.range n, (-1) ^ k * x ^ (2 * k + 1) / (2 * k + 1).factorial : ℝ) : ℂ) * Complex.I := by
    clear b hx
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ,
        mul_pow, mul_pow, (hp n).1, (hp n).2]
      push_cast; ring
  rw [hs, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at b
  have c := (Complex.abs_re_le_norm _).trans b
  have d := (Complex.abs_im_le_norm _).trans b
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_im,
    Complex.add_im, Complex.mul_im, mul_zero, mul_one, sub_zero, add_zero, zero_add] at c d
  exact ⟨by rw [abs_sub_comm]; exact c, by rw [abs_sub_comm]; exact d⟩
theorem sine_low : 0 < sin 3.14159265358979323846264338327950288419716939937510 := by
  have s := (waves_sum 3.14159265358979323846264338327950288419716939937510 34 (by rw [abs_of_pos (by norm_num)]; norm_num)).2
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 3.14159265358979323846264338327950288419716939937510)] at s
  have r : 4 / 10 ^ 50 / 10 ≤ ∑ k ∈ Finset.range 34, (-1) ^ k * (3.14159265358979323846264338327950288419716939937510 : ℝ) ^ (2 * k + 1) / (2 * k + 1).factorial := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have t : (3.14159265358979323846264338327950288419716939937510 : ℝ) ^ (2 * 34) / (2 * 34).factorial * 2 ≤ 1 / 10 ^ 52 := by norm_num [Nat.factorial]
  rw [abs_le] at s; linarith [s.1, s.2]
theorem sine_high : sin 3.14159265358979323846264338327950288419716939937511 < 0 := by
  have s := (waves_sum 3.14159265358979323846264338327950288419716939937511 34 (by rw [abs_of_pos (by norm_num)]; norm_num)).2
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 3.14159265358979323846264338327950288419716939937511)] at s
  have r : ∑ k ∈ Finset.range 34, (-1) ^ k * (3.14159265358979323846264338327950288419716939937511 : ℝ) ^ (2 * k + 1) / (2 * k + 1).factorial ≤ - (4 / 10 ^ 50 / 100) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have t : (3.14159265358979323846264338327950288419716939937511 : ℝ) ^ (2 * 34) / (2 * 34).factorial * 2 ≤ 1 / 10 ^ 52 := by norm_num [Nat.factorial]
  rw [abs_le] at s; linarith [s.1, s.2]
theorem pi_near : 3.14159265358979323846264338327950288419716939937510 < π ∧ π < 3.14159265358979323846264338327950288419716939937511 := by
  have g := pi_gt_d20; have l := pi_lt_d20
  constructor
  · by_contra h; push Not at h
    have := sin_nonpos_of_nonpos_of_neg_pi_le (x := π - 3.14159265358979323846264338327950288419716939937510) (by linarith) (by linarith)
    rw [sin_pi_sub] at this; linarith [sine_low]
  · by_contra h; push Not at h
    have := sin_nonneg_of_nonneg_of_le_pi (x := π - 3.14159265358979323846264338327950288419716939937511) (by linarith) (by linarith)
    rw [sin_pi_sub] at this; linarith [sine_high]

/-! ### The sum that is worked out from its last term on -/
/-- The sum of the definition without rounding. -/
noncomputable def nested (v : ℝ) : ℕ → ℕ → ℝ
  | _, 0 => 1
  | j, n + 1 => 1 - v / ((2 * j + 1) * (2 * j + 2)) * nested v (j + 1) n
theorem nested_sum (v : ℝ) (n : ℕ) : ∀ j : ℕ, nested v j n = ∑ k ∈ Finset.range (n + 1), (-1) ^ k * v ^ k * ((2 * j).factorial / (2 * j + 2 * k).factorial : ℝ) := by
  induction n with
  | zero => intro j; have := Nat.factorial_ne_zero (2 * j); simp [nested, this]
  | succ n ih =>
    intro j
    have f0 (m : ℕ) : ((m.factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
    have e : (((2 * (j + 1)).factorial : ℕ) : ℝ) = (2 * j + 2) * (2 * j + 1) * ((2 * j).factorial : ℕ) := by
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have p1 : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
    have p2 : (2 * (j : ℝ) + 2) ≠ 0 := by positivity
    rw [nested, ih (j + 1), Finset.sum_range_succ' _ (n + 1), Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [e, show 2 * j + 2 * (k + 1) = 2 * (j + 1) + 2 * k by ring]
      have := f0 (2 * (j + 1) + 2 * k)
      field_simp; ring
    · have := f0 (2 * j); simp [this]
theorem nested_cos (x : ℝ) (n : ℕ) : nested (x ^ 2) 0 n = ∑ k ∈ Finset.range (n + 1), (-1) ^ k * x ^ (2 * k) / (2 * k).factorial := by
  rw [nested_sum]; refine Finset.sum_congr rfl fun k _ => ?_
  simp [pow_mul, div_eq_mul_inv]
theorem nested_small (v : ℝ) (v0 : 0 ≤ v) (v1 : v ≤ 4.4) (n : ℕ) : ∀ j : ℕ, 1 ≤ j → |nested v j n| ≤ 2 := by
  induction n with
  | zero => intro j _; simp [nested]
  | succ n ih =>
    intro j hj
    have i := ih (j + 1) (by omega)
    have j1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have q : (12 : ℝ) ≤ (2 * j + 1) * (2 * j + 2) := by nlinarith
    have d : v / ((2 * j + 1) * (2 * j + 2)) ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    have d0 : 0 ≤ v / ((2 * (j : ℝ) + 1) * (2 * j + 2)) := by positivity
    rw [nested]; rw [abs_le] at i ⊢; constructor <;> nlinarith [i.1, i.2]

/-! ### With rounding, in units of 1 / 10^60 -/
noncomputable def W : ℝ := 10 ^ 60
theorem W_pos : 0 < W := by unfold W; positivity
theorem unit_real : ((unit_60 : ℤ) : ℝ) = W := by unfold unit_60 W; norm_num
theorem floor_near (a b : ℤ) (h : 0 < b) : |((a / b : ℤ) : ℝ) - (a : ℝ) / b| ≤ 1 := by
  have hb : (0 : ℝ) < b := by exact_mod_cast h
  have e : ((a / b : ℤ) : ℝ) * b + ((a % b : ℤ) : ℝ) = a := by exact_mod_cast (by linarith [Int.mul_ediv_add_emod a b, mul_comm b (a / b)] : a / b * b + a % b = a)
  have r0 : (0 : ℝ) ≤ ((a % b : ℤ) : ℝ) := by exact_mod_cast Int.emod_nonneg a h.ne'
  have r1 : ((a % b : ℤ) : ℝ) ≤ b := by exact_mod_cast (Int.emod_lt_of_pos a h).le
  have f : ((a / b : ℤ) : ℝ) - (a : ℝ) / b = - (((a % b : ℤ) : ℝ) / b) := by field_simp; linarith
  rw [f, abs_neg, abs_of_nonneg (by positivity), div_le_one hb]; exact r1
/-- One term: `a` stands for the number behind it, which is `r` without rounding. -/
theorem term_near (w a q : ℤ) (v r D E : ℝ) (q0 : 0 < q) (v0 : 0 ≤ v) (v1 : v ≤ 4.4) (hw : |(w : ℝ) / W - v| ≤ D) (D1 : D ≤ 1) (r2 : |r| ≤ 2) (E0 : 0 ≤ E) (ha : |(a : ℝ) / W - r| ≤ E) :
    |((unit_60 - w * a / (q * unit_60) : ℤ) : ℝ) / W - (1 - v / q * r)| ≤ (2 * D + 5.4 * E) / q + 1 / W := by
  have hW := W_pos
  have uq : 0 < q * unit_60 := by unfold unit_60; positivity
  have hq : (0 : ℝ) < q := by exact_mod_cast q0
  have f := floor_near (w * a) (q * unit_60) uq
  set F : ℝ := ((w * a / (q * unit_60) : ℤ) : ℝ)
  push_cast at f ⊢; rw [unit_real] at f ⊢
  have D0 : 0 ≤ D := (abs_nonneg _).trans hw
  have g : |(w : ℝ) / W * (a / W) - v * r| ≤ 2 * D + 5.4 * E := by
    have e : (w : ℝ) / W * (a / W) - v * r = ((w : ℝ) / W - v) * r + ((w : ℝ) / W - v) * (a / W - r) + v * (a / W - r) := by ring
    rw [e]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg v0]
    have a1 := mul_le_mul hw r2 (abs_nonneg _) D0
    have a2 := mul_le_mul hw ha (abs_nonneg _) D0
    have a3 := mul_le_mul v1 ha (abs_nonneg _) (by norm_num)
    have a4 := mul_le_mul_of_nonneg_right D1 E0
    linarith
  have e : (W - F) / W - (1 - v / q * r) = -(((w : ℝ) / W * (a / W) - v * r) / q) - (F - (w : ℝ) * a / (q * W)) / W := by field_simp; ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg, abs_div, abs_div, abs_of_pos hq, abs_of_pos hW]
  exact add_le_add (div_le_div_of_nonneg_right g hq.le) (div_le_div_of_nonneg_right f hW.le)
theorem sum_step (w j : ℤ) (n : ℕ) : cosine_sum w j (n + 1 : ℕ) = unit_60 - w * cosine_sum w (j + 1) n / ((2 * j + 1) * (2 * j + 2) * unit_60) := by
  rw [cosine_sum, dif_neg (by push_cast; omega)]; push_cast; rw [add_sub_cancel_right]
theorem sum_none (w j : ℤ) : cosine_sum w j (0 : ℕ) = unit_60 := by rw [cosine_sum, dif_pos (by simp)]
theorem sum_near (w : ℤ) (v : ℝ) (v0 : 0 ≤ v) (v1 : v ≤ 4.4) (hw : |(w : ℝ) / W - v| ≤ 1 / 10 ^ 45) (n : ℕ) :
    ∀ j : ℕ, 1 ≤ j → |((cosine_sum w j n : ℤ) : ℝ) / W - nested v j n| ≤ 1 / 10 ^ 44 := by
  induction n with
  | zero => intro j _; rw [sum_none, unit_real, nested, div_self W_pos.ne']; norm_num
  | succ n ih =>
    intro j hj
    have i := ih (j + 1) (by omega)
    have j1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have t := term_near w (cosine_sum w ((j + 1 : ℕ) : ℤ) n) ((2 * j + 1) * (2 * j + 2)) v (nested v (j + 1) n) _ _ (by positivity) v0 v1 hw (by norm_num) (nested_small v v0 v1 n (j + 1) (by omega)) (by positivity) i
    rw [sum_step, nested]; push_cast at t ⊢
    refine t.trans ?_
    have q : (12 : ℝ) ≤ (2 * j + 1) * (2 * j + 2) := by nlinarith
    have m : (2 * (1 / 10 ^ 45) + 5.4 * (1 / 10 ^ 44) : ℝ) / ((2 * j + 1) * (2 * j + 2)) ≤ (2 * (1 / 10 ^ 45) + 5.4 * (1 / 10 ^ 44)) / 12 := div_le_div_of_nonneg_left (by positivity) (by norm_num) q
    unfold W; refine (add_le_add_left m _).trans ?_; norm_num

/-! ### The cosine of a latitude -/
/-- Twice the latitude of `n / m` degrees. -/
noncomputable def twice (n m : ℤ) : ℝ := (n : ℝ) / m * π / 90
theorem ratio_range (n m : ℤ) (h0 : 1 ≤ m) (h : -60 * m ≤ n) (h' : n ≤ 60 * m) : |(n : ℝ) / m| ≤ 60 := by
  have k : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  rw [abs_div, abs_of_pos k, div_le_iff₀ k, abs_le]; constructor <;> push_cast [← Int.cast_le (R := ℝ)] at * <;> linarith
theorem twice_range (n m : ℤ) (h0 : 1 ≤ m) (h : -60 * m ≤ n) (h' : n ≤ 60 * m) : |twice n m| ≤ 2.1 ∧ twice n m ^ 2 ≤ 4.4 := by
  have p := pi_near; have p0 := pi_pos
  have a := ratio_range n m h0 h h'
  have b : |twice n m| ≤ 2.0944 := by
    unfold twice; rw [abs_div, abs_mul, abs_of_pos p0, abs_of_pos (by norm_num : (0 : ℝ) < 90), div_le_iff₀ (by norm_num)]
    calc |(n : ℝ) / m| * π ≤ 60 * 3.1416 := mul_le_mul a (by linarith [p.2]) p0.le (by norm_num)
      _ ≤ _ := by norm_num
  refine ⟨by linarith, ?_⟩
  rw [← sq_abs]; nlinarith [abs_nonneg (twice n m)]
theorem turn_near (n m : ℤ) (h0 : 1 ≤ m) (h : -60 * m ≤ n) (h' : n ≤ 60 * m) : |((turn_squared n m : ℤ) : ℝ) / W - twice n m ^ 2| ≤ 1 / 10 ^ 45 := by
  have hW := W_pos; have p := pi_near
  have k : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have r0 : 0 < m * m * (right_angle * right_angle) := by have : 0 < m := by omega
                                                          unfold right_angle; positivity
  have fl := floor_near (n * n * (pi_50 * pi_50) * unit_60) (m * m * (right_angle * right_angle)) r0
  have e : ((n * n * (pi_50 * pi_50) * unit_60 : ℤ) : ℝ) / ((m * m * (right_angle * right_angle) : ℤ) : ℝ) = ((n : ℝ) / m) ^ 2 * 3.14159265358979323846264338327950288419716939937510 ^ 2 / 90 ^ 2 * W := by
    push_cast; rw [unit_real]; unfold pi_50 right_angle; field_simp; norm_num; ring
  rw [e] at fl
  set F : ℝ := ((turn_squared n m : ℤ) : ℝ) with hF
  set q : ℝ := (n : ℝ) / m with hq
  have fl : |F - q ^ 2 * 3.14159265358979323846264338327950288419716939937510 ^ 2 / 90 ^ 2 * W| ≤ 1 := fl
  have a : q ^ 2 ≤ 60 ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (ratio_range n m h0 h h') 2
  have s : π ^ 2 - 3.14159265358979323846264338327950288419716939937510 ^ 2 ≤ 7 / 10 ^ 50 := by nlinarith [p.1, p.2]
  have s0 : 0 ≤ π ^ 2 - 3.14159265358979323846264338327950288419716939937510 ^ 2 := by nlinarith [p.1]
  have d : F / W - twice n m ^ 2 = (F - q ^ 2 * 3.14159265358979323846264338327950288419716939937510 ^ 2 / 90 ^ 2 * W) / W
      - q ^ 2 * (π ^ 2 - 3.14159265358979323846264338327950288419716939937510 ^ 2) / 90 ^ 2 := by unfold twice; rw [← hq]; field_simp; ring
  rw [d]; refine (abs_sub _ _).trans ?_
  rw [abs_div, abs_of_pos hW, abs_of_nonneg (by positivity : 0 ≤ q ^ 2 * (π ^ 2 - 3.14159265358979323846264338327950288419716939937510 ^ 2) / 90 ^ 2)]
  have g1 := div_le_div_of_nonneg_right fl hW.le
  have g2 : q ^ 2 * (π ^ 2 - 3.14159265358979323846264338327950288419716939937510 ^ 2) / 90 ^ 2 ≤ 60 ^ 2 * (7 / 10 ^ 50) / 90 ^ 2 :=
    div_le_div_of_nonneg_right (mul_le_mul a s s0 (by norm_num)) (by norm_num)
  refine (add_le_add g1 g2).trans ?_; unfold W; norm_num
theorem cos_near (n m : ℤ) (h0 : 1 ≤ m) (h : -60 * m ≤ n) (h' : n ≤ 60 * m) : |((cosine_sum (turn_squared n m) 0 30 : ℤ) : ℝ) / W - cos (twice n m)| ≤ 1 / 10 ^ 41 := by
  obtain ⟨r1, r2⟩ := twice_range n m h0 h h'
  have v0 := sq_nonneg (twice n m)
  have w := turn_near n m h0 h h'
  have s := sum_near _ _ v0 r2 w 29 1 le_rfl
  have t := term_near (turn_squared n m) _ 2 (twice n m ^ 2) (nested (twice n m ^ 2) 1 29) _ _ (by norm_num) v0 r2 w (by norm_num) (nested_small _ v0 r2 29 1 le_rfl) (by positivity) s
  have e := sum_step (turn_squared n m) 0 29
  have o := nested_cos (twice n m) 30
  have b := (waves_sum (twice n m) 31 (by push_cast; rw [div_le_iff₀ (by norm_num)]; linarith)).1
  have u : |twice n m| ^ (2 * 31) / (2 * 31).factorial * 2 ≤ 1 / 10 ^ 50 := by
    have := pow_le_pow_left₀ (abs_nonneg _) r1 (2 * 31)
    have := div_le_div_of_nonneg_right this (by positivity : (0 : ℝ) ≤ ((2 * 31).factorial : ℕ))
    refine (mul_le_mul_of_nonneg_right this (by norm_num)).trans ?_; norm_num [Nat.factorial]
  have nn : nested (twice n m ^ 2) 0 30 = 1 - twice n m ^ 2 / 2 * nested (twice n m ^ 2) 1 29 := by rw [nested]; norm_num
  rw [← o, nn] at b
  have e' : cosine_sum (turn_squared n m) 0 30 = unit_60 - turn_squared n m * cosine_sum (turn_squared n m) ((1 : ℕ) : ℤ) ((29 : ℕ) : ℤ) / (2 * unit_60) := by
    have := e; norm_num at this ⊢; exact this
  rw [e']
  have z := abs_sub_le (((unit_60 - turn_squared n m * cosine_sum (turn_squared n m) ((1 : ℕ) : ℤ) ((29 : ℕ) : ℤ) / (2 * unit_60) : ℤ) : ℝ) / W) (1 - twice n m ^ 2 / 2 * nested (twice n m ^ 2) 1 29) (cos (twice n m))
  refine z.trans ((add_le_add (by push_cast at t ⊢; exact t) (b.trans u)).trans ?_)
  unfold W; norm_num

/-! ### The square of the cosine -/
/-- Half of `twice`. -/
noncomputable def lat (n m : ℤ) : ℝ := (n : ℝ) / m * (π / 180)
theorem lat_twice (n m : ℤ) : 2 * lat n m = twice n m := by unfold lat twice; ring
theorem square_twice (n m : ℤ) : cos (lat n m) ^ 2 = (1 + cos (twice n m)) / 2 := by rw [← lat_twice, cos_two_mul]; ring
theorem lat_range (n m : ℤ) (h0 : 1 ≤ m) (h : -60 * m ≤ n) (h' : n ≤ 60 * m) : 1 / 2 ≤ cos (lat n m) := by
  have p0 := pi_pos
  have b : |lat n m| ≤ π / 3 := by
    unfold lat; rw [abs_mul, abs_of_pos (by positivity : 0 < π / 180)]
    have := mul_le_mul_of_nonneg_right (ratio_range n m h0 h h') (by positivity : 0 ≤ π / 180)
    linarith
  rw [← cos_abs, ← cos_pi_div_three]
  exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) b
theorem lat_pos (n m : ℤ) (h0 : 1 ≤ m) (h : -60 * m ≤ n) (h' : n ≤ 60 * m) : 0 < cos (lat n m) := by linarith [lat_range n m h0 h h']
/-- The bounds of the definition are bounds, above 0, and close to each other. -/
theorem parts_near (n m : ℤ) (h0 : 1 ≤ m) (h : -60 * m ≤ n) (h' : n ≤ 60 * m) :
    0 < whole ∧ 0 < (low_part n m : ℝ) / whole ∧ (low_part n m : ℝ) / whole ≤ cos (lat n m) ^ 2 ∧ cos (lat n m) ^ 2 ≤ (high_part n m : ℝ) / whole ∧
      (high_part n m : ℝ) / whole - (low_part n m : ℝ) / whole ≤ 1 / 10 ^ 30 := by
  have hW := W_pos
  have lo : (low_part n m : ℝ) = W + (cosine_sum (turn_squared n m) 0 30 : ℤ) - 10 ^ 20 := by unfold low_part; push_cast; rw [unit_real]; unfold margin; norm_num
  have hi : (high_part n m : ℝ) = W + (cosine_sum (turn_squared n m) 0 30 : ℤ) + 10 ^ 20 := by unfold high_part; push_cast; rw [unit_real]; unfold margin; norm_num
  have w : (whole : ℝ) = 2 * W := by unfold whole; push_cast; rw [unit_real]
  have w0 : 0 < whole := by unfold whole unit_60; norm_num
  have c := cos_near n m h0 h h'; have q := lat_range n m h0 h h'
  have c4 : 1 / 4 ≤ cos (lat n m) ^ 2 := by nlinarith
  rw [square_twice] at c4 ⊢
  set A : ℝ := ((cosine_sum (turn_squared n m) 0 30 : ℤ) : ℝ)
  have el : (W + A - 10 ^ 20) / (2 * W) = (1 + A / W) / 2 - 1 / (2 * 10 ^ 40) := by unfold W; field_simp
  have eh : (W + A + 10 ^ 20) / (2 * W) = (1 + A / W) / 2 + 1 / (2 * 10 ^ 40) := by unfold W; field_simp
  rw [lo, hi, w, el, eh]; rw [abs_le] at c
  have t : (1 : ℝ) / 10 ^ 41 ≤ 1 / (2 * 10 ^ 40) := by norm_num
  have t3 : 2 * ((1 : ℝ) / (2 * 10 ^ 40)) ≤ 1 / 10 ^ 30 := by norm_num
  have t4 : (1 : ℝ) / 10 ^ 30 < 1 / 4 := by norm_num
  exact ⟨w0, by linarith [c.1, c.2], by linarith [c.1, c.2], by linarith [c.1, c.2], by linarith⟩

/-! ### The slope -/
noncomputable def span (per degree : ℤ) : ℝ := 2 * (degree : ℝ) / (1000 * (per : ℝ))
noncomputable def space (y per degree top under : ℤ) : ℝ := (top : ℝ) / (under : ℝ) * span per degree ^ 2 - (y : ℝ) ^ 2
/-- What the definition asks of a bound. -/
theorem reach_is (p a x y per degree top under : ℤ) (a0 : 0 < a) (h1 : 1 ≤ per) (h2 : 1 ≤ under) :
    reaches p a x y per degree top under = true ↔ (p : ℝ) / a * space y per degree top under ≤ (x : ℝ) ^ 2 := by
  have a' : (0 : ℝ) < a := by exact_mod_cast a0
  have k : (0 : ℝ) < per := by exact_mod_cast (by omega : 0 < per)
  have u : (0 : ℝ) < under := by exact_mod_cast (by omega : 0 < under)
  have n : (0 : ℝ) < under * (1000 * per) ^ 2 := by positivity
  unfold reaches room across; rw [decide_eq_true_iff]
  have e : (p : ℝ) / a * space y per degree top under * (a * (under * (1000 * per) ^ 2)) = p * (top * (2 * degree * (2 * degree)) - y * y * (under * (1000 * per * (1000 * per)))) := by
    unfold space span; field_simp
  have g : (x : ℝ) ^ 2 * (a * (under * (1000 * per) ^ 2)) = x * x * (under * (1000 * per * (1000 * per))) * a := by ring
  rw [← mul_le_mul_iff_left₀ (mul_pos a' n), e, g]; norm_cast
/-- What the rule asks of the real slope. -/
theorem slope_is (c s x y t : ℝ) (c0 : 0 < c) (s0 : 0 < s) : t ≤ (x / (s * c)) ^ 2 + (y / s) ^ 2 ↔ c ^ 2 * (t * s ^ 2 - y ^ 2) ≤ x ^ 2 := by
  have n : 0 < s ^ 2 * c ^ 2 := by positivity
  rw [← mul_le_mul_iff_left₀ n]
  have e : ((x / (s * c)) ^ 2 + (y / s) ^ 2) * (s ^ 2 * c ^ 2) = x ^ 2 + y ^ 2 * c ^ 2 := by field_simp
  rw [e]; constructor <;> intro h <;> linarith
theorem span_pos (per degree : ℤ) (h : 1 ≤ per) (h' : 1 ≤ degree) : 0 < span per degree := by
  have k : (0 : ℝ) < per := by exact_mod_cast (by omega : 0 < per)
  have d : (0 : ℝ) < degree := by exact_mod_cast (by omega : 0 < degree)
  unfold span; positivity
theorem both_reach (l c h K X : ℝ) (a : l ≤ c) (b : c ≤ h) (p : l * K ≤ X) (q : h * K ≤ X) : c * K ≤ X := by
  rcases le_total 0 K with k | k
  · exact (mul_le_mul_of_nonneg_right b k).trans q
  · exact (mul_le_mul_of_nonpos_right a k).trans p
theorem none_reach (l c h K X : ℝ) (a : l ≤ c) (b : c ≤ h) (p : X < l * K) (q : X < h * K) : X < c * K := by
  rcases le_total 0 K with k | k
  · exact p.trans_le (mul_le_mul_of_nonneg_right a k)
  · exact q.trans_le (mul_le_mul_of_nonpos_right b k)
theorem one_reaches (l c h K X : ℝ) (l0 : 0 < l) (X0 : 0 ≤ X) (a : l ≤ c) (b : c ≤ h) (d : ¬ (l * K ≤ X ↔ h * K ≤ X)) : 0 < K ∧ |X / K - c| ≤ h - l := by
  have lh := a.trans b
  have k : 0 < K := by
    by_contra n; push Not at n
    have p : l * K ≤ 0 := mul_nonpos_of_nonneg_of_nonpos l0.le n
    have q : h * K ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (l0.le.trans lh) n
    exact d ⟨fun _ => q.trans X0, fun _ => p.trans X0⟩
  have m := mul_le_mul_of_nonneg_right lh k.le
  have p : l * K ≤ X := by by_contra n; exact d ⟨fun z => absurd z n, fun z => absurd (m.trans z) n⟩
  have q : X < h * K := by by_contra n; exact d ⟨fun _ => not_lt.1 n, fun _ => p⟩
  have p' : l ≤ X / K := (le_div_iff₀ k).2 p
  have q' : X / K ≤ h := (div_le_iff₀ k).2 q.le
  exact ⟨k, abs_le.2 ⟨by linarith, by linarith⟩⟩
/-- What the definition answers, in real numbers. -/
theorem decided_is (n m x y per degree top under : ℤ) (h0 : 1 ≤ m) (h : -60 * m ≤ n) (h' : n ≤ 60 * m) (h1 : 1 ≤ per) (h2 : 1 ≤ under) :
    let l := (low_part n m : ℝ) / whole; let g := (high_part n m : ℝ) / whole; let K := space y per degree top under; let X := (x : ℝ) ^ 2
    let d := decided n m x y per degree top under
    (d = 1 → l * K ≤ X ∧ g * K ≤ X) ∧ (d = 0 → X < l * K ∧ X < g * K) ∧ (d ≠ 1 → d ≠ 0 → ¬ (l * K ≤ X ↔ g * K ≤ X)) := by
  intro l g K X d
  have w := (parts_near n m h0 h h').1
  have a := reach_is (low_part n m) (whole) x y per degree top under w h1 h2
  have b := reach_is (high_part n m) (whole) x y per degree top under w h1 h2
  have e : d = decided n m x y per degree top under := rfl
  unfold decided at e; simp only [a, b] at e
  by_cases p : l * K ≤ X <;> by_cases q : g * K ≤ X
  · rw [if_pos p, if_pos q] at e; rw [e]; exact ⟨fun _ => ⟨p, q⟩, fun z => absurd z (by norm_num), fun z => absurd rfl z⟩
  · rw [if_pos p, if_neg q] at e; rw [e]; exact ⟨fun z => absurd z (by norm_num), fun z => absurd z (by norm_num), fun _ _ z => q (z.1 p)⟩
  · rw [if_neg p, if_pos q] at e; rw [e]; exact ⟨fun z => absurd z (by norm_num), fun z => absurd z (by norm_num), fun _ _ z => p (z.2 q)⟩
  · rw [if_neg p, if_neg q] at e; rw [e]; exact ⟨fun z => absurd z (by norm_num), fun _ => ⟨not_le.1 p, not_le.1 q⟩, fun _ z => absurd rfl z⟩

/-! ### No fraction but at the seven latitudes, by the theorem of Niven -/
theorem square_no_fraction (n m : ℤ) (h0 : 1 ≤ m) (h : -60 * m ≤ n) (h' : n ≤ 60 * m) (s : ¬ Asked.listed n m) (q : ℚ) : cos (lat n m) ^ 2 ≠ (q : ℝ) := by
  intro e
  have p0 := pi_pos
  have k : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have a := ratio_range n m h0 h h'
  have t : |twice n m| = |(n : ℝ) / m| / 90 * π := by unfold twice; rw [abs_div, abs_mul, abs_of_pos p0, abs_of_pos (by norm_num : (0 : ℝ) < 90)]; ring
  have o := niven_angle_eq (θ := |twice n m|) ⟨|(n : ℚ) / m| / 90, by rw [t]; push_cast; ring⟩
    ⟨2 * q - 1, by rw [cos_abs]; push_cast; rw [← e, square_twice]; ring⟩
    ⟨abs_nonneg _, by rw [t]; nlinarith [abs_nonneg ((n : ℝ) / m)]⟩
  have r (z : ℤ) (g : |(n : ℝ) / m| / 90 * π = (z : ℝ) / 90 * π) : n = z * m ∨ n = -z * m := by
    have := mul_right_cancel₀ p0.ne' g
    have := (div_left_inj' (by norm_num : (90 : ℝ) ≠ 0)).1 this
    rw [abs_div, abs_of_pos k, div_eq_iff k.ne'] at this
    have : |n| = z * m := by exact_mod_cast this
    rcases abs_cases n with ⟨c, _⟩ | ⟨c, _⟩
    · left; linarith
    · right; linarith
  rw [t] at o; unfold Asked.listed at s
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at o
  rcases o with o | o | o | o | o
  · have := r 0 (by rw [o]; simp); omega
  · have := r 30 (by rw [o]; push_cast; ring); omega
  · have := r 45 (by rw [o]; push_cast; ring); omega
  · have := r 60 (by rw [o]; push_cast; ring); omega
  · have : |(n : ℝ) / m| / 90 = 1 := mul_right_cancel₀ p0.ne' (by rw [o, one_mul])
    rw [div_eq_one_iff_eq (by norm_num)] at this; linarith
/-- K is a fraction. -/
theorem space_fraction (y per degree top under : ℤ) : ∃ q : ℚ, space y per degree top under = (q : ℝ) :=
  ⟨(top : ℚ) / under * (2 * degree / (1000 * per)) ^ 2 - y ^ 2, by unfold space span; push_cast; ring⟩
/-- So both sides of the test are the same only when both are 0. -/
theorem sides_differ (n m x y per degree top under : ℤ) (h0 : 1 ≤ m) (h : -60 * m ≤ n) (h' : n ≤ 60 * m) (s : ¬ Asked.listed n m)
    (e : cos (lat n m) ^ 2 * space y per degree top under = (x : ℝ) ^ 2) : space y per degree top under = 0 ∧ x = 0 := by
  obtain ⟨q, k⟩ := space_fraction y per degree top under
  by_cases z : space y per degree top under = 0
  · rw [z, mul_zero] at e; exact ⟨z, by exact_mod_cast pow_eq_zero_iff (two_ne_zero) |>.1 e.symm⟩
  · exfalso; refine square_no_fraction n m h0 h h' s ((x : ℚ) ^ 2 / q) ?_
    rw [eq_div_of_mul_eq z e, k]; push_cast; rfl
theorem closer (n m x y per degree top under : ℤ) (h0 : 1 ≤ m) (h : -60 * m ≤ n) (h' : n ≤ 60 * m) (s : ¬ Asked.listed n m) : ∃ d : ℝ, 0 < d ∧
    ∀ l g : ℝ, l ≤ cos (lat n m) ^ 2 → cos (lat n m) ^ 2 ≤ g → g - l < d → (l * space y per degree top under ≤ (x : ℝ) ^ 2 ↔ g * space y per degree top under ≤ (x : ℝ) ^ 2) := by
  set K := space y per degree top under with hK
  set c := cos (lat n m) ^ 2
  by_cases z : K = 0
  · exact ⟨1, one_pos, fun l g _ _ _ => by rw [z, mul_zero, mul_zero]⟩
  have n : c * K - (x : ℝ) ^ 2 ≠ 0 := fun e => z (sides_differ n m x y per degree top under h0 h h' s (sub_eq_zero.1 e)).1
  have k0 : 0 < |K| := abs_pos.2 z
  refine ⟨|c * K - (x : ℝ) ^ 2| / |K|, div_pos (abs_pos.2 n) k0, fun l g a b w => ?_⟩
  have w' : (g - l) * |K| < |c * K - (x : ℝ) ^ 2| := (lt_div_iff₀ k0).1 w
  have m1 : |(c - l) * K| ≤ (g - l) * |K| := by rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ c - l)]; exact mul_le_mul_of_nonneg_right (by linarith) k0.le
  have m2 : |(g - c) * K| ≤ (g - l) * |K| := by rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ g - c)]; exact mul_le_mul_of_nonneg_right (by linarith) k0.le
  rw [abs_le] at m1 m2
  rcases lt_or_gt_of_ne n with v | v
  · rw [abs_of_neg v] at w'; exact ⟨fun _ => by linarith [m2.2], fun _ => by linarith [m1.1]⟩
  · rw [abs_of_pos v] at w'; exact ⟨fun j => by linarith [m1.2], fun j => by linarith [m2.1]⟩
end Values
