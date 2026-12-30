import Asked
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Niven
import Mathlib.Tactic

/-! The proofs about the cosine and the column of ../bounds_spec.ml. Up to `sum_near` it is the text of native/image_chains_2/slopes/lean/Cosine.lean, which is about the same series
for twice a latitude in billionths of a degree. -/
namespace Pet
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
  rw [cosine_sum, if_neg (by simp)]; push_cast; rw [add_sub_cancel_right]
theorem sum_none (w j : ℤ) : cosine_sum w j (0 : ℕ) = unit_60 := by rw [cosine_sum, if_pos (by simp)]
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
/-- The latitude as an angle. -/
noncomputable def angle (y u : ℤ) : ℝ := (y : ℝ) / u * (π / 180)
theorem angle_range (y u : ℤ) (h : |(y : ℝ) / u| ≤ 60) : |angle y u| ≤ 1.05 ∧ angle y u ^ 2 ≤ 4.4 := by
  have p := pi_near; have p0 := pi_pos
  have b : |angle y u| ≤ 1.05 := by
    unfold angle; rw [abs_mul, abs_of_pos (by positivity : 0 < π / 180)]
    calc |(y : ℝ) / u| * (π / 180) ≤ 60 * (3.1416 / 180) := mul_le_mul h (by linarith [p.2]) (by positivity) (by norm_num)
      _ ≤ _ := by norm_num
  refine ⟨b, ?_⟩
  rw [← sq_abs]; nlinarith [abs_nonneg (angle y u)]
theorem turn_near (y u : ℤ) (u0 : 1 ≤ u) (h : |(y : ℝ) / u| ≤ 60) : |((angle_squared y u : ℤ) : ℝ) / W - angle y u ^ 2| ≤ 1 / 10 ^ 45 := by
  have hW := W_pos; have p := pi_near
  have up : (0 : ℝ) < u := by exact_mod_cast (by omega : 0 < u)
  have fl := floor_near (y * y * (pi_50 * pi_50) * unit_60) (half_turn * half_turn * (u * u)) (by unfold half_turn; positivity)
  have e : ((y * y * (pi_50 * pi_50) * unit_60 : ℤ) : ℝ) / ((half_turn * half_turn * (u * u) : ℤ) : ℝ) = ((y : ℝ) / u) ^ 2 * 3.14159265358979323846264338327950288419716939937510 ^ 2 / 180 ^ 2 * W := by
    push_cast; rw [unit_real]; unfold pi_50 half_turn; push_cast; field_simp; norm_num; ring
  rw [e] at fl
  set F : ℝ := ((angle_squared y u : ℤ) : ℝ) with hF
  have fl : |F - ((y : ℝ) / u) ^ 2 * 3.14159265358979323846264338327950288419716939937510 ^ 2 / 180 ^ 2 * W| ≤ 1 := fl
  have a : ((y : ℝ) / u) ^ 2 ≤ 60 ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have s : π ^ 2 - 3.14159265358979323846264338327950288419716939937510 ^ 2 ≤ 7 / 10 ^ 50 := by nlinarith [p.1, p.2]
  have s0 : 0 ≤ π ^ 2 - 3.14159265358979323846264338327950288419716939937510 ^ 2 := by nlinarith [p.1]
  have d : F / W - angle y u ^ 2 = (F - ((y : ℝ) / u) ^ 2 * 3.14159265358979323846264338327950288419716939937510 ^ 2 / 180 ^ 2 * W) / W
      - ((y : ℝ) / u) ^ 2 * (π ^ 2 - 3.14159265358979323846264338327950288419716939937510 ^ 2) / 180 ^ 2 := by unfold angle; field_simp; ring
  rw [d]; refine (abs_sub _ _).trans ?_
  rw [abs_div, abs_of_pos hW, abs_of_nonneg (by positivity : 0 ≤ ((y : ℝ) / u) ^ 2 * (π ^ 2 - 3.14159265358979323846264338327950288419716939937510 ^ 2) / 180 ^ 2)]
  have g1 := div_le_div_of_nonneg_right fl hW.le
  have g2 : ((y : ℝ) / u) ^ 2 * (π ^ 2 - 3.14159265358979323846264338327950288419716939937510 ^ 2) / 180 ^ 2 ≤ 60 ^ 2 * (7 / 10 ^ 50) / 180 ^ 2 :=
    div_le_div_of_nonneg_right (mul_le_mul a s s0 (by norm_num)) (by norm_num)
  refine (add_le_add g1 g2).trans ?_; unfold W; norm_num
theorem cos_near (y u : ℤ) (u0 : 1 ≤ u) (h : |(y : ℝ) / u| ≤ 60) : |((cosine_sum (angle_squared y u) 0 30 : ℤ) : ℝ) / W - cos (angle y u)| ≤ 1 / 10 ^ 41 := by
  obtain ⟨r1, r2⟩ := angle_range y u h
  have v0 := sq_nonneg (angle y u)
  have w := turn_near y u u0 h
  have s := sum_near _ _ v0 r2 w 29 1 le_rfl
  have t := term_near (angle_squared y u) _ 2 (angle y u ^ 2) (nested (angle y u ^ 2) 1 29) _ _ (by norm_num) v0 r2 w (by norm_num) (nested_small _ v0 r2 29 1 le_rfl) (by positivity) s
  have e := sum_step (angle_squared y u) 0 29
  have o := nested_cos (angle y u) 30
  have b := (waves_sum (angle y u) 31 (by push_cast; rw [div_le_iff₀ (by norm_num)]; linarith)).1
  have k : |angle y u| ^ (2 * 31) / (2 * 31).factorial * 2 ≤ 1 / 10 ^ 50 := by
    have := pow_le_pow_left₀ (abs_nonneg _) r1 (2 * 31)
    have := div_le_div_of_nonneg_right this (by positivity : (0 : ℝ) ≤ ((2 * 31).factorial : ℕ))
    refine (mul_le_mul_of_nonneg_right this (by norm_num)).trans ?_; norm_num [Nat.factorial]
  have n : nested (angle y u ^ 2) 0 30 = 1 - angle y u ^ 2 / 2 * nested (angle y u ^ 2) 1 29 := by rw [nested]; norm_num
  rw [← o, n] at b
  have e' : cosine_sum (angle_squared y u) 0 30 = unit_60 - angle_squared y u * cosine_sum (angle_squared y u) ((1 : ℕ) : ℤ) ((29 : ℕ) : ℤ) / (2 * unit_60) := by
    have := e; norm_num at this ⊢; exact this
  rw [e']
  have z := abs_sub_le (((unit_60 - angle_squared y u * cosine_sum (angle_squared y u) ((1 : ℕ) : ℤ) ((29 : ℕ) : ℤ) / (2 * unit_60) : ℤ) : ℝ) / W) (1 - angle y u ^ 2 / 2 * nested (angle y u ^ 2) 1 29) (cos (angle y u))
  refine z.trans ((add_le_add (by push_cast at t ⊢; exact t) (b.trans k)).trans ?_)
  unfold W; norm_num
theorem sixty_is (y u : ℤ) (u0 : 1 ≤ u) : is_sixty y u = true ↔ (y : ℝ) / u = 60 ∨ (y : ℝ) / u = -60 := by
  have up : (0 : ℝ) < u := by exact_mod_cast (by omega : 0 < u)
  unfold is_sixty; rw [Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff, div_eq_iff up.ne', div_eq_iff up.ne']
  constructor <;> rintro (h | h)
  · left; rw [h]; push_cast; ring
  · right; rw [h]; push_cast; ring
  · left; exact_mod_cast h
  · right; have : (y : ℝ) = ((0 - 60 * u : ℤ) : ℝ) := by rw [h]; push_cast; ring
    exact_mod_cast this
theorem cos_sixty : cos (60 * (π / 180)) = 1 / 2 ∧ cos (-60 * (π / 180)) = 1 / 2 := by
  have : (60 : ℝ) * (π / 180) = π / 3 := by ring
  rw [neg_mul, cos_neg, this, cos_pi_div_three]; exact ⟨rfl, rfl⟩
/-- The bounds of the definition are bounds, and close to each other. -/
theorem cosine_is (y u : ℤ) (u0 : 1 ≤ u) (h : |(y : ℝ) / u| ≤ 60) :
    (cosine_low y u : ℝ) / 10 ^ 60 ≤ cos (angle y u) ∧ cos (angle y u) ≤ (cosine_high y u : ℝ) / 10 ^ 60 ∧ ((cosine_high y u : ℝ) - cosine_low y u) / 10 ^ 60 ≤ 2 / 10 ^ 40 ∧
      ((y : ℝ) / u = 0 ∨ (y : ℝ) / u = 60 ∨ (y : ℝ) / u = -60 → cosine_low y u = cosine_high y u) := by
  have up : (0 : ℝ) < u := by exact_mod_cast (by omega : 0 < u)
  have U : ((unit_60 : ℤ) : ℝ) = 10 ^ 60 := by rw [unit_real, W]
  by_cases z : y = 0
  · subst z
    have lo : cosine_low 0 u = unit_60 := by unfold cosine_low; rw [if_pos (by simp)]
    have hi : cosine_high 0 u = unit_60 := by unfold cosine_high; rw [if_pos (by simp)]
    have a : angle 0 u = 0 := by unfold angle; simp
    rw [lo, hi, a, cos_zero, U]; norm_num
  by_cases s : is_sixty y u = true
  · have e : unit_60 / 2 = 5 * 10 ^ 59 := by unfold unit_60; norm_num
    have lo : cosine_low y u = 5 * 10 ^ 59 := by unfold cosine_low; rw [if_neg (by simpa using z), if_pos s, e]
    have hi : cosine_high y u = 5 * 10 ^ 59 := by unfold cosine_high; rw [if_neg (by simpa using z), if_pos s, e]
    have c : cos (angle y u) = 1 / 2 := by
      unfold angle; rcases (sixty_is y u u0).1 s with g | g <;> rw [g]
      · exact cos_sixty.1
      · exact cos_sixty.2
    rw [lo, hi, c]; norm_num
  · have lo : (cosine_low y u : ℝ) = (cosine_sum (angle_squared y u) 0 30 : ℤ) - 10 ^ 20 := by unfold cosine_low; rw [if_neg (by simpa using z), if_neg s]; push_cast; unfold margin; norm_num
    have hi : (cosine_high y u : ℝ) = (cosine_sum (angle_squared y u) 0 30 : ℤ) + 10 ^ 20 := by unfold cosine_high; rw [if_neg (by simpa using z), if_neg s]; push_cast; unfold margin; norm_num
    have n := cos_near y u u0 h
    rw [abs_le, W] at n; rw [lo, hi]
    set A : ℝ := ((cosine_sum (angle_squared y u) 0 30 : ℤ) : ℝ)
    have t : (1 : ℝ) / 10 ^ 41 ≤ 10 ^ 20 / 10 ^ 60 := by norm_num
    refine ⟨by rw [sub_div]; linarith [n.1, n.2], by rw [add_div]; linarith [n.1, n.2], by rw [show A + 10 ^ 20 - (A - 10 ^ 20) = 2 * 10 ^ 20 by ring]; norm_num, ?_⟩
    rintro (g | g)
    · exact absurd (by rcases div_eq_zero_iff.1 g with g | g; exact_mod_cast g; exact absurd g up.ne') z
    · exact absurd ((sixty_is y u u0).2 g) s
end Pet
