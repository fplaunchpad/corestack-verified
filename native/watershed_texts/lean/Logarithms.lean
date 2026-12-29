import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic
import Asked

/-! What the whole numbers of ../numbers_spec.ml say of pi and of the divergence in the sections 4 and 7 of the rule. `Vox` has the definitions as
translate.py writes them. `U` is 10^120: a whole number `v` of section 7 stands for `v / U`, and `ε` is one unit. `floor` is that, and `waves_sum` the `series`, of
../../places/lean/Sphere.lean. -/
open Real
noncomputable section
namespace Texts
local notation "U" => (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)
local notation "ε" => (1 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)

/-! ## Pi -/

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

/-- The sine of a number near pi is the difference: `p` is within 10^-52 of the sum of the series. -/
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
theorem pi_between : Asked.pi_between := by
  have g := pi_gt_d20; have l := pi_lt_d20
  constructor
  · rw [show (Vox.pi_low : ℝ) / Vox.pi_unit = 3.14159265358979323846264338327950288419716939937510 by norm_num [Vox.pi_low, Vox.pi_unit]]
    by_contra h; push Not at h
    have := sin_nonpos_of_nonpos_of_neg_pi_le (x := π - 3.14159265358979323846264338327950288419716939937510) (by linarith) (by linarith)
    rw [sin_pi_sub] at this; linarith [sine_low]
  · rw [show (Vox.pi_high : ℝ) / Vox.pi_unit = 3.14159265358979323846264338327950288419716939937511 by norm_num [Vox.pi_high, Vox.pi_unit]]
    by_contra h; push Not at h
    have := sin_nonneg_of_nonneg_of_le_pi (x := π - 3.14159265358979323846264338327950288419716939937511) (by linarith) (by linarith)
    rw [sin_pi_sub] at this; linarith [sine_high]

/-! ## The compactness -/

theorem round_right : Asked.round_right := by
  intro p a k hp ha ⟨⟨h0, h1⟩, h2⟩
  obtain ⟨lo, hi⟩ := pi_between
  have uu : (0 : ℝ) < Vox.pi_unit := by norm_num [Vox.pi_unit]
  rw [div_lt_iff₀ uu] at lo; rw [lt_div_iff₀ uu] at hi
  have a0 : (0 : ℝ) < a := by exact_mod_cast (by linarith : (0 : ℤ) < a)
  have p0 : (0 : ℝ) ≤ p := by exact_mod_cast hp
  have k0 : (0 : ℝ) ≤ k := by exact_mod_cast h0
  have up : 100 * (p : ℝ) ^ 2 < (2 * (k : ℝ) + 1) ^ 2 * π * a := by
    have h : (100 * p * p * Vox.pi_unit : ℝ) < (2 * k + 1) * (2 * k + 1) * a * Vox.pi_low := by exact_mod_cast h2
    have m : (2 * (k : ℝ) + 1) ^ 2 * a * Vox.pi_low ≤ (2 * (k : ℝ) + 1) ^ 2 * a * (π * Vox.pi_unit) := by gcongr
    have : 100 * (p : ℝ) ^ 2 * Vox.pi_unit < ((2 * (k : ℝ) + 1) ^ 2 * π * a) * Vox.pi_unit := by linarith
    exact lt_of_mul_lt_mul_right this uu.le
  have down : Asked.allowed p a k := by
    rcases h1 with h | h
    · exact Or.inl h
    · rcases eq_or_lt_of_le h0 with e | l
      · exact Or.inl e.symm
      · refine Or.inr ⟨l, ?_⟩
        have h : ((2 * k - 1) * (2 * k - 1) * a * Vox.pi_high : ℝ) ≤ 100 * p * p * Vox.pi_unit := by exact_mod_cast h
        have m : (2 * (k : ℝ) - 1) ^ 2 * a * (π * Vox.pi_unit) ≤ (2 * (k : ℝ) - 1) ^ 2 * a * Vox.pi_high := by gcongr
        have : ((2 * (k : ℝ) - 1) ^ 2 * π * a) * Vox.pi_unit ≤ 100 * (p : ℝ) ^ 2 * Vox.pi_unit := by linarith
        exact le_of_mul_le_mul_right this uu
  refine ⟨⟨down, ?_⟩, ?_⟩
  · rintro j (h | ⟨h, g⟩)
    · linarith
    · by_contra c; push Not at c
      have c' : (k : ℝ) + 1 ≤ j := by exact_mod_cast c
      have : (2 * (k : ℝ) + 1) ^ 2 * π * a ≤ (2 * (j : ℝ) - 1) ^ 2 * π * a := by gcongr; linarith
      linarith
  · have r0 : 0 < √(π * a) := sqrt_pos.2 (by positivity)
    have r2 : √(π * a) ^ 2 = π * a := sq_sqrt (by positivity)
    set r := √(π * a)
    symm; rw [Int.floor_eq_iff]
    have e : 10 * (p : ℝ) / (2 * r) + 1 / 2 = (10 * p + r) / (2 * r) := by field_simp
    rw [e]
    constructor
    · rw [le_div_iff₀ (by positivity)]
      rcases down with h | ⟨h, g⟩
      · rw [h]; push_cast; nlinarith
      · have h' : (1 : ℝ) ≤ k := by exact_mod_cast h
        have := abs_le_of_sq_le_sq' (a := (2 * (k : ℝ) - 1) * r) (b := 10 * p) (by rw [mul_pow, r2]; linarith) (by positivity)
        linarith [this.2]
    · rw [div_lt_iff₀ (by positivity)]
      have := lt_of_pow_lt_pow_left₀ 2 (by positivity : 0 ≤ (2 * (k : ℝ) + 1) * r) (a := 10 * (p : ℝ)) (by rw [mul_pow, mul_pow, r2]; linarith)
      linarith

/-! ## The series of the logarithm -/

/-- A quotient of whole numbers is at most 1 below the exact one. -/
theorem floor (n : ℤ) {d : ℤ} (h : 0 < d) : (n : ℝ) / d - 1 ≤ (n / d : ℤ) ∧ ((n / d : ℤ) : ℝ) ≤ n / d := by
  have hd : (0 : ℝ) < d := by exact_mod_cast h
  have h1 : ((n / d * d : ℤ) : ℝ) ≤ n := by exact_mod_cast Int.ediv_mul_le n h.ne'
  have h2 : (n : ℝ) < ((n / d + 1) * d : ℤ) := by exact_mod_cast Int.lt_ediv_add_one_mul_self n h
  push_cast at h1 h2
  constructor
  · rw [sub_le_iff_le_add, div_le_iff₀ hd]; exact h2.le
  · rwa [le_div_iff₀ hd]
/-- The same in units. -/
theorem unit_floor (n : ℤ) {d : ℤ} (h : 0 < d) : |((n / d : ℤ) : ℝ) / U - n / d / U| ≤ ε := by
  obtain ⟨h1, h2⟩ := floor n h
  rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0:ℝ) < U)]
  gcongr; rw [abs_le]; constructor <;> linarith
theorem unit_pos : 0 < Vox.unit_of := by norm_num [Vox.unit_of]
theorem unit_real : ((Vox.unit_of : ℤ) : ℝ) = U := by norm_num [Vox.unit_of]

/-- 1 / k + X / (k + 2) + X² / (k + 4) + ... -/
def far (k X : ℝ) : ℝ := ∑' j : ℕ, X ^ j / (k + 2 * j)
theorem far_term {k X : ℝ} (hk : 1 ≤ k) (hX : 0 ≤ X) (j : ℕ) : 0 ≤ X ^ j / (k + 2 * j) ∧ X ^ j / (k + 2 * j) ≤ X ^ j := by
  have : (1 : ℝ) ≤ k + 2 * j := by have : (0 : ℝ) ≤ j := j.cast_nonneg; linarith
  exact ⟨by positivity, div_le_self (by positivity) this⟩
theorem far_sums {k X : ℝ} (hk : 1 ≤ k) (hX : 0 ≤ X ∧ X ≤ 1 / 24) : Summable fun j : ℕ => X ^ j / (k + 2 * j) :=
  Summable.of_nonneg_of_le (fun j => (far_term hk hX.1 j).1) (fun j => (far_term hk hX.1 j).2) (summable_geometric_of_lt_one hX.1 (by linarith [hX.2]))
theorem far_range {k X : ℝ} (hk : 1 ≤ k) (hX : 0 ≤ X ∧ X ≤ 1 / 24) : 0 ≤ far k X ∧ far k X ≤ 1.1 := by
  refine ⟨tsum_nonneg fun j => (far_term hk hX.1 j).1, ?_⟩
  refine ((far_sums hk hX).tsum_le_tsum (fun j => (far_term hk hX.1 j).2) (summable_geometric_of_lt_one hX.1 (by linarith [hX.2]))).trans ?_
  rw [tsum_geometric_of_lt_one hX.1 (by linarith [hX.2]), inv_le_comm₀ (by linarith [hX.2]) (by norm_num)]; norm_num; linarith [hX.2]
theorem far_step {k X : ℝ} (hk : 1 ≤ k) (hX : 0 ≤ X ∧ X ≤ 1 / 24) : far k X = 1 / k + X * far (k + 2) X := by
  unfold far; rw [(far_sums hk hX).tsum_eq_zero_add, ← tsum_mul_left]; congr 1
  · simp
  · congr 1; ext j; push_cast; rw [pow_succ]; ring_nf

/-- One bracket: an error of `c` behind it is one of c / 24 and 4 units in front of it. -/
theorem bracket_near {k x y : ℤ} {X c : ℝ} (hk : 1 ≤ k) (hX : 0 ≤ X ∧ X ≤ 1 / 24) (hx : |x / U - X| ≤ ε) (hc : c ≤ 1.1) (hy : |y / U - far (k + 2) X| ≤ c) :
    |(Vox.bracket k x y : ℝ) / U - far k X| ≤ 1 / 24 * c + 5 * ε := by
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have f := far_range (k := k + 2) (by linarith) hX
  have a := unit_floor Vox.unit_of (d := k) (by linarith)
  have b := unit_floor (x * y) unit_pos
  have e : (Vox.bracket k x y : ℝ) / U - far k X = (((Vox.unit_of / k : ℤ) : ℝ) / U - (Vox.unit_of : ℤ) / k / U) + (((x * y / Vox.unit_of : ℤ) : ℝ) / U - (x * y : ℤ) / (Vox.unit_of : ℤ) / U)
      + ((x / U - X) * (y / U) + X * (y / U - far (k + 2) X)) := by
    rw [far_step k1 hX]; unfold Vox.bracket; push_cast; rw [unit_real]; field_simp; ring
  rw [e]
  generalize (y : ℝ) / U = y' at *; generalize (x : ℝ) / U = x' at *
  have y1 : |y'| ≤ 2.2 := by rw [abs_le] at *; constructor <;> linarith [hy.1, hy.2]
  have p1 : |(x' - X) * y'| ≤ ε * 2.2 := by rw [abs_mul]; gcongr
  have p2 : |X * (y' - far (k + 2) X)| ≤ 1 / 24 * c := by rw [abs_mul, abs_of_nonneg hX.1]; gcongr; exact hX.2
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add a b)) ((abs_add_le _ _).trans (add_le_add p1 p2))).trans ?_)
  have : (0 : ℝ) ≤ ε := by norm_num
  linarith
theorem ten_near {k x y : ℤ} {X c : ℝ} (hk : 1 ≤ k) (hX : 0 ≤ X ∧ X ≤ 1 / 24) (hx : |x / U - X| ≤ ε) (hy : |y / U - far ((k + 20 : ℤ) : ℝ) X| ≤ c) (hc : c ≤ 1.1) :
    |(Vox.ten k x y : ℝ) / U - far k X| ≤ (1 / 24) ^ 10 * c + 6 * ε := by
  have g (n m : ℤ) (y : ℤ) (c : ℝ) (hy : |y / U - far ((k + m : ℤ) : ℝ) X| ≤ c) (hn : 0 ≤ n) (nm : m = n + 2) (hc : c ≤ 1.1) :
      |(Vox.bracket (k + n) x y : ℝ) / U - far ((k + n : ℤ) : ℝ) X| ≤ 1 / 24 * c + 5 * ε := by
    refine bracket_near (k := k + n) (by linarith) hX hx hc (y := y) ?_
    rwa [show ((k + n : ℤ) : ℝ) + 2 = ((k + m : ℤ) : ℝ) by rw [nm]; push_cast; ring]
  have small : 5 * ε ≤ 0.01 := by norm_num
  have b9 := g 18 20 _ _ hy (by norm_num) (by norm_num) (by linarith)
  have b8 := g 16 18 _ _ b9 (by norm_num) (by norm_num) (by linarith)
  have b7 := g 14 16 _ _ b8 (by norm_num) (by norm_num) (by linarith)
  have b6 := g 12 14 _ _ b7 (by norm_num) (by norm_num) (by linarith)
  have b5 := g 10 12 _ _ b6 (by norm_num) (by norm_num) (by linarith)
  have b4 := g 8 10 _ _ b5 (by norm_num) (by norm_num) (by linarith)
  have b3 := g 6 8 _ _ b4 (by norm_num) (by norm_num) (by linarith)
  have b2 := g 4 6 _ _ b3 (by norm_num) (by norm_num) (by linarith)
  have b1 := g 2 4 _ _ b2 (by norm_num) (by norm_num) (by linarith)
  have b1' := b1; rw [show ((k + 2 : ℤ) : ℝ) = (k : ℝ) + 2 by push_cast; ring] at b1'
  unfold Vox.ten; dsimp only
  refine (bracket_near hk hX hx (by linarith) b1').trans ?_; have : (0 : ℝ) ≤ ε := by norm_num
  linarith

/-- ln ((1 + z) / (1 - z)) as the series has it. -/
def wide (z : ℝ) : ℝ := log (1 + z) - log (1 - z)
theorem wide_is {z : ℝ} (h : |z| ≤ 0.204) : wide z = 2 * z * far 1 (z ^ 2) := by
  have s := (hasSum_log_sub_log_of_abs_lt_one (x := z) (by linarith)).tsum_eq
  unfold wide far; rw [← s, ← tsum_mul_left]; congr 1; ext j; rw [pow_succ, pow_mul]; ring
theorem series_near {v : ℤ} (h : |(v : ℝ) / U| ≤ 0.204) : |(Vox.series v : ℝ) / U - wide (v / U)| ≤ 5 * ε := by
  set z := (v : ℝ) / U with hz
  have hX : 0 ≤ z ^ 2 ∧ z ^ 2 ≤ 1 / 24 := ⟨sq_nonneg _, by rw [← sq_abs]; nlinarith [abs_nonneg z]⟩
  have hx : |((v * v / Vox.unit_of : ℤ) : ℝ) / U - z ^ 2| ≤ ε := by
    have := unit_floor (v * v) unit_pos; rw [unit_real] at this
    rwa [show ((v * v : ℤ) : ℝ) / U / U = z ^ 2 by rw [hz]; push_cast; ring] at this
  rw [wide_is h]; unfold Vox.series; dsimp only
  generalize v * v / Vox.unit_of = x at *
  have far0 : |((0 : ℤ) : ℝ) / U - far ((161 + 20 : ℤ) : ℝ) (z ^ 2)| ≤ 1.1 := by
    have := far_range (k := ((161 + 20 : ℤ) : ℝ)) (by norm_num) hX; rw [abs_le]; constructor <;> norm_num <;> norm_num at this <;> linarith [this.1, this.2]
  have t8 := ten_near (k := 161) (by norm_num) hX hx far0 (by norm_num)
  have t7 := ten_near (k := 141) (by norm_num) hX hx t8 (by norm_num)
  have t6 := ten_near (k := 121) (by norm_num) hX hx t7 (by norm_num)
  have t5 := ten_near (k := 101) (by norm_num) hX hx t6 (by norm_num)
  have t4 := ten_near (k := 81) (by norm_num) hX hx t5 (by norm_num)
  have t3 := ten_near (k := 61) (by norm_num) hX hx t4 (by norm_num)
  have t2 := ten_near (k := 41) (by norm_num) hX hx t3 (by norm_num)
  have t1 := ten_near (k := 21) (by norm_num) hX hx t2 (by norm_num)
  have t0 := ten_near (k := 1) (by norm_num) hX hx t1 (by norm_num)
  clear far0 t8 t7 t6 t5 t4 t3 t2 t1
  generalize Vox.ten 1 x _ = y at *
  have t : |(y : ℝ) / U - far 1 (z ^ 2)| ≤ 7 * ε := by push_cast at t0; refine t0.trans ?_; norm_num
  have f := unit_floor (2 * v * y) unit_pos; rw [unit_real] at f
  have e : ((2 * v * y : ℤ) : ℝ) / U / U = 2 * z * (y / U) := by rw [hz]; push_cast; ring
  rw [e] at f
  have g : |2 * z * (y / U) - 2 * z * far 1 (z ^ 2)| ≤ 2 * 0.204 * (7 * ε) := by
    rw [← mul_sub, abs_mul, abs_mul, abs_two]; gcongr
  have := abs_sub_le (((2 * v * y / Vox.unit_of : ℤ) : ℝ) / U) (2 * z * (y / U)) (2 * z * far 1 (z ^ 2))
  refine this.trans ((add_le_add f g).trans ?_); norm_num

/-- Two arguments that are near give logarithms that are near. -/
theorem wide_close {z w : ℝ} (hz : |z| ≤ 0.204) (hw : |w| ≤ 0.204) : |wide z - wide w| ≤ 3 * |z - w| := by
  have one {a b : ℝ} (ha : 0.796 ≤ a) (hb : 0.796 ≤ b) : log a - log b ≤ 1.3 * |a - b| := by
    rw [← log_div (by linarith) (by linarith)]
    refine (log_le_sub_one_of_pos (by apply div_pos <;> linarith)).trans ?_
    have : a / b - 1 = (a - b) / b := by field_simp
    rw [this, div_le_iff₀ (by linarith)]
    have := le_abs_self (a - b); have := abs_nonneg (a - b); nlinarith
  rw [abs_le] at hz hw
  have a1 := one (a := 1 + z) (b := 1 + w) (by linarith) (by linarith); have a2 := one (a := 1 + w) (b := 1 + z) (by linarith) (by linarith)
  have b1 := one (a := 1 - z) (b := 1 - w) (by linarith) (by linarith); have b2 := one (a := 1 - w) (b := 1 - z) (by linarith) (by linarith)
  rw [show 1 + z - (1 + w) = z - w by ring] at a1; rw [show 1 + w - (1 + z) = -(z - w) by ring, abs_neg] at a2
  rw [show 1 - z - (1 - w) = -(z - w) by ring, abs_neg] at b1; rw [show 1 - w - (1 - z) = z - w by ring] at b2
  unfold wide; have := abs_nonneg (z - w); rw [abs_le]; constructor <;> linarith
/-- The series at a rounded fraction n / d. -/
theorem ratio_near {n d : ℤ} (hd : 0 < d) (h : |(n : ℝ) / d| ≤ 0.2) : |(Vox.series (n * Vox.unit_of / d) : ℝ) / U - wide (n / d)| ≤ 8 * ε := by
  have f := unit_floor (n * Vox.unit_of) hd
  rw [show ((n * Vox.unit_of : ℤ) : ℝ) / d / U = n / d by push_cast; rw [unit_real]; field_simp] at f
  have h' : |((n * Vox.unit_of / d : ℤ) : ℝ) / U| ≤ 0.204 := by
    have := abs_sub_abs_le_abs_sub (((n * Vox.unit_of / d : ℤ) : ℝ) / U) (n / d); have : ε ≤ 0.01 := by norm_num
    linarith
  have := abs_sub_le ((Vox.series (n * Vox.unit_of / d) : ℝ) / U) (wide (((n * Vox.unit_of / d : ℤ) : ℝ) / U)) (wide (n / d))
  have a := series_near h'; have b := wide_close h' (h.trans (by norm_num)); linarith

/-! ## A logarithm -/

theorem two_near : |(Vox.log_two : ℝ) / U - log 2| ≤ 16 * ε := by
  have a := ratio_near (n := 1) (d := 5) (by norm_num) (by norm_num [abs_of_pos])
  have b := ratio_near (n := 1) (d := 7) (by norm_num) (by norm_num [abs_of_pos])
  rw [one_mul] at a b
  have e : log 2 = wide (((1 : ℤ) : ℝ) / ((5 : ℤ) : ℝ)) + wide (((1 : ℤ) : ℝ) / ((7 : ℤ) : ℝ)) := by
    unfold wide; rw [← log_div (by norm_num) (by norm_num), ← log_div (by norm_num) (by norm_num), ← log_mul (by norm_num) (by norm_num)]; norm_num
  rw [e]; unfold Vox.log_two; push_cast at *; rw [abs_le] at *; rw [add_div]; constructor <;> linarith [a.1, a.2, b.1, b.2]

/-- One doubling step, by 2^n: what is left is too large for another one of this size, and never above 3 c / 2. -/
theorem longer_told {c d : ℤ} (n : ℕ) (d0 : 1 ≤ d) (h : 2 * d < 3 * c) (g : 3 * c ≤ 2 * ((2 ^ n) ^ 2 * d)) :
    ∃ m : ℕ, m ≤ n ∧ Vox.longer c (2 ^ n) d = 2 ^ m * d ∧ Vox.turns c (2 ^ n) d n = m ∧ 1 ≤ Vox.longer c (2 ^ n) d ∧ 2 * Vox.longer c (2 ^ n) d < 3 * c ∧ 3 * c ≤ 2 * (2 ^ n * Vox.longer c (2 ^ n) d) := by
  unfold Vox.longer Vox.turns
  have p1 : (1 : ℤ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  split_ifs with q
  · exact ⟨n, le_rfl, rfl, rfl, by nlinarith, by linarith, by nlinarith⟩
  · exact ⟨0, Nat.zero_le _, by simp, by simp, d0, h, by linarith⟩
theorem log_near {l2 c u : ℤ} (hl : |(l2 : ℝ) / U - log 2| ≤ 16 * ε) (u1 : 1 ≤ u) (uc : u ≤ c) (c1 : c ≤ 100000000000000) :
    |(Vox.log_of l2 c u : ℝ) / U - log (c / u)| ≤ 2000 * ε := by
  obtain ⟨m5, n5, e5, t5, a5, b5, g5⟩ := longer_told (c := c) (d := u) 32 u1 (by linarith) (by nlinarith)
  obtain ⟨m4, n4, e4, t4, a4, b4, g4⟩ := longer_told (c := c) 16 a5 b5 (by norm_num at *; linarith)
  obtain ⟨m3, n3, e3, t3, a3, b3, g3⟩ := longer_told (c := c) 8 a4 b4 (by norm_num at *; linarith)
  obtain ⟨m2, n2, e2, t2, a2, b2, g2⟩ := longer_told (c := c) 4 a3 b3 (by norm_num at *; linarith)
  obtain ⟨m1, n1, e1, t1, a1, b1, g1⟩ := longer_told (c := c) 2 a2 b2 (by norm_num at *; linarith)
  obtain ⟨m0, n0, e0, t0, a0, b0, g0⟩ := longer_told (c := c) 1 a1 b1 (by norm_num at *; linarith)
  have all : Vox.log_of l2 c u = ((m5 + m4 + m3 + m2 + m1 + m0 : ℕ) : ℤ) * l2 +
      Vox.series ((c - 2 ^ (m5 + m4 + m3 + m2 + m1 + m0) * u) * Vox.unit_of / (c + 2 ^ (m5 + m4 + m3 + m2 + m1 + m0) * u)) := by
    have d : 2 ^ (m5 + m4 + m3 + m2 + m1 + m0) * u = 2 ^ m0 * (2 ^ m1 * (2 ^ m2 * (2 ^ m3 * (2 ^ m4 * (2 ^ m5 * u))))) := by ring
    rw [d, ← e5, ← e4, ← e3, ← e2, ← e1, ← e0]; push_cast; rw [← t5, ← t4, ← t3, ← t2, ← t1, ← t0]; norm_num [Vox.log_of]
  have low : 3 * c ≤ 4 * (2 ^ (m5 + m4 + m3 + m2 + m1 + m0) * u) ∧ 2 * (2 ^ (m5 + m4 + m3 + m2 + m1 + m0) * u) < 3 * c := by
    have d : 2 ^ (m5 + m4 + m3 + m2 + m1 + m0) * u = 2 ^ m0 * (2 ^ m1 * (2 ^ m2 * (2 ^ m3 * (2 ^ m4 * (2 ^ m5 * u))))) := by ring
    rw [d, ← e5, ← e4, ← e3, ← e2, ← e1, ← e0]; constructor <;> linarith
  have few : m5 + m4 + m3 + m2 + m1 + m0 ≤ 63 := by omega
  rw [all]; clear all t5 t4 t3 t2 t1 t0 e5 e4 e3 e2 e1 e0 g5 g4 g3 g2 g1 g0 a5 a4 a3 a2 a1 a0 b5 b4 b3 b2 b1 b0
  generalize m5 + m4 + m3 + m2 + m1 + m0 = m at *
  have pos : (0 : ℤ) < 2 ^ m * u := by positivity
  have c0 : (0 : ℝ) < c := by exact_mod_cast (by linarith : (0 : ℤ) < c)
  have u0 : (0 : ℝ) < u := by exact_mod_cast (by linarith : (0 : ℤ) < u)
  have dr : (0 : ℝ) < 2 ^ m * u := by positivity
  have low1 : 3 * (c : ℝ) ≤ 4 * (2 ^ m * u) := by exact_mod_cast low.1
  have low2 : 2 * (2 ^ m * (u : ℝ)) < 3 * c := by exact_mod_cast low.2
  have small : |((c - 2 ^ m * u : ℤ) : ℝ) / ((c + 2 ^ m * u : ℤ) : ℝ)| ≤ 0.2 := by
    push_cast; rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < c + 2 ^ m * u), div_le_iff₀ (by linarith), abs_le]; constructor <;> linarith
  have s := ratio_near (by linarith : 0 < c + 2 ^ m * u) small
  have w : log ((c : ℝ) / u) = m * log 2 + wide (((c - 2 ^ m * u : ℤ) : ℝ) / ((c + 2 ^ m * u : ℤ) : ℝ)) := by
    unfold wide; push_cast
    have e1 : 1 + ((c : ℝ) - 2 ^ m * u) / (c + 2 ^ m * u) = 2 * c / (c + 2 ^ m * u) := by field_simp; ring
    have e2 : 1 - ((c : ℝ) - 2 ^ m * u) / (c + 2 ^ m * u) = 2 * (2 ^ m * u) / (c + 2 ^ m * u) := by field_simp; ring
    rw [e1, e2, ← log_div (by positivity) (by positivity), ← log_pow, ← log_mul (by positivity) (by positivity)]; congr 1; field_simp
  rw [w]; push_cast at *
  have mm : |(m : ℝ) * (l2 / U) - m * log 2| ≤ 63 * (16 * ε) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ m)]; gcongr; exact_mod_cast few
  have ee : (0 : ℝ) ≤ ε := by norm_num
  rw [add_div, mul_div_assoc]; rw [abs_le] at *; constructor <;> linarith [mm.1, mm.2, s.1, s.2]

/-- u ln (c / u), also for u = 0. -/
def share (c u : ℤ) : ℝ := u * log (c / u)
theorem term_near {l2 c u : ℤ} (hl : |(l2 : ℝ) / U - log 2| ≤ 16 * ε) (u0 : 0 ≤ u) (uc : u ≤ c) (c1 : c ≤ 100000000000000) : |(Vox.term l2 c u : ℝ) / U - share c u| ≤ u * (2000 * ε) := by
  unfold Vox.term share; split_ifs with h
  · have : u = 0 := le_antisymm h u0
    simp [this]
  · have u0' : (0 : ℝ) ≤ u := by exact_mod_cast u0
    push_cast; rw [mul_div_assoc, ← mul_sub, abs_mul, abs_of_nonneg u0']; gcongr; exact log_near hl (by linarith) uc c1
theorem two_terms_near {l2 u v : ℤ} (hl : |(l2 : ℝ) / U - log 2| ≤ 16 * ε) (u0 : 0 ≤ u) (v0 : 0 ≤ v) (h : u + v ≤ 100000000000000) :
    |(Vox.two_terms l2 u v : ℝ) / U - (share (u + v) u + share (u + v) v)| ≤ (u + v) * (2000 * ε) := by
  have a := term_near hl u0 (by linarith : u ≤ u + v) h; have b := term_near hl v0 (by linarith : v ≤ u + v) h
  unfold Vox.two_terms; push_cast; rw [add_div]; rw [abs_le] at *; constructor <;> linarith [a.1, a.2, b.1, b.2]

/-! ## The divergence -/

/-- A term of the divergence, for x = a / s and y = b / t, with u = a t and v = b s. -/
theorem part_is {a b s t : ℤ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (s0 : 0 < s) (t0 : 0 < t) :
    (s : ℝ) * t * Asked.part (a / s) (b / t) = (a * t : ℤ) * log 2 - share (a * t + b * s) (a * t) := by
  have s1 : (0 : ℝ) < s := by exact_mod_cast s0
  have t1 : (0 : ℝ) < t := by exact_mod_cast t0
  have b1 : (0 : ℝ) ≤ b := by exact_mod_cast b0
  unfold Asked.part share
  rcases eq_or_lt_of_le a0 with e | l
  · simp [← e]
  · have a1 : (0 : ℝ) < a := by exact_mod_cast l
    push_cast
    rw [show (a : ℝ) / s / ((a / s + b / t) / 2) = 2 / ((a * t + b * s) / (a * t)) by field_simp, log_div (by norm_num) (by positivity)]
    field_simp
/-- The two terms of one place. -/
theorem both_are {a b s t : ℤ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (s0 : 0 < s) (t0 : 0 < t) :
    (s : ℝ) * t * (Asked.part (a / s) (b / t) + Asked.part (b / t) (a / s)) = (a * t + b * s : ℤ) * log 2 - (share (a * t + b * s) (a * t) + share (a * t + b * s) (b * s)) := by
  have p := part_is a0 b0 s0 t0; have q := part_is b0 a0 t0 s0
  rw [show b * s + a * t = a * t + b * s by ring] at q
  rw [mul_add, p, mul_comm (s : ℝ) t, q]; push_cast; ring

/-- How far the program is from the divergence: `gap` over 2 s t 10^6 units is the divergence less the limit, but for 2,100 units. -/
theorem gap_near (a b : Fin 5 → ℤ) (limit : ℤ) (ha : Asked.shares a) (hb : Asked.shares b) :
    ∃ gap W : ℤ, 0 < W ∧ |(gap : ℝ) / (1000000 * W * U) - (Asked.divergence a b - limit / 1000000)| ≤ 2100 * ε ∧
      Asked.answer a b limit = if 1000000 * W * 10000000000 ≤ gap then 1 else if gap + 1000000 * W * 10000000000 ≤ 0 then 0 else 2 := by
  obtain ⟨ar, as⟩ := ha; obtain ⟨br, bs⟩ := hb
  have hs : ∑ i, a i = a 0 + a 1 + a 2 + a 3 + a 4 := by simp [Fin.sum_univ_succ]; ring
  have ht : ∑ i, b i = b 0 + b 1 + b 2 + b 3 + b 4 := by simp [Fin.sum_univ_succ]; ring
  set s := ∑ i, a i with es; set t := ∑ i, b i with et
  have s5 : s ≤ 5000000 := by rw [hs]; linarith [(ar 0).2, (ar 1).2, (ar 2).2, (ar 3).2, (ar 4).2]
  have t5 : t ≤ 5000000 := by rw [ht]; linarith [(br 0).2, (br 1).2, (br 2).2, (br 3).2, (br 4).2]
  have place (i : Fin 5) : |(Vox.two_terms Vox.log_two (a i * t) (b i * s) : ℝ) / U - (share (a i * t + b i * s) (a i * t) + share (a i * t + b i * s) (b i * s))| ≤ ((a i * t : ℤ) + (b i * s : ℤ)) * (2000 * ε) :=
    two_terms_near two_near (mul_nonneg (ar i).1 bs.le) (mul_nonneg (br i).1 as.le) (by nlinarith [ar i, br i])
  have s1 : (0 : ℝ) < s := by exact_mod_cast as
  have t1 : (0 : ℝ) < t := by exact_mod_cast bs
  have real (i : Fin 5) := both_are (ar i).1 (br i).1 as bs
  have D : (2 * s * t : ℝ) * Asked.divergence a b = (2 * s * t : ℝ) * log 2 - ∑ i, (share (a i * t + b i * s) (a i * t) + share (a i * t + b i * s) (b i * s)) := by
    have e : (2 * s * t : ℝ) * Asked.divergence a b = ∑ i, (s : ℝ) * t * (Asked.part (a i / s) (b i / t) + Asked.part (b i / t) (a i / s)) := by
      unfold Asked.divergence; rw [← es, ← et, ← Finset.mul_sum, Finset.sum_add_distrib]; ring
    rw [e, Finset.sum_congr rfl fun i _ => real i, Finset.sum_sub_distrib, ← Finset.sum_mul]
    congr 2
    have : ∑ i, (a i * t + b i * s) = 2 * s * t := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← es, ← et]; ring
    exact_mod_cast this
  let all := ∑ i, Vox.two_terms Vox.log_two (a i * t) (b i * s)
  have near : |(all : ℝ) / U - ∑ i, (share (a i * t + b i * s) (a i * t) + share (a i * t + b i * s) (b i * s))| ≤ (2 * s * t : ℝ) * (2000 * ε) := by
    have e : (all : ℝ) / U = ∑ i, (Vox.two_terms Vox.log_two (a i * t) (b i * s) : ℝ) / U := by rw [← Finset.sum_div]; push_cast [all]; rfl
    rw [e, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => place i).trans (le_of_eq ?_))
    rw [← Finset.sum_mul]; congr 1
    have : ∑ i, (a i * t + b i * s) = 2 * s * t := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← es, ← et]; ring
    exact_mod_cast this
  refine ⟨1000000 * (2 * s * t * Vox.log_two - all) - limit * (2 * s * t) * Vox.unit_of, 2 * s * t, by positivity, ?_, ?_⟩
  · have w : (0 : ℝ) < 2 * s * t := by positivity
    have l := two_near
    have e : ((1000000 * (2 * s * t * Vox.log_two - all) - limit * (2 * s * t) * Vox.unit_of : ℤ) : ℝ) / (1000000 * ((2 * s * t : ℤ) : ℝ) * U) =
        ((2 * s * t : ℝ) * (Vox.log_two / U) - all / U) / (2 * s * t) - limit / 1000000 := by push_cast; rw [unit_real]; field_simp
    have d : Asked.divergence a b = ((2 * s * t : ℝ) * log 2 - ∑ i, (share (a i * t + b i * s) (a i * t) + share (a i * t + b i * s) (b i * s))) / (2 * s * t) := by rw [← D]; field_simp
    rw [e, d]
    generalize ∑ i, (share (a i * t + b i * s) (a i * t) + share (a i * t + b i * s) (b i * s)) = Q at *
    generalize (all : ℝ) / U = A at *; generalize (Vox.log_two : ℝ) / U = L at *; generalize (2 * s * t : ℝ) = w' at *
    rw [sub_sub_sub_cancel_right, ← sub_div, abs_div, abs_of_pos w, div_le_iff₀ w]
    have h : |w' * (L - log 2)| ≤ w' * (16 * ε) := by rw [abs_mul, abs_of_pos w]; gcongr
    have ee : 0 ≤ w' * ε := by positivity
    rw [abs_le] at *; constructor <;> linarith [h.1, h.2, near.1, near.2]
  · unfold Asked.answer Vox.verdict; dsimp only
    rw [← hs, ← ht]
    have : all = Vox.two_terms Vox.log_two (a 0 * t) (b 0 * s) + Vox.two_terms Vox.log_two (a 1 * t) (b 1 * s) + Vox.two_terms Vox.log_two (a 2 * t) (b 2 * s) + Vox.two_terms Vox.log_two (a 3 * t) (b 3 * s) + Vox.two_terms Vox.log_two (a 4 * t) (b 4 * s) := by
      simp only [all, Fin.sum_univ_succ, Fin.sum_univ_zero]; simp; ring
    rw [this]

theorem verdict_all : Asked.verdict_all := by
  intro a b limit; unfold Asked.answer Vox.verdict; dsimp only; split_ifs <;> simp
theorem verdict_one : Asked.verdict_one := by
  intro a b limit ha hb h
  obtain ⟨gap, W, w, n, e⟩ := gap_near a b limit ha hb
  rw [e] at h; split_ifs at h with g1 g2 <;> try omega
  have w' : (0 : ℝ) < W := by exact_mod_cast w
  have g : (1000000 * W * 10000000000 : ℝ) ≤ gap := by exact_mod_cast g1
  have : 10000000000 * ε ≤ (gap : ℝ) / (1000000 * W * U) := by rw [le_div_iff₀ (by positivity)]; linarith
  rw [abs_le] at n; have : (0 : ℝ) < ε := by norm_num
  linarith [n.1, n.2]
theorem verdict_zero : Asked.verdict_zero := by
  intro a b limit ha hb h
  obtain ⟨gap, W, w, n, e⟩ := gap_near a b limit ha hb
  rw [e] at h; split_ifs at h with g1 g2 <;> try omega
  have w' : (0 : ℝ) < W := by exact_mod_cast w
  have g : (gap + 1000000 * W * 10000000000 : ℝ) ≤ 0 := by exact_mod_cast g2
  have : (gap : ℝ) / (1000000 * W * U) ≤ - (10000000000 * ε) := by rw [div_le_iff₀ (by positivity)]; linarith
  rw [abs_le] at n; have : (0 : ℝ) < ε := by norm_num
  linarith [n.1, n.2]
theorem verdict_near : Asked.verdict_near := by
  intro a b limit ha hb h
  obtain ⟨gap, W, w, n, e⟩ := gap_near a b limit ha hb
  rw [e] at h; split_ifs at h with g1 g2 <;> try omega
  push Not at g1 g2
  have w' : (0 : ℝ) < W := by exact_mod_cast w
  have g : (gap : ℝ) < 1000000 * W * 10000000000 := by exact_mod_cast g1
  have g' : (0 : ℝ) < gap + 1000000 * W * 10000000000 := by exact_mod_cast g2
  have u : (gap : ℝ) / (1000000 * W * U) < 10000000000 * ε := by rw [div_lt_iff₀ (by positivity)]; linarith
  have l : - (10000000000 * ε) < (gap : ℝ) / (1000000 * W * U) := by rw [lt_div_iff₀ (by positivity)]; linarith
  have : 10000000000 * ε + 2100 * ε < 1 / 10 ^ 109 := by norm_num
  rw [abs_le] at n; rw [abs_lt]; constructor <;> linarith [n.1, n.2]

/-- x ln (x / m) is at least x - m, and equal only for x = m. -/
theorem part_low {x m : ℝ} (hx : 0 ≤ x) (hm : 0 ≤ m) (h : x ≤ 2 * m) : x - m ≤ x * log (x / m) ∧ (x ≠ m → x - m < x * log (x / m)) := by
  rcases eq_or_lt_of_le hx with e | l
  · rw [← e]; simp only [zero_sub, zero_mul]; refine ⟨by linarith, fun n => ?_⟩; have := lt_of_le_of_ne hm n; linarith
  · have m0 : 0 < m := by linarith
    have r (y : ℝ) (hy : y = m / x) : log (x / m) = - log y := by rw [hy, ← log_inv, inv_div]
    rw [r _ rfl]
    have b : x * (m / x - 1) = m - x := by field_simp
    constructor
    · have := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by positivity : 0 < m / x)) hx; linarith
    · intro n
      have : m / x ≠ 1 := by intro c; rw [div_eq_one_iff_eq l.ne'] at c; exact n c.symm
      have := mul_lt_mul_of_pos_left (log_lt_sub_one_of_pos (by positivity : 0 < m / x) this) l; linarith
theorem two_low {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ Asked.part x y + Asked.part y x ∧ (x ≠ y → 0 < Asked.part x y + Asked.part y x) := by
  have a := part_low (x := x) (m := (x + y) / 2) hx (by linarith) (by linarith); have b := part_low (x := y) (m := (y + x) / 2) hy (by linarith) (by linarith)
  unfold Asked.part; refine ⟨by linarith [a.1, b.1], fun n => ?_⟩
  have := a.2 (fun c => n (by linarith)); linarith [b.1]
theorem differ_at_zero : Asked.differ_at_zero := by
  intro a b ⟨ar, as⟩ ⟨br, bs⟩
  set s := ∑ i, a i with es; set t := ∑ i, b i with et
  have s1 : (0 : ℝ) < s := by exact_mod_cast as
  have t1 : (0 : ℝ) < t := by exact_mod_cast bs
  have e : 2 * Asked.divergence a b = ∑ i, (Asked.part (a i / s) (b i / t) + Asked.part (b i / t) (a i / s)) := by
    unfold Asked.divergence; rw [← es, ← et, Finset.sum_add_distrib]; ring
  have low (i : Fin 5) := two_low (x := (a i : ℝ) / s) (y := (b i : ℝ) / t) (div_nonneg (by exact_mod_cast (ar i).1) s1.le) (div_nonneg (by exact_mod_cast (br i).1) t1.le)
  have same (i : Fin 5) : (a i : ℝ) / s = b i / t ↔ a i * t = b i * s := by rw [div_eq_div_iff s1.ne' t1.ne']; exact_mod_cast Iff.rfl
  have all : 0 ≤ ∑ i, (Asked.part ((a i : ℝ) / s) (b i / t) + Asked.part (b i / t) (a i / s)) := Finset.sum_nonneg fun i _ => (low i).1
  refine ⟨by linarith, fun h => ?_, fun ⟨i, h⟩ => ?_⟩
  · by_contra c; push Not at c
    have z : ∑ i, (Asked.part ((a i : ℝ) / s) (b i / t) + Asked.part (b i / t) (a i / s)) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [(same i).2 (c i)]; unfold Asked.part
      rcases eq_or_ne ((b i : ℝ) / t) 0 with q | q
      · simp [q]
      · rw [show ((b i : ℝ) / t + b i / t) / 2 = b i / t by ring, div_self q]; simp
    linarith
  · have := Finset.sum_pos' (fun i _ => (low i).1) ⟨i, Finset.mem_univ i, (low i).2 (fun c => h ((same i).1 c))⟩
    linarith
end Texts
