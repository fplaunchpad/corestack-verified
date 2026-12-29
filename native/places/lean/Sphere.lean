import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic
import Defs

/-! What the whole numbers of ../sphere_spec.ml say of the distance on the sphere in section 8 of the rule. `Ground.Vox` has the definitions as
translate.py writes them. `K` is 10^36: a whole number `v` stands for `v / K`, and `ε` is one unit. `floor`, `unit_floor`, `product` and `product1` are
those of ../../near/lean/Scales.lean. -/
open Real Ground
noncomputable section
namespace Places
local notation "K" => (1000000000000000000000000000000000000 : ℝ)
local notation "ε" => (1 / 1000000000000000000000000000000000000 : ℝ)

/-! ## The words of the rule -/

/-- The radius in metres. -/
def radius : ℝ := 6371008.8
/-- The angle of `v` units of 10^-15 degrees. -/
def rad (v : ℤ) : ℝ := v / (180 * 10 ^ 15) * π
/-- The `h` of the rule, for the positions `(x1, y1)` and `(x2, y2)`. -/
def h (x1 y1 x2 y2 : ℤ) : ℝ := (1 - cos (rad y1 - rad y2)) / 2 + cos (rad y1) * cos (rad y2) * (1 - cos (rad x1 - rad x2)) / 2
def distance (x1 y1 x2 y2 : ℤ) : ℝ := 2 * radius * arcsin √(h x1 y1 x2 y2)
/-- The nearest whole number, and of two the larger. -/
def whole (d : ℝ) : ℤ := ⌊d + 1 / 2⌋
/-- A position of the rule. -/
def right (x y : ℤ) : Prop := -180000000000000000 ≤ x ∧ x ≤ 180000000000000000 ∧ -60000000000000000 ≤ y ∧ y ≤ 60000000000000000
/-- The square of the straight line as the program has it. -/
def straight (x1 y1 x2 y2 : ℤ) : ℤ := Vox.gap (Vox.across x1 y1) (Vox.along x1 y1) (Vox.up y1) (Vox.across x2 y2) (Vox.along x2 y2) (Vox.up y2)

/-! ## The series -/

theorem series (x : ℝ) (n : ℕ) (hx : |x| / (2 * n + 1) ≤ 1 / 2) :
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

/-- Pi to 40 digits: the sine of the number is that of the difference. -/
theorem pi_near : |(Vox.pi40 : ℝ) / Vox.ten40 - π| ≤ 1.6 / 10 ^ 40 := by
  have g := pi_gt_d20; have l := pi_lt_d20
  have e0 : (Vox.pi40 : ℝ) / Vox.ten40 = 3.1415926535897932384626433832795028841971 := by norm_num [Vox.pi40, Vox.ten40]
  rw [e0]; clear e0
  have s := (series 3.1415926535897932384626433832795028841971 30 (by rw [abs_of_pos (by norm_num)]; norm_num)).2
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 3.1415926535897932384626433832795028841971)] at s
  have r : |∑ k ∈ Finset.range 30, (-1) ^ k * (3.1415926535897932384626433832795028841971 : ℝ) ^ (2 * k + 1) / (2 * k + 1).factorial| ≤ 0.9 / 10 ^ 40 := by
    norm_num [Finset.sum_range_succ, Nat.factorial, abs_le]
  have t : (3.1415926535897932384626433832795028841971 : ℝ) ^ (2 * 30) / (2 * 30).factorial * 2 ≤ 0.1 / 10 ^ 40 := by norm_num [Nat.factorial]
  have u : |sin 3.1415926535897932384626433832795028841971| ≤ 1 / 10 ^ 40 := by
    rw [abs_le] at *; constructor <;> linarith [s.1, s.2, r.1, r.2]
  generalize e : (3.1415926535897932384626433832795028841971 : ℝ) = p at *
  rw [← sin_pi_sub] at u
  have k (d : ℝ) (h0 : 0 ≤ d) (h1 : d ≤ 1) (h2 : sin d ≤ 1 / 10 ^ 40) : d ≤ 1.6 / 10 ^ 40 := by
    have m := mul_le_sin h0 (by linarith)
    have : 0.63 * d ≤ 2 / π * d := by apply mul_le_mul_of_nonneg_right _ h0; rw [le_div_iff₀ (by linarith)]; linarith
    linarith
  obtain ⟨u1, u2⟩ := abs_le.1 u
  have w1 : -1 ≤ π - p := by rw [← e]; linarith
  have w2 : π - p ≤ 1 := by rw [← e]; linarith
  rw [abs_le]; rcases le_total 0 (π - p) with c | c
  · have := k _ c w2 u2; constructor <;> linarith [show (0 : ℝ) ≤ 1.6 / 10 ^ 40 by norm_num]
  · have := k (-(π - p)) (by linarith) (by linarith) (by rw [sin_neg]; linarith); constructor <;> linarith [show (0 : ℝ) ≤ 1.6 / 10 ^ 40 by norm_num]

/-! ## Steps in whole numbers -/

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
theorem unit_floor (n : ℤ) {d : ℤ} (h : 0 < d) : |((n / d : ℤ) : ℝ) / K - n / d / K| ≤ ε := by
  obtain ⟨h1, h2⟩ := floor n h
  rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0:ℝ) < K)]
  gcongr; rw [abs_le]; constructor <;> linarith
/-- The product of two numbers in units, over `k`. -/
theorem product {x y k : ℤ} {X Y a b M N : ℝ} (hk : 1 ≤ k) (hx : |x / K - X| ≤ a) (hy : |y / K - Y| ≤ b) (hX : |X| ≤ M) (hY : |Y| ≤ N) :
    |((x * y / (k * Vox.one) : ℤ) : ℝ) / K - X * Y / k| ≤ (a * (N + b) + M * b) / k + ε := by
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h := unit_floor (x * y) (d := k * Vox.one) (by unfold Vox.one; positivity)
  have e : ((x * y : ℤ) : ℝ) / ((k * Vox.one : ℤ) : ℝ) / K = (x / K) * (y / K) / k := by push_cast [Vox.one]; field_simp
  rw [e] at h
  generalize (x:ℝ) / K = x' at *; generalize (y:ℝ) / K = y' at *
  have p : |x' * y' - X * Y| ≤ a * (N + b) + M * b := by
    have : x' * y' - X * Y = (x' - X) * y' + X * (y' - Y) := by ring
    rw [this]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have : |y'| ≤ N + b := by have := abs_sub_abs_le_abs_sub y' Y; linarith
    have := abs_nonneg y'; have := abs_nonneg X; have := abs_nonneg (x' - X); have := abs_nonneg (y' - Y)
    gcongr <;> linarith
  have q : |x' * y' / k - X * Y / k| ≤ (a * (N + b) + M * b) / k := by
    rw [← sub_div, abs_div, abs_of_pos (by linarith : (0:ℝ) < k)]; gcongr
  have := abs_add_le (((x * y / (k * Vox.one) : ℤ) : ℝ) / K - x' * y' / k) (x' * y' / k - X * Y / k)
  rw [sub_add_sub_cancel] at this; linarith
/-- The same without a divisor. -/
theorem product1 {x y : ℤ} {X Y a b M N : ℝ} (hx : |x / K - X| ≤ a) (hy : |y / K - Y| ≤ b) (hX : |X| ≤ M) (hY : |Y| ≤ N) :
    |((x * y / Vox.one : ℤ) : ℝ) / K - X * Y| ≤ a * (N + b) + M * b + ε := by
  have := product (k := 1) le_rfl hx hy hX hY; simpa using this

/-! ## Cosine and sine -/

theorem bracket_near {k x y : ℤ} {X Y b : ℝ} (c : ℝ) (hk : 1 ≤ k) (hx : |x / K - X| ≤ 8 * ε) (hX : 0 ≤ X ∧ X ≤ 9.93) (hy : |y / K - Y| ≤ b * ε)
    (hY : 0 ≤ Y ∧ Y ≤ 1) (hc : (8 * (1 + b * ε) + 9.93 * b) / k + 1 ≤ c) : |(Vox.bracket k x y : ℝ) / K - (1 - X * Y / k)| ≤ c * ε := by
  have p := product hk hx hy (M := 9.93) (N := 1) (by rw [abs_of_nonneg hX.1]; exact hX.2) (by rw [abs_of_nonneg hY.1]; exact hY.2)
  have e : (Vox.bracket k x y : ℝ) / K - (1 - X * Y / k) = -(((x * y / (k * Vox.one) : ℤ) : ℝ) / K - X * Y / k) := by
    unfold Vox.bracket; push_cast [Vox.one]; ring
  rw [e, abs_neg]; refine p.trans ?_
  calc (8 * ε * (1 + b * ε) + 9.93 * (b * ε)) / k + ε = ((8 * (1 + b * ε) + 9.93 * b) / k + 1) * ε := by ring
    _ ≤ c * ε := by gcongr
theorem bracket_range {k : ℤ} {X Y : ℝ} (hk : 12 ≤ k) (hX : 0 ≤ X ∧ X ≤ 9.93) (hY : 0 ≤ Y ∧ Y ≤ 1) : 0 ≤ 1 - X * Y / k ∧ 1 - X * Y / k ≤ 1 := by
  have k1 : (12:ℝ) ≤ k := by exact_mod_cast hk
  have q : 0 ≤ X * Y / k ∧ X * Y / k ≤ 1 := by
    have : X * Y ≤ 9.93 * 1 := mul_le_mul hX.2 hY.2 hY.1 (by norm_num)
    exact ⟨div_nonneg (mul_nonneg hX.1 hY.1) (by linarith), by rw [div_le_one (by linarith)]; linarith⟩
  exact ⟨by linarith, by linarith⟩
/-- A bracket with a divisor from 20 on keeps the error below 4 units. -/
theorem bracket_far {k x y : ℤ} {X Y : ℝ} (hk : 20 ≤ k) (hx : |x / K - X| ≤ 8 * ε) (hX : 0 ≤ X ∧ X ≤ 9.93) (hy : |y / K - Y| ≤ 4 * ε ∧ 0 ≤ Y ∧ Y ≤ 1) :
    |(Vox.bracket k x y : ℝ) / K - (1 - X * Y / k)| ≤ 4 * ε ∧ 0 ≤ 1 - X * Y / k ∧ 1 - X * Y / k ≤ 1 := by
  have k1 : (20:ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨bracket_near 4 (by linarith) hx hX hy.1 hy.2 ?_, bracket_range (by linarith) hX hy.2⟩
  have : (8 * (1 + 4 * ε) + 9.93 * 4) / k ≤ (8 * (1 + 4 * ε) + 9.93 * 4) / 20 := by gcongr
  refine (add_le_add_left this 1).trans ?_; norm_num

theorem bracket_small {X Y : ℝ} (hX : 0 ≤ X ∧ X ≤ 9.93) (hY : 0 ≤ Y ∧ Y ≤ 1) : |1 - X * Y / ((6 : ℤ) : ℝ)| ≤ 1 := by
  have := mul_le_mul hX.2 hY.2 hY.1 (by norm_num : (0 : ℝ) ≤ 9.93)
  have := mul_nonneg hX.1 hY.1
  rw [abs_le]; push_cast; constructor <;> linarith
theorem waves_near {v : ℤ} {V : ℝ} (hv : |v / K - V| ≤ 1.001 * ε) (hV : |V| ≤ 3.15) :
    |(Vox.cosine v : ℝ) / K - cos V| ≤ 32 * ε ∧ |(Vox.sine v : ℝ) / K - sin V| ≤ 32 * ε := by
  obtain ⟨tc, ts⟩ := series V 24 (by norm_num; linarith)
  have tb : |V| ^ (2 * 24) / (2 * 24).factorial * 2 ≤ ε := by
    calc |V| ^ (2 * 24) / (2 * 24).factorial * 2 ≤ 3.15 ^ (2 * 24) / (2 * 24).factorial * 2 := by gcongr
      _ ≤ ε := by norm_num [Nat.factorial]
  have hX : 0 ≤ V ^ 2 ∧ V ^ 2 ≤ 9.93 := ⟨sq_nonneg _, by rw [← sq_abs]; nlinarith [abs_nonneg V]⟩
  have hx : |((v * v / Vox.one : ℤ) : ℝ) / K - V ^ 2| ≤ 8 * ε := by rw [sq]; refine (product1 hv hv hV hV).trans ?_; norm_num
  have h1 : |((Vox.one : ℤ) : ℝ) / K - 1| ≤ 4 * ε ∧ (0:ℝ) ≤ 1 ∧ (1:ℝ) ≤ 1 := by norm_num [Vox.one]
  constructor
  · unfold Vox.cosine Vox.cosine_end
    generalize v * v / Vox.one = x at *
    have b := bracket_far (k := 30) (by norm_num) hx hX (bracket_far (k := 56) (by norm_num) hx hX (bracket_far (k := 90) (by norm_num) hx hX
      (bracket_far (k := 132) (by norm_num) hx hX (bracket_far (k := 182) (by norm_num) hx hX (bracket_far (k := 240) (by norm_num) hx hX
      (bracket_far (k := 306) (by norm_num) hx hX (bracket_far (k := 380) (by norm_num) hx hX (bracket_far (k := 462) (by norm_num) hx hX
      (bracket_far (k := 552) (by norm_num) hx hX (bracket_far (k := 650) (by norm_num) hx hX (bracket_far (k := 756) (by norm_num) hx hX
      (bracket_far (k := 870) (by norm_num) hx hX (bracket_far (k := 992) (by norm_num) hx hX (bracket_far (k := 1122) (by norm_num) hx hX
      (bracket_far (k := 1260) (by norm_num) hx hX (bracket_far (k := 1406) (by norm_num) hx hX (bracket_far (k := 1560) (by norm_num) hx hX
      (bracket_far (k := 1722) (by norm_num) hx hX (bracket_far (k := 1892) (by norm_num) hx hX (bracket_far (k := 2070) (by norm_num) hx hX h1))))))))))))))))))))
    have b2 := bracket_near (k := 12) 5 (by norm_num) hx hX b.1 b.2 (by norm_num)
    have b1 := bracket_near (k := 2) 31 (by norm_num) hx hX b2 (bracket_range (by norm_num) hX b.2) (by norm_num)
    dsimp only
    refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans ((add_le_add b1 (tc.trans tb)).trans (by norm_num)))
    congr 1; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; push_cast; ring
  · unfold Vox.sine Vox.sine_end
    generalize v * v / Vox.one = x at *
    have b := bracket_far (k := 20) (by norm_num) hx hX (bracket_far (k := 42) (by norm_num) hx hX (bracket_far (k := 72) (by norm_num) hx hX
      (bracket_far (k := 110) (by norm_num) hx hX (bracket_far (k := 156) (by norm_num) hx hX (bracket_far (k := 210) (by norm_num) hx hX
      (bracket_far (k := 272) (by norm_num) hx hX (bracket_far (k := 342) (by norm_num) hx hX (bracket_far (k := 420) (by norm_num) hx hX
      (bracket_far (k := 506) (by norm_num) hx hX (bracket_far (k := 600) (by norm_num) hx hX (bracket_far (k := 702) (by norm_num) hx hX
      (bracket_far (k := 812) (by norm_num) hx hX (bracket_far (k := 930) (by norm_num) hx hX (bracket_far (k := 1056) (by norm_num) hx hX
      (bracket_far (k := 1190) (by norm_num) hx hX (bracket_far (k := 1332) (by norm_num) hx hX (bracket_far (k := 1482) (by norm_num) hx hX
      (bracket_far (k := 1640) (by norm_num) hx hX (bracket_far (k := 1806) (by norm_num) hx hX (bracket_far (k := 1980) (by norm_num) hx hX
      (bracket_far (k := 2162) (by norm_num) hx hX h1)))))))))))))))))))))
    have b1 := bracket_near (k := 6) 9 (by norm_num) hx hX b.1 b.2 (by norm_num)
    have p := product1 hv b1 hV (bracket_small hX b.2)
    dsimp only
    refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans ((add_le_add p (ts.trans tb)).trans (by norm_num)))
    congr 1; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; push_cast; ring

theorem angle_near {v : ℤ} (h1 : -(180 * 10 ^ 15) ≤ v) (h2 : v ≤ 180 * 10 ^ 15) : |(Vox.angle v : ℝ) / K - rad v| ≤ 1.001 * ε ∧ |rad v| ≤ 3.15 := by
  have a1 : (-(180 * 10 ^ 15) : ℝ) ≤ v := by exact_mod_cast h1
  have a2 : (v : ℝ) ≤ 180 * 10 ^ 15 := by exact_mod_cast h2
  have t : |(v : ℝ) / (180 * 10 ^ 15)| ≤ 1 := by rw [abs_le]; constructor <;> [rw [le_div_iff₀ (by norm_num)]; rw [div_le_iff₀ (by norm_num)]] <;> linarith
  constructor
  · have f := unit_floor (v * Vox.pi40 * Vox.one) (d := 180000000000000000 * Vox.ten40) (by norm_num [Vox.ten40])
    have e : ((v * Vox.pi40 * Vox.one : ℤ) : ℝ) / ((180000000000000000 * Vox.ten40 : ℤ) : ℝ) / K = v / (180 * 10 ^ 15) * (Vox.pi40 / Vox.ten40) := by
      push_cast [Vox.one, Vox.ten40]; ring
    rw [e] at f
    have g : |(v : ℝ) / (180 * 10 ^ 15) * (Vox.pi40 / Vox.ten40) - rad v| ≤ 1.6 / 10 ^ 40 := by
      unfold rad; rw [← mul_sub, abs_mul]
      calc _ ≤ 1 * (1.6 / 10 ^ 40 : ℝ) := mul_le_mul t pi_near (abs_nonneg _) (by norm_num)
        _ = _ := one_mul _
    unfold Vox.angle
    refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans ((add_le_add f g).trans (by norm_num)))
    congr 1; ring
  · unfold rad; rw [abs_mul, abs_of_pos pi_pos]
    have := pi_lt_d2; nlinarith [pi_pos, abs_nonneg ((v : ℝ) / (180 * 10 ^ 15))]
theorem waves {v : ℤ} (h1 : -(180 * 10 ^ 15) ≤ v) (h2 : v ≤ 180 * 10 ^ 15) :
    |(Vox.cosine (Vox.angle v) : ℝ) / K - cos (rad v)| ≤ 32 * ε ∧ |(Vox.sine (Vox.angle v) : ℝ) / K - sin (rad v)| ≤ 32 * ε :=
  waves_near (angle_near h1 h2).1 (angle_near h1 h2).2

/-! ## The straight line -/

theorem spot_near {x y : ℤ} (r : right x y) : |(Vox.across x y : ℝ) / K - cos (rad y) * cos (rad x)| ≤ 66 * ε ∧
    |(Vox.along x y : ℝ) / K - cos (rad y) * sin (rad x)| ≤ 66 * ε ∧ |(Vox.up y : ℝ) / K - sin (rad y)| ≤ 66 * ε := by
  obtain ⟨r1, r2, r3, r4⟩ := r
  obtain ⟨cx, sx⟩ := waves r1 r2
  obtain ⟨cy, sy⟩ := waves (v := y) (by linarith) (by linarith)
  refine ⟨(product1 cy cx (abs_cos_le_one _) (abs_cos_le_one _)).trans (by norm_num), (product1 cy sx (abs_cos_le_one _) (abs_sin_le_one _)).trans (by norm_num),
    sy.trans (by norm_num)⟩
theorem square_near {a d : ℤ} {A D : ℝ} (ha : |a / K - A| ≤ 66 * ε) (hd : |d / K - D| ≤ 66 * ε) (hA : |A| ≤ 1) (hD : |D| ≤ 1) :
    |((a - d) * (a - d) : ℝ) / K ^ 2 - (A - D) ^ 2| ≤ 529 * ε := by
  have e : ((a - d) * (a - d) : ℝ) / K ^ 2 = (a / K - d / K) ^ 2 := by ring
  rw [e]; generalize (a : ℝ) / K = a' at *; generalize (d : ℝ) / K = d' at *
  have f : (a' - d') ^ 2 - (A - D) ^ 2 = ((a' - A) - (d' - D)) * ((a' - A) - (d' - D) + 2 * (A - D)) := by ring
  rw [f, abs_mul]
  have g : |(a' - A) - (d' - D)| ≤ 132 * ε := (abs_sub _ _).trans (by linarith)
  have k : |(a' - A) - (d' - D) + 2 * (A - D)| ≤ 4.001 := by
    refine (abs_add_le _ _).trans ?_
    have : |2 * (A - D)| ≤ 4 := by rw [abs_mul, abs_two]; have := abs_sub A D; linarith
    have : 132 * ε ≤ 0.001 := by norm_num
    linarith
  calc _ ≤ 132 * ε * 4.001 := mul_le_mul g k (abs_nonneg _) (by norm_num)
    _ ≤ _ := by norm_num
theorem unit_product {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀ ha (abs_nonneg _) hb
/-- The square of the straight line is four times the `h` of the rule. -/
theorem straight_near {x1 y1 x2 y2 : ℤ} (p : right x1 y1) (q : right x2 y2) : |(straight x1 y1 x2 y2 : ℝ) / K ^ 2 - 4 * h x1 y1 x2 y2| ≤ 1600 * ε := by
  obtain ⟨a1, b1, c1⟩ := spot_near p; obtain ⟨a2, b2, c2⟩ := spot_near q
  have s1 := square_near a1 a2 (unit_product (abs_cos_le_one _) (abs_cos_le_one _)) (unit_product (abs_cos_le_one _) (abs_cos_le_one _))
  have s2 := square_near b1 b2 (unit_product (abs_cos_le_one _) (abs_sin_le_one _)) (unit_product (abs_cos_le_one _) (abs_sin_le_one _))
  have s3 := square_near c1 c2 (abs_sin_le_one _) (abs_sin_le_one _)
  have e : 4 * h x1 y1 x2 y2 = (cos (rad y1) * cos (rad x1) - cos (rad y2) * cos (rad x2)) ^ 2 + (cos (rad y1) * sin (rad x1) - cos (rad y2) * sin (rad x2)) ^ 2
      + (sin (rad y1) - sin (rad y2)) ^ 2 := by
    unfold h; rw [cos_sub, cos_sub]
    have u1 := sin_sq_add_cos_sq (rad x1); have u2 := sin_sq_add_cos_sq (rad x2); have v1 := sin_sq_add_cos_sq (rad y1); have v2 := sin_sq_add_cos_sq (rad y2)
    generalize sin (rad x1) = sx1 at *; generalize cos (rad x1) = cx1 at *; generalize sin (rad x2) = sx2 at *; generalize cos (rad x2) = cx2 at *
    generalize sin (rad y1) = sy1 at *; generalize cos (rad y1) = cy1 at *; generalize sin (rad y2) = sy2 at *; generalize cos (rad y2) = cy2 at *
    linear_combination (-cy1 ^ 2) * u1 - cy2 ^ 2 * u2 - v1 - v2
  rw [e]; unfold straight Vox.gap; push_cast
  refine le_trans (le_of_eq ?_) ((abs_add_three _ _ _).trans ((add_le_add (add_le_add s1 s2) s3).trans (by norm_num)))
  congr 1; ring

theorem h_range (x1 y1 x2 y2 : ℤ) : 0 ≤ h x1 y1 x2 y2 ∧ h x1 y1 x2 y2 ≤ 1 := by
  unfold h; rw [cos_sub, cos_sub]
  have u1 := sin_sq_add_cos_sq (rad x1); have u2 := sin_sq_add_cos_sq (rad x2); have v1 := sin_sq_add_cos_sq (rad y1); have v2 := sin_sq_add_cos_sq (rad y2)
  generalize sin (rad x1) = sx1 at *; generalize cos (rad x1) = cx1 at *; generalize sin (rad x2) = sx2 at *; generalize cos (rad x2) = cx2 at *
  generalize sin (rad y1) = sy1 at *; generalize cos (rad y1) = cy1 at *; generalize sin (rad y2) = sy2 at *; generalize cos (rad y2) = cy2 at *
  constructor
  · have := add_nonneg (add_nonneg (sq_nonneg (cy1 * cx1 - cy2 * cx2)) (sq_nonneg (cy1 * sx1 - cy2 * sx2))) (sq_nonneg (sy1 - sy2))
    linear_combination (1 / 4) * this + (cy1 ^ 2 / 4) * u1 + (cy2 ^ 2 / 4) * u2 + (1 / 4) * v1 + (1 / 4) * v2
  · have := add_nonneg (add_nonneg (sq_nonneg (cy1 * cx1 + cy2 * cx2)) (sq_nonneg (cy1 * sx1 + cy2 * sx2))) (sq_nonneg (sy1 + sy2))
    linear_combination (1 / 4) * this + (cy1 ^ 2 / 4) * u1 + (cy2 ^ 2 / 4) * u2 + (1 / 4) * v1 + (1 / 4) * v2
/-- The angle between the two positions, seen from the middle of the sphere. -/
def apart (x1 y1 x2 y2 : ℤ) : ℝ := 2 * arcsin √(h x1 y1 x2 y2)
theorem apart_right (x1 y1 x2 y2 : ℤ) : distance x1 y1 x2 y2 = radius * apart x1 y1 x2 y2 ∧ 0 ≤ apart x1 y1 x2 y2 ∧ apart x1 y1 x2 y2 ≤ π ∧
    4 * h x1 y1 x2 y2 = 2 * (1 - cos (apart x1 y1 x2 y2)) := by
  obtain ⟨h0, h1⟩ := h_range x1 y1 x2 y2
  have s0 := sqrt_nonneg (h x1 y1 x2 y2); have s1 : √(h x1 y1 x2 y2) ≤ 1 := sqrt_le_one.2 h1
  refine ⟨by unfold distance apart; ring, by have := arcsin_nonneg.2 s0; unfold apart; linarith, by have := arcsin_le_pi_div_two √(h x1 y1 x2 y2); unfold apart; linarith, ?_⟩
  unfold apart; rw [cos_two_mul, cos_sq', sin_arcsin (by linarith) s1, sq_sqrt h0]; ring

/-! ## Half a metre more -/

/-- The angle of `m` and a half metres. -/
def half (m : ℤ) : ℝ := (m + 1 / 2) / radius
theorem half_range {m : ℤ} (h0 : 0 ≤ m) (h1 : m < Vox.last_metre) : 0.00000007 ≤ half m ∧ half m ≤ π - 0.0000001 := by
  have a : (0 : ℝ) ≤ m := by exact_mod_cast h0
  have b : (m : ℝ) + 1 ≤ 20015114 := by unfold Vox.last_metre at h1; exact_mod_cast h1
  have := pi_gt_d20; unfold half radius; constructor
  · rw [le_div_iff₀ (by norm_num)]; linarith
  · rw [div_le_iff₀ (by norm_num)]; linarith
theorem step_near {m : ℤ} (h0 : 0 ≤ m) (h1 : m < Vox.last_metre) : |(Vox.step m : ℝ) / K - 2 * (1 - cos (half m))| ≤ 64 * ε := by
  obtain ⟨a, b⟩ := half_range h0 h1
  have f := unit_floor (5 * (2 * m + 1) * Vox.one) (d := 63710088) (by norm_num)
  have e : ((5 * (2 * m + 1) * Vox.one : ℤ) : ℝ) / ((63710088 : ℤ) : ℝ) / K = half m := by unfold half radius; push_cast [Vox.one]; ring
  rw [e] at f
  have w := (waves_near (v := Vox.turn m) (V := half m) (f.trans (by norm_num)) (by rw [abs_of_nonneg (by linarith)]; have := pi_lt_d2; linarith)).1
  have g : (Vox.step m : ℝ) / K - 2 * (1 - cos (half m)) = -(2 * ((Vox.cosine (Vox.turn m) : ℝ) / K - cos (half m))) := by unfold Vox.step; push_cast [Vox.one]; ring
  rw [g, abs_neg, abs_mul, abs_two]; linarith

/-- Two angles are as far from each other as their cosines at most by the factor 10^8, when one is that of a half metre. -/
theorem cos_far {a b : ℝ} (a0 : 0.00000007 ≤ a) (a1 : a ≤ π - 0.0000001) (b0 : 0 ≤ b) (b1 : b ≤ π) : |a - b| ≤ 10 ^ 8 * |cos a - cos b| := by
  have p := pi_gt_d2; have p2 := pi_lt_d2
  have k (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ π / 2) : 0.63 * x ≤ sin x := by
    have m := mul_le_sin h0 h1
    have : 0.63 * x ≤ 2 / π * x := by apply mul_le_mul_of_nonneg_right _ h0; rw [le_div_iff₀ (by linarith)]; linarith
    linarith
  have s : 0.00000002 ≤ sin ((a + b) / 2) := by
    rcases le_total ((a + b) / 2) (π / 2) with c | c
    · have := k _ (by linarith) c; linarith
    · have := k (π - (a + b) / 2) (by linarith) (by linarith); rw [sin_pi_sub] at this; linarith
  have t : 0.63 * |(a - b) / 2| ≤ |sin ((a - b) / 2)| := by
    rcases le_total 0 ((a - b) / 2) with c | c
    · rw [abs_of_nonneg c]; exact (k _ c (by linarith)).trans (le_abs_self _)
    · rw [abs_of_nonpos c, ← abs_neg, ← sin_neg]; exact (k _ (by linarith) (by linarith)).trans (le_abs_self _)
  rw [cos_sub_cos, abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ sin ((a + b) / 2))]
  rw [abs_div, abs_two] at t; norm_num
  have := abs_nonneg (sin ((a - b) / 2))
  nlinarith [abs_nonneg (a - b)]

variable {x1 y1 x2 y2 : ℤ}
theorem half_metres (m : ℤ) : (m : ℝ) + 1 / 2 = radius * half m := by unfold half radius; field_simp
/-- `beyond`: the distance is more than `m` and a half metres. -/
theorem beyond_right (p : right x1 y1) (q : right x2 y2) {m : ℤ} (h0 : 0 ≤ m) (h1 : m < Vox.last_metre) (b : Vox.beyond (straight x1 y1 x2 y2) m) :
    (m : ℝ) + 1 / 2 < distance x1 y1 x2 y2 := by
  obtain ⟨e, a0, a1, c⟩ := apart_right x1 y1 x2 y2; obtain ⟨r0, r1⟩ := half_range h0 h1
  have n := straight_near p q; have s := step_near h0 h1; rw [c] at n
  have b' : (Vox.step m : ℝ) * K + 10 ^ 41 ≤ straight x1 y1 x2 y2 := by unfold Vox.beyond Vox.one Vox.doubt at b; exact_mod_cast b
  have b2 : (Vox.step m : ℝ) / K + 100000 * ε ≤ straight x1 y1 x2 y2 / K ^ 2 := by rw [le_div_iff₀ (by norm_num)]; linarith
  rw [abs_le] at n s
  have k : cos (apart x1 y1 x2 y2) < cos (half m) := by linarith [n.1, n.2, s.1, s.2]
  rw [e, half_metres]
  apply mul_lt_mul_of_pos_left _ (by norm_num [radius])
  by_contra l; push Not at l
  exact absurd (cos_le_cos_of_nonneg_of_le_pi a0 (by linarith) l) (by linarith)
/-- `short`: the distance is less than `m` and a half metres. -/
theorem short_right (p : right x1 y1) (q : right x2 y2) {m : ℤ} (h0 : 0 ≤ m) (h1 : m < Vox.last_metre) (b : Vox.short (straight x1 y1 x2 y2) m) :
    distance x1 y1 x2 y2 < (m : ℝ) + 1 / 2 := by
  obtain ⟨e, a0, a1, c⟩ := apart_right x1 y1 x2 y2; obtain ⟨r0, r1⟩ := half_range h0 h1
  have n := straight_near p q; have s := step_near h0 h1; rw [c] at n
  have b' : (straight x1 y1 x2 y2 : ℝ) + 10 ^ 41 ≤ Vox.step m * K := by unfold Vox.short Vox.one Vox.doubt at b; exact_mod_cast b
  have b2 : (straight x1 y1 x2 y2 : ℝ) / K ^ 2 + 100000 * ε ≤ Vox.step m / K := by rw [← sub_nonneg]; have : 0 ≤ (Vox.step m * K - ((straight x1 y1 x2 y2 : ℝ) + 10 ^ 41)) / K ^ 2 := div_nonneg (by linarith) (by norm_num); linarith
  rw [abs_le] at n s
  have k : cos (half m) < cos (apart x1 y1 x2 y2) := by linarith [n.1, n.2, s.1, s.2]
  rw [e, half_metres]
  apply mul_lt_mul_of_pos_left _ (by norm_num [radius])
  by_contra l; push Not at l
  exact absurd (cos_le_cos_of_nonneg_of_le_pi (by linarith) a1 l) (by linarith)
/-- Neither of the two: the distance is less than 10^-15 m from `m` and a half metres. -/
theorem doubt_right (p : right x1 y1) (q : right x2 y2) {m : ℤ} (h0 : 0 ≤ m) (h1 : m < Vox.last_metre) (b : ¬ Vox.beyond (straight x1 y1 x2 y2) m)
    (t : ¬ Vox.short (straight x1 y1 x2 y2) m) : |distance x1 y1 x2 y2 - ((m : ℝ) + 1 / 2)| < 1 / 10 ^ 15 := by
  obtain ⟨e, a0, a1, c⟩ := apart_right x1 y1 x2 y2; obtain ⟨r0, r1⟩ := half_range h0 h1
  have n := straight_near p q; have s := step_near h0 h1; rw [c] at n
  have b' : (straight x1 y1 x2 y2 : ℝ) < Vox.step m * K + 10 ^ 41 := by unfold Vox.beyond Vox.one Vox.doubt at b; push Not at b; exact_mod_cast b
  have t' : (Vox.step m : ℝ) * K < straight x1 y1 x2 y2 + 10 ^ 41 := by unfold Vox.short Vox.one Vox.doubt at t; push Not at t; exact_mod_cast t
  have b2 : (straight x1 y1 x2 y2 : ℝ) / K ^ 2 < Vox.step m / K + 100000 * ε := by rw [div_lt_iff₀ (by norm_num)]; linarith
  have t2 : (Vox.step m : ℝ) / K < straight x1 y1 x2 y2 / K ^ 2 + 100000 * ε := by rw [← sub_lt_iff_lt_add, lt_div_iff₀ (by norm_num)]; linarith
  rw [abs_le] at n s
  have k : |cos (half m) - cos (apart x1 y1 x2 y2)| ≤ 1.02 / 10 ^ 31 / 2 := by rw [abs_le]; constructor <;> linarith [n.1, n.2, s.1, s.2]
  have f := cos_far r0 r1 a0 a1
  rw [e, half_metres, ← mul_sub, abs_mul, abs_of_pos (by norm_num [radius]), abs_sub_comm]
  calc radius * |half m - apart x1 y1 x2 y2| ≤ radius * (10 ^ 8 * (1.02 / 10 ^ 31 / 2)) := by unfold radius; gcongr; exact f.trans (by gcongr)
    _ < _ := by norm_num [radius]

/-! ## Whole metres -/

/-- The rounded distance is one of the numbers that the program tries. -/
theorem whole_range (x1 y1 x2 y2 : ℤ) : 0 ≤ whole (distance x1 y1 x2 y2) ∧ whole (distance x1 y1 x2 y2) ≤ Vox.last_metre := by
  obtain ⟨e, a0, a1, -⟩ := apart_right x1 y1 x2 y2; have := pi_lt_d20
  unfold whole; rw [e]; constructor
  · apply Int.floor_nonneg.2; have : 0 ≤ radius * apart x1 y1 x2 y2 := mul_nonneg (by norm_num [radius]) a0; linarith
  · rw [← Int.lt_add_one_iff, Int.floor_lt]; unfold radius Vox.last_metre; push_cast; linarith
/-- The number that the program finds: the one before it is passed, and it is not. -/
def found (g m : ℤ) : Prop := 0 ≤ m ∧ m ≤ Vox.last_metre ∧ (m = 0 ∨ Vox.beyond g (m - 1)) ∧ (m = Vox.last_metre ∨ ¬ Vox.beyond g m)
def sure (g m : ℤ) : Prop := m = Vox.last_metre ∨ Vox.short g m
theorem found_low (p : right x1 y1) (q : right x2 y2) {m : ℤ} (f : found (straight x1 y1 x2 y2) m) : m ≤ whole (distance x1 y1 x2 y2) := by
  obtain ⟨m0, m1, b, -⟩ := f; rcases b with rfl | b
  · exact (whole_range x1 y1 x2 y2).1
  · rcases eq_or_lt_of_le m0 with rfl | m0
    · exact (whole_range x1 y1 x2 y2).1
    · have := beyond_right p q (by linarith) (by linarith) b
      unfold whole; rw [Int.le_floor]; push_cast at this; linarith
/-- When it is sure it is the distance, rounded to whole metres. -/
theorem found_sure (p : right x1 y1) (q : right x2 y2) {m : ℤ} (f : found (straight x1 y1 x2 y2) m) (s : sure (straight x1 y1 x2 y2) m) : m = whole (distance x1 y1 x2 y2) := by
  apply le_antisymm (found_low p q f); rcases s with rfl | s
  · exact (whole_range x1 y1 x2 y2).2
  · rcases eq_or_lt_of_le f.2.1 with rfl | m1
    · exact (whole_range x1 y1 x2 y2).2
    · have := short_right p q f.1 m1 s
      unfold whole; rw [← Int.lt_add_one_iff, Int.floor_lt]; push_cast; linarith
/-- When it is not, the distance is less than 10^-15 m from a half. -/
theorem found_close (p : right x1 y1) (q : right x2 y2) {m : ℤ} (f : found (straight x1 y1 x2 y2) m) (s : ¬ sure (straight x1 y1 x2 y2) m) :
    |distance x1 y1 x2 y2 - ((m : ℝ) + 1 / 2)| < 1 / 10 ^ 15 := by
  unfold sure at s; push Not at s
  exact doubt_right p q f.1 (lt_of_le_of_ne f.2.1 s.1) (f.2.2.2.resolve_left s.1) s.2
/-- The bound for half a metre more grows with the metres: the premise of nearest_laws.ml. -/
theorem step_grows {d e : ℤ} (h0 : 0 ≤ d) (l : d < e) (h1 : e < Vox.last_metre) : Vox.step d < Vox.step e := by
  obtain ⟨d0, d1⟩ := half_range h0 (l.trans h1); obtain ⟨e0, e1⟩ := half_range (h0.trans l.le) h1
  have a := step_near h0 (l.trans h1); have b := step_near (h0.trans l.le) h1
  have l' : (d : ℝ) + 1 ≤ e := by exact_mod_cast l
  have g : 0.0000001 ≤ half e - half d := by unfold half; rw [← sub_div]; unfold radius; rw [le_div_iff₀ (by norm_num)]; linarith
  have c := cos_far d0 d1 (by linarith : 0 ≤ half e) (by linarith)
  have i : cos (half e) < cos (half d) := cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  rw [abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ half e - half d), abs_of_pos (by linarith)] at c
  rw [abs_le] at a b
  have f : (Vox.step d : ℝ) / K < Vox.step e / K := by have : 64 * ε + 64 * ε < 2 * (0.0000001 / 10 ^ 8) := by norm_num
                                                       linarith [a.1, a.2, b.1, b.2]
  have := (div_lt_div_iff_of_pos_right (by norm_num)).1 f; exact_mod_cast this
/-- There is one such number. -/
theorem found_one {g m n : ℤ} (a : found g m) (b : found g n) : m = n := by
  have k {m n : ℤ} (a : found g m) (b : found g n) : ¬ m < n := by
    intro l
    have m0 := a.1; have n1 := b.2.1
    have u := b.2.2.1.resolve_left (by linarith)
    apply a.2.2.2.resolve_left (by linarith)
    have v : Vox.step m ≤ Vox.step (n - 1) := by
      rcases eq_or_lt_of_le (by linarith : m ≤ n - 1) with e | e
      · rw [e]
      · exact (step_grows m0 e (by linarith)).le
    unfold Vox.beyond at *; have : Vox.step m * Vox.one ≤ Vox.step (n - 1) * Vox.one := mul_le_mul_of_nonneg_right v (by norm_num [Vox.one]); linarith
  exact le_antisymm (not_lt.1 (k b a)) (not_lt.1 (k a b))
/-- The nearest of several: `m i` is the number of the thing `i`, and `n` the smallest. When those with the number `n` are all sure, `n` is the smallest of
the rounded distances, and the things with the number `n` are those at this rounded distance. -/
theorem nearest_right {ι : Type} {x y : ℤ} (p : right x y) (u v m : ι → ℤ) (q : ∀ i, right (u i) (v i)) (f : ∀ i, found (straight x y (u i) (v i)) (m i)) (n : ℤ)
    (l : ∀ i, n ≤ m i) (s : ∀ i, m i = n → sure (straight x y (u i) (v i)) n) (i : ι) :
    n ≤ whole (distance x y (u i) (v i)) ∧ (whole (distance x y (u i) (v i)) = n ↔ m i = n) := by
  have a := found_low p (q i) (f i); have b := l i
  refine ⟨b.trans a, fun e => le_antisymm (by linarith) b, fun e => ?_⟩
  have := found_sure p (q i) (f i) (by rw [e]; exact s i e); rw [← this, e]
end Places
