import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic
import Defs

/-! # The scales of ../number_spec.ml, in `Vox`, are those of section 2 of the rule

`K` is 10^36. A whole number `v` of number_spec.ml stands for `v / K`, and `ε` is one unit, 1 / K. A latitude is `y / d` degrees.
Most of this is taken from ../../zones/lean/Real.lean, where a latitude is a whole number of billionths of a degree. -/
open Real
noncomputable section
namespace Near

local notation "K" => (1000000000000000000000000000000000000 : ℝ)
local notation "ε" => (1 / 1000000000000000000000000000000000000 : ℝ)

/-! ## The rule -/

/-- The nearest whole number, and of two the larger. -/
def round (v : ℝ) : ℤ := ⌊v + 1 / 2⌋
def axis : ℝ := 6378137000
def flattening : ℝ := 1 / 298.257223563
def ecc : ℝ := flattening * (2 - flattening)
/-- The angle of a latitude of `y / d` degrees. -/
def angle (d y : ℤ) : ℝ := y / d * (π / 180)
def w (φ : ℝ) : ℝ := 1 - ecc * sin φ ^ 2
def scaleEast (φ : ℝ) : ℝ := π / 180 * axis * cos φ / √(w φ)
def scaleNorth (φ : ℝ) : ℝ := π / 180 * axis * (1 - ecc) / (w φ * √(w φ))

/-! ## The cosine -/

def cosines (x : ℝ) : ℝ := ∑ k ∈ Finset.range 14, (-1) ^ k * x ^ (2 * k) / (2 * k).factorial

theorem cosines_near {x : ℝ} (hx : |x| ≤ 1.05) : |cosines x - cos x| ≤ 1e-26 := by
  have hn : ‖(x : ℂ) * Complex.I‖ = |x| := by simp
  have h := Complex.exp_bound' (x := x * Complex.I) (n := 28) (by rw [hn]; norm_num; linarith)
  have h2 := (Complex.abs_re_le_norm _).trans h
  rw [Complex.sub_re, Complex.exp_ofReal_mul_I_re, hn] at h2
  have h3 : (∑ m ∈ Finset.range 28, ((x : ℂ) * Complex.I) ^ m / m.factorial).re = cosines x := by
    have ht (m : ℕ) : (((x : ℂ) * Complex.I) ^ m / m.factorial).re = x ^ m / m.factorial * (Complex.I ^ m).re := by
      rw [show ((x : ℂ) * Complex.I) ^ m / m.factorial = ((x ^ m / m.factorial : ℝ) : ℂ) * Complex.I ^ m by push_cast; ring]
      exact Complex.re_ofReal_mul _ _
    have hp (k : ℕ) : (Complex.I ^ (2 * k)).re = (-1) ^ k ∧ (Complex.I ^ (2 * k + 1)).re = 0 := by
      rw [pow_succ, pow_mul, Complex.I_sq]
      have : ((-1 : ℂ)) ^ k = (((-1 : ℝ) ^ k : ℝ) : ℂ) := by push_cast; rfl
      rw [this]; exact ⟨Complex.ofReal_re _, by rw [Complex.re_ofReal_mul, Complex.I_re, mul_zero]⟩
    rw [Complex.re_sum]; simp only [ht]
    have hs (n : ℕ) : ∑ m ∈ Finset.range (2 * n), x ^ m / m.factorial * (Complex.I ^ m).re =
        ∑ k ∈ Finset.range n, (-1) ^ k * x ^ (2 * k) / (2 * k).factorial := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
          Finset.sum_range_succ, (hp n).1, (hp n).2]
        ring
    exact hs 14
  rw [h3, abs_sub_comm] at h2
  refine h2.trans ?_
  have := pow_le_pow_left₀ (abs_nonneg x) hx 28
  calc |x| ^ 28 / (Nat.factorial 28) * 2 ≤ 1.05 ^ 28 / (Nat.factorial 28) * 2 := by gcongr
    _ ≤ 1e-26 := by norm_num [Nat.factorial]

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

/-! ## The nearest whole number -/

theorem clear_right {n d s : ℤ} {V : ℝ} (hd : 0 < d) (h : Vox.clear n d s) (hV : |(n : ℝ) / d - V| ≤ s / d) : round V = Vox.nearest n d := by
  obtain ⟨h1, h2⟩ := h
  unfold Vox.nearest at h1 h2
  unfold round Vox.nearest
  have d0 : (0:ℝ) < d := by exact_mod_cast hd
  have d2 : (0:ℤ) < 2 * d := by linarith
  have a1 := Int.ediv_mul_le (2 * (n - s) + d) d2.ne'
  have a2 := Int.lt_ediv_add_one_mul_self (2 * (n + s) + d) d2
  rw [h1] at a1; rw [h2] at a2
  generalize (2 * n + d) / (2 * d) = q at *
  have b1 : (q:ℝ) * (2 * d) ≤ 2 * (n - s) + d := by exact_mod_cast a1
  have b2 : 2 * ((n:ℝ) + s) + d < ((q:ℝ) + 1) * (2 * d) := by exact_mod_cast a2
  rw [Int.floor_eq_iff]
  obtain ⟨c1, c2⟩ := abs_le.1 hV
  have e1 : (n:ℝ) / d - s / d ≤ V := by linarith
  have e2 : V ≤ (n:ℝ) / d + s / d := by linarith
  rw [← sub_div, div_le_iff₀ d0] at e1; rw [← add_div, le_div_iff₀ d0] at e2
  constructor
  · by_contra k; nlinarith
  · by_contra k; nlinarith

/-- Without `clear` the number is one of the two on either side: it is within a half and the bound of the value. -/
theorem nearest_within {n d s : ℤ} {V : ℝ} (hd : 0 < d) (hV : |(n : ℝ) / d - V| ≤ s / d) : |(Vox.nearest n d : ℝ) - V| ≤ 1 / 2 + s / d := by
  unfold Vox.nearest
  have d0 : (0:ℝ) < d := by exact_mod_cast hd
  obtain ⟨h1, h2⟩ := floor (2 * n + d) (d := 2 * d) (by linarith)
  have e : ((2 * n + d : ℤ) : ℝ) / ((2 * d : ℤ) : ℝ) = n / d + 1 / 2 := by push_cast; field_simp
  rw [e] at h1 h2
  obtain ⟨c1, c2⟩ := abs_le.1 hV
  rw [abs_le]; constructor <;> linarith

/-! ## The scales -/

theorem pi_near : |(Vox.pi20 : ℝ) / Vox.ten20 - π| ≤ 1 / Vox.ten20 := by
  have := pi_gt_d20; have := pi_lt_d20
  norm_num [Vox.pi20, Vox.ten20]; rw [abs_le]; constructor <;> linarith



theorem bracket_near {k x y : ℤ} {X Y : ℝ} (hk : 2 ≤ k) (hx : |x / K - X| ≤ 4 * ε) (hX : 0 ≤ X ∧ X ≤ 1.1) (hy : |y / K - Y| ≤ 7 * ε)
    (hY : 0 ≤ Y ∧ Y ≤ 1) :
    |(Vox.bracket k x y : ℝ) / K - (1 - X * Y / k)| ≤ 7 * ε ∧ 0 ≤ 1 - X * Y / k ∧ 1 - X * Y / k ≤ 1 := by
  have k1 : (2:ℝ) ≤ k := by exact_mod_cast hk
  have p := product (by linarith : 1 ≤ k) hx hy (M := 1.1) (N := 1) (by rw [abs_of_nonneg hX.1]; exact hX.2) (by rw [abs_of_nonneg hY.1]; exact hY.2)
  have q : 0 ≤ X * Y / k ∧ X * Y / k ≤ 1 := by
    have : X * Y ≤ 1.1 * 1 := mul_le_mul hX.2 hY.2 hY.1 (by norm_num)
    exact ⟨div_nonneg (mul_nonneg hX.1 hY.1) (by linarith), by rw [div_le_one (by linarith)]; linarith⟩
  refine ⟨?_, by linarith, by linarith⟩
  have e : (Vox.bracket k x y : ℝ) / K - (1 - X * Y / k) = -(((x * y / (k * Vox.one) : ℤ) : ℝ) / K - X * Y / k) := by
    unfold Vox.bracket; push_cast [Vox.one]; ring
  rw [e, abs_neg]; refine p.trans ?_
  have : (4 * ε * (1 + 7 * ε) + 1.1 * (7 * ε)) / k ≤ (4 * ε * (1 + 7 * ε) + 1.1 * (7 * ε)) / 2 := by gcongr
  refine (add_le_add_left this _).trans ?_
  norm_num

theorem cosine_near {v : ℤ} {V : ℝ} (hv : |v / K - V| ≤ ε) (hV : |V| ≤ 1.048) : |(Vox.cosine v : ℝ) / K - cos V| ≤ 1.1e-26 := by
  have t := cosines_near (x := V) (by linarith)
  have hX : 0 ≤ V ^ 2 ∧ V ^ 2 ≤ 1.1 := ⟨sq_nonneg _, by rw [← sq_abs]; nlinarith [abs_nonneg V]⟩
  have hx : |((v * v / Vox.one : ℤ) : ℝ) / K - V ^ 2| ≤ 4 * ε := by rw [sq]; refine (product1 hv hv hV hV).trans ?_; norm_num
  unfold Vox.cosine
  generalize v * v / Vox.one = x at *
  have b13 := bracket_near (k := 650) (y := Vox.one) (Y := 1) (by norm_num) hx hX (by norm_num [Vox.one]) (by norm_num)
  have b12 := bracket_near (k := 552) (by norm_num) hx hX b13.1 b13.2
  have b11 := bracket_near (k := 462) (by norm_num) hx hX b12.1 b12.2
  have b10 := bracket_near (k := 380) (by norm_num) hx hX b11.1 b11.2
  have b9 := bracket_near (k := 306) (by norm_num) hx hX b10.1 b10.2
  have b8 := bracket_near (k := 240) (by norm_num) hx hX b9.1 b9.2
  have b7 := bracket_near (k := 182) (by norm_num) hx hX b8.1 b8.2
  have b6 := bracket_near (k := 132) (by norm_num) hx hX b7.1 b7.2
  have b5 := bracket_near (k := 90) (by norm_num) hx hX b6.1 b6.2
  have b4 := bracket_near (k := 56) (by norm_num) hx hX b5.1 b5.2
  have b3 := bracket_near (k := 30) (by norm_num) hx hX b4.1 b4.2
  have b2 := bracket_near (k := 12) (by norm_num) hx hX b3.1 b3.2
  have b1 := bracket_near (k := 2) (by norm_num) hx hX b2.1 b2.2
  have e : cosines V = (1 - V ^ 2 * (1 - V ^ 2 * (1 - V ^ 2 * (1 - V ^ 2 * (1 - V ^ 2 * (1 - V ^ 2 * (1 - V ^ 2 * (1 - V ^ 2 * (1 - V ^ 2 * (1 - V ^ 2 * (1 - V ^ 2 * (1 - V ^ 2 * (1 - V ^ 2 * 1 / ((650:ℤ):ℝ)) / ((552:ℤ):ℝ)) / ((462:ℤ):ℝ)) / ((380:ℤ):ℝ)) / ((306:ℤ):ℝ)) / ((240:ℤ):ℝ)) / ((182:ℤ):ℝ)) / ((132:ℤ):ℝ)) / ((90:ℤ):ℝ)) / ((56:ℤ):ℝ)) / ((30:ℤ):ℝ)) / ((12:ℤ):ℝ)) / ((2:ℤ):ℝ)) := by
    unfold cosines; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; push_cast; ring
  rw [← e] at b1
  have b := b1.1
  dsimp only
  refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans ((add_le_add b t).trans ?_))
  · congr 1; ring
  · norm_num

/-- The cosine and w of number_spec.ml at a latitude. -/
def co (d y : ℤ) : ℤ := Vox.cosine (Vox.angle d y)
def sh (d y : ℤ) : ℤ := Vox.shrink (co d y)

theorem angle_near {d y : ℤ} (hy : 0 < d ∧ |y| ≤ 60 * d) : |(Vox.angle d y : ℝ) / K - angle d y| ≤ 4e-21 ∧ |angle d y| ≤ 1.0472 ∧ |(y:ℝ) / d / 180 * (Vox.pi20 / Vox.ten20 : ℝ)| ≤ 1.0473
    ∧ |(Vox.angle d y : ℝ) / K - (y:ℝ) / d / 180 * (Vox.pi20 / Vox.ten20)| ≤ ε := by
  obtain ⟨hd, hy⟩ := hy
  have d0 : (0:ℝ) < d := by exact_mod_cast hd
  have y1 : |(y:ℝ)| ≤ 60 * d := by exact_mod_cast hy
  have y2 : |(y:ℝ) / d / 180| ≤ 1 / 3 := by
    rw [abs_div, abs_div, abs_of_pos d0, abs_of_pos (by norm_num : (0:ℝ) < 180), div_div, div_le_iff₀ (by positivity)]; linarith
  have a1 : angle d y = (y:ℝ) / d / 180 * π := by unfold angle; ring
  have p := unit_floor (y * Vox.pi20 * Vox.one) (d := 180 * d * Vox.ten20) (by have : (0:ℤ) < Vox.ten20 := (by norm_num [Vox.ten20]); positivity)
  have e : ((y * Vox.pi20 * Vox.one : ℤ) : ℝ) / ((180 * d * Vox.ten20 : ℤ) : ℝ) / K = (y:ℝ) / d / 180 * (Vox.pi20 / Vox.ten20) := by
    push_cast [Vox.one, Vox.ten20, Vox.pi20]; field_simp; try ring
  rw [e] at p
  have q : |(y:ℝ) / d / 180 * (Vox.pi20 / Vox.ten20 : ℝ) - (y:ℝ) / d / 180 * π| ≤ 1 / 3 * (1 / Vox.ten20) := by
    rw [← mul_sub, abs_mul]; exact mul_le_mul y2 pi_near (abs_nonneg _) (by norm_num)
  have pi1 := pi_gt_d20; have pi2 := pi_lt_d20
  have r : |angle d y| ≤ 1.0472 := by
    rw [a1, abs_mul, abs_of_pos pi_pos]
    refine (mul_le_mul y2 pi2.le pi_pos.le (by norm_num)).trans ?_; norm_num
  refine ⟨?_, r, ?_, p⟩
  · rw [a1]; refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans ((add_le_add p q).trans ?_))
    · congr 1; unfold Vox.angle; ring
    · norm_num [Vox.ten20]
  · rw [abs_mul]; refine (mul_le_mul y2 (le_of_eq (abs_of_pos (by norm_num [Vox.pi20, Vox.ten20]))) (abs_nonneg _) (by norm_num)).trans ?_
    norm_num [Vox.pi20, Vox.ten20]

theorem cosine_at {d y : ℤ} (hy : 0 < d ∧ |y| ≤ 60 * d) : |(co d y : ℝ) / K - cos (angle d y)| ≤ 5e-21 := by
  obtain ⟨p, _, q, r⟩ := angle_near hy
  have t := cosine_near r (by linarith)
  have l := abs_cos_sub_cos_le ((y:ℝ) / d / 180 * (Vox.pi20 / Vox.ten20 : ℝ)) (angle d y)
  have l2 : |(y:ℝ) / d / 180 * (Vox.pi20 / Vox.ten20 : ℝ) - angle d y| ≤ 4e-21 + ε := by
    have h := abs_add_le ((y:ℝ) / d / 180 * (Vox.pi20 / Vox.ten20 : ℝ) - Vox.angle d y / K) (Vox.angle d y / K - angle d y)
    rw [sub_add_sub_cancel] at h; rw [abs_sub_comm] at r; linarith
  have h := abs_add_le ((co d y : ℝ) / K - cos ((y:ℝ) / d / 180 * (Vox.pi20 / Vox.ten20 : ℝ)))
    (cos ((y:ℝ) / d / 180 * (Vox.pi20 / Vox.ten20 : ℝ)) - cos (angle d y))
  rw [sub_add_sub_cancel] at h
  refine h.trans ((add_le_add t (l.trans l2)).trans ?_); norm_num

theorem ecc_eq : ecc = (Vox.e_above : ℝ) / Vox.e_below := by norm_num [ecc, flattening, Vox.e_above, Vox.e_below, Vox.flat]
theorem ecc_pos : 0 < ecc := by norm_num [ecc, flattening]
theorem ecc_small : ecc < 0.0067 := by norm_num [ecc, flattening]
theorem e_below_pos : 0 < Vox.e_below := by norm_num [Vox.e_below, Vox.flat]

theorem w_range (φ : ℝ) : 0.9933 ≤ w φ ∧ w φ ≤ 1 := by
  have h1 := sin_sq_le_one φ; have h0 := sq_nonneg (sin φ); have := ecc_pos; have := ecc_small
  unfold w; constructor <;> nlinarith

theorem shrink_near {d y : ℤ} (hy : 0 < d ∧ |y| ≤ 60 * d) : |(sh d y : ℝ) / K - w (angle d y)| ≤ 1e-22 := by
  have c := cosine_at hy
  have c1 : |cos (angle d y)| ≤ 1 := abs_cos_le_one _
  have p := product1 c c c1 c1
  unfold sh Vox.shrink
  generalize co d y = C at *
  generalize C * C / Vox.one = D at *
  have q := unit_floor (Vox.e_above * (Vox.one - D)) e_below_pos
  have e : ((Vox.e_above * (Vox.one - D) : ℤ) : ℝ) / Vox.e_below / K = ecc * (1 - D / K) := by
    rw [ecc_eq]; push_cast [Vox.one]; field_simp
  rw [e] at q
  have W : w (angle d y) = 1 - ecc * (1 - cos (angle d y) * cos (angle d y)) := by unfold w; rw [sin_sq]; ring
  have r : |ecc * (1 - D / K) - ecc * (1 - cos (angle d y) * cos (angle d y))| ≤ 0.0067 * 1.1e-20 := by
    rw [← mul_sub, abs_mul, abs_of_pos ecc_pos]
    refine mul_le_mul ecc_small.le ?_ (abs_nonneg _) (by norm_num)
    rw [abs_sub_comm] at p; refine le_trans (le_of_eq ?_) (p.trans (by norm_num)); congr 1; ring
  have h := abs_add_le (((Vox.e_above * (Vox.one - D) / Vox.e_below : ℤ) : ℝ) / K - ecc * (1 - D / K)) (ecc * (1 - D / K) - ecc * (1 - cos (angle d y) * cos (angle d y)))
  rw [sub_add_sub_cancel] at h
  rw [W]; refine le_trans (le_of_eq ?_) (h.trans ((add_le_add q r).trans (by norm_num)))
  rw [abs_sub_comm]; congr 1; push_cast [Vox.one]; ring

theorem root_near {d y r : ℤ} (hy : 0 < d ∧ |y| ≤ 60 * d) (h : Vox.is_root (sh d y * Vox.one) r) : |(r:ℝ) / K - √(w (angle d y))| ≤ 2e-22 ∧ 0.99 ≤ (r:ℝ) / K := by
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  have n := shrink_near hy
  obtain ⟨w1, w2⟩ := w_range (angle d y)
  have r0 : (0:ℝ) ≤ r := by exact_mod_cast h0
  have k1 : (r:ℝ) * r ≤ sh d y * K := by
    have : ((r * r : ℤ) : ℝ) ≤ ((sh d y * Vox.one : ℤ) : ℝ) := by exact_mod_cast h1
    push_cast [Vox.one] at this; exact this
  have k2 : sh d y * K < ((r:ℝ) + 1) * (r + 1) := by
    have : ((sh d y * Vox.one : ℤ) : ℝ) < (((r + 1) * (r + 1) : ℤ) : ℝ) := by exact_mod_cast h2
    push_cast [Vox.one] at this; exact this
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = r / K := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = √(w (angle d y)) := ⟨_, rfl⟩
  have s2 : S * S = w (angle d y) := by rw [hS]; exact mul_self_sqrt (by linarith)
  have s0 : 0.991 ≤ S := by rw [hS]; exact le_sqrt_of_sq_le (by norm_num; linarith)
  have j1 : R * R ≤ sh d y / K := by rw [hR, le_div_iff₀ (by norm_num)]; refine le_trans (le_of_eq ?_) (le_of_le_of_eq (div_le_div_of_nonneg_right k1 (by norm_num : (0:ℝ) ≤ K)) ?_) <;> field_simp
  have j2 : sh d y / K < (R + ε) * (R + ε) := by
    rw [hR, div_lt_iff₀ (by norm_num)]; refine lt_of_eq_of_lt ?_ (lt_of_lt_of_eq (div_lt_div_of_pos_right k2 (by norm_num : (0:ℝ) < K)) ?_) <;> field_simp
  have R0 : 0 ≤ R := by rw [hR]; positivity
  obtain ⟨n1, n2⟩ := abs_le.1 n
  rw [← hR, ← hS]
  have a1 : R - S ≤ 1.1e-22 := by by_contra c; nlinarith
  have a2 : S - R ≤ 1.1e-22 := by
    by_contra c
    have : (R + ε) * (R + ε) ≤ (S - 1.09e-22) * (S - 1.09e-22) := mul_self_le_mul_self (by positivity) (by norm_num at c ⊢; linarith)
    nlinarith
  refine ⟨?_, by linarith⟩
  rw [abs_le]; constructor <;> linarith

/-- A quotient of numbers known up to `a` and `b`. -/
theorem quotient {x y X Y a b M : ℝ} (hx : |x - X| ≤ a) (hy : |y - Y| ≤ b) (hX : |X| ≤ M) (y0 : 0.9 ≤ y) (Y0 : 0.9 ≤ Y) :
    |x / y - X / Y| ≤ 2 * a + 2 * M * b := by
  have e : x / y - X / Y = (x - X) / y + X * (Y - y) / (y * Y) := by field_simp; ring
  rw [e]; refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_pos (by linarith : 0 < y), div_le_iff₀ (by linarith)]
    nlinarith [abs_nonneg (x - X)]
  · have p : 0.81 ≤ y * Y := by nlinarith
    rw [abs_div, abs_of_pos (by linarith : 0 < y * Y), div_le_iff₀ (by linarith), abs_mul, abs_sub_comm]
    have : |X| * |y - Y| ≤ M * b := mul_le_mul hX hy (abs_nonneg _) ((abs_nonneg _).trans hX)
    nlinarith [mul_nonneg (abs_nonneg X) (abs_nonneg (y - Y))]

/-- With pi to 20 places in front. -/
theorem with_pi {q Q M e : ℝ} (h : |q - Q| ≤ e) (hQ : |Q| ≤ M) : |(Vox.pi20 / Vox.ten20 : ℝ) / 180 * axis * q - π / 180 * axis * Q| ≤ 1.2e8 * e + 1e-12 * M := by
  have p1 := pi_near
  have e1 : (Vox.pi20 / Vox.ten20 : ℝ) / 180 * axis * q - π / 180 * axis * Q
      = (Vox.pi20 / Vox.ten20 : ℝ) / 180 * axis * (q - Q) + (Vox.pi20 / Vox.ten20 - π) * (axis / 180) * Q := by ring
  rw [e1]; refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]; refine mul_le_mul ?_ h (abs_nonneg _) (by norm_num)
    rw [abs_of_pos (by norm_num [axis, Vox.pi20, Vox.ten20])]; norm_num [axis, Vox.pi20, Vox.ten20]
  · rw [abs_mul]; refine mul_le_mul ?_ hQ (abs_nonneg _) (by norm_num)
    rw [abs_mul, abs_of_pos (by norm_num [axis] : (0:ℝ) < axis / 180)]
    refine (mul_le_mul_of_nonneg_right p1 (by norm_num [axis])).trans ?_
    norm_num [axis, Vox.ten20]

theorem root_pos {d y r : ℤ} (hy : 0 < d ∧ |y| ≤ 60 * d) (h : Vox.is_root (sh d y * Vox.one) r) : 0 < r := by
  have := (root_near hy h).2
  have : (0:ℝ) < r := by rw [le_div_iff₀ (by norm_num)] at this; linarith
  exact_mod_cast this

theorem scaled {n d : ℤ} (hd : 0 < d) : ((Vox.billion * n : ℤ) : ℝ) / ((Vox.billion * d : ℤ) : ℝ) = n / d ∧ (d : ℝ) / ((Vox.billion * d : ℤ) : ℝ) = 1e-9 := by
  have : (0:ℝ) < d := by exact_mod_cast hd
  constructor <;> (push_cast [Vox.billion]; field_simp; try norm_num)

theorem east_below_pos {d y r : ℤ} (hy : 0 < d ∧ |y| ≤ 60 * d) (h : Vox.is_root (sh d y * Vox.one) r) : 0 < Vox.east_below r := by
  have := root_pos hy h; unfold Vox.east_below Vox.ten20; positivity
theorem east_bounds {d y r : ℤ} (hy : 0 < d ∧ |y| ≤ 60 * d) (h : Vox.is_root (sh d y * Vox.one) r) :
    |((Vox.billion * Vox.east_above (co d y) : ℤ) : ℝ) / ((Vox.billion * Vox.east_below r : ℤ) : ℝ) - scaleEast (angle d y)|
      ≤ (Vox.east_below r : ℝ) / ((Vox.billion * Vox.east_below r : ℤ) : ℝ) := by
  obtain ⟨s1, s2⟩ := scaled (n := Vox.east_above (co d y)) (east_below_pos hy h)
  obtain ⟨r1, r2⟩ := root_near hy h
  have S0 : 0.99 ≤ √(w (angle d y)) := le_sqrt_of_sq_le (by norm_num; linarith [(w_range (angle d y)).1])
  have c1 := abs_cos_le_one (angle d y)
  have q := quotient (cosine_at hy) r1 c1 (by linarith) (by linarith)
  have Q : |cos (angle d y) / √(w (angle d y))| ≤ 1.1 := by
    rw [abs_div, abs_of_pos (by linarith : 0 < √(w (angle d y))), div_le_iff₀ (by linarith)]; linarith
  have p := with_pi q Q
  have r0 : (0:ℝ) < r := by exact_mod_cast root_pos hy h
  rw [s1, s2]; refine le_trans (le_of_eq ?_) (p.trans (by norm_num))
  congr 1; unfold Vox.east_above Vox.east_below scaleEast axis; push_cast [Vox.axis]
  have : (Vox.ten20:ℝ) ≠ 0 := by norm_num [Vox.ten20]
  field_simp

theorem north_below_pos {d y r : ℤ} (hy : 0 < d ∧ |y| ≤ 60 * d) (h : Vox.is_root (sh d y * Vox.one) r) : 0 < Vox.north_below (sh d y) r := by
  have := root_pos hy h; have := e_below_pos
  have : 0 < sh d y := by
    have n := (abs_le.1 (shrink_near hy)).1; have := (w_range (angle d y)).1
    have : (0:ℝ) < sh d y / K := by linarith
    have : (0:ℝ) < sh d y := by rwa [lt_div_iff₀ (by norm_num), zero_mul] at this
    exact_mod_cast this
  unfold Vox.north_below Vox.ten20; positivity
theorem north_bounds {d y r : ℤ} (hy : 0 < d ∧ |y| ≤ 60 * d) (h : Vox.is_root (sh d y * Vox.one) r) :
    |((Vox.billion * Vox.north_above : ℤ) : ℝ) / ((Vox.billion * Vox.north_below (sh d y) r : ℤ) : ℝ) - scaleNorth (angle d y)|
      ≤ (Vox.north_below (sh d y) r : ℝ) / ((Vox.billion * Vox.north_below (sh d y) r : ℤ) : ℝ) := by
  obtain ⟨s1, s2⟩ := scaled (n := Vox.north_above) (north_below_pos hy h)
  obtain ⟨r1, r2⟩ := root_near hy h
  obtain ⟨w1, w2⟩ := w_range (angle d y)
  have n := shrink_near hy
  have S0 : 0.99 ≤ √(w (angle d y)) := le_sqrt_of_sq_le (by norm_num; linarith)
  have S1 : √(w (angle d y)) ≤ 1 := sqrt_le_one.2 w2
  obtain ⟨n1, n2⟩ := abs_le.1 n; obtain ⟨m1, m2⟩ := abs_le.1 r1
  have near : |(sh d y : ℝ) / K * (r / K) - w (angle d y) * √(w (angle d y))| ≤ 4e-22 := by
    have e : (sh d y : ℝ) / K * (r / K) - w (angle d y) * √(w (angle d y)) = (sh d y / K - w (angle d y)) * (r / K) + w (angle d y) * (r / K - √(w (angle d y))) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (by linarith : (0:ℝ) < r / K), abs_of_pos (by linarith : 0 < w (angle d y))]
    have : |(sh d y : ℝ) / K - w (angle d y)| * (r / K) ≤ 1e-22 * 1.1 := mul_le_mul n (by linarith) (by linarith) (by norm_num)
    have : w (angle d y) * |r / K - √(w (angle d y))| ≤ 1 * 2e-22 := mul_le_mul w2 r1 (abs_nonneg _) (by norm_num)
    linarith
  have c1 : |1 - ecc| ≤ 1 := by rw [abs_le]; constructor <;> linarith [ecc_pos, ecc_small]
  have q := quotient (x := 1 - ecc) (X := 1 - ecc) (a := 0) (by simp) near c1 (by nlinarith) (by nlinarith)
  have Q : |(1 - ecc) / (w (angle d y) * √(w (angle d y)))| ≤ 1.1 := by
    have : 0.98 ≤ w (angle d y) * √(w (angle d y)) := by nlinarith
    rw [abs_div, abs_of_pos (by linarith : 0 < w (angle d y) * √(w (angle d y))), div_le_iff₀ (by linarith)]; linarith
  have p := with_pi q Q
  rw [s1, s2]; refine le_trans (le_of_eq ?_) (p.trans (by norm_num))
  congr 1; rw [ecc_eq]; unfold Vox.north_above Vox.north_below scaleNorth axis; rw [ecc_eq]; push_cast [Vox.axis, Vox.one]
  have : (Vox.ten20:ℝ) ≠ 0 := by norm_num [Vox.ten20]
  have : (Vox.e_below:ℝ) ≠ 0 := by exact_mod_cast e_below_pos.ne'
  have r0 : (r:ℝ) ≠ 0 := by exact_mod_cast (root_pos hy h).ne'
  have w0 : (sh d y:ℝ) ≠ 0 := by
    intro z; rw [z] at n1; norm_num at n1; linarith
  field_simp

theorem east_right {d y r : ℤ} (hy : 0 < d ∧ |y| ≤ 60 * d) (h : Vox.is_root (sh d y * Vox.one) r) (c : Vox.sure_east (co d y) r) : Vox.scale_east (co d y) r = round (scaleEast (angle d y)) :=
  (clear_right (by have := east_below_pos hy h; unfold Vox.billion; linarith) c (east_bounds hy h)).symm
theorem north_right {d y r : ℤ} (hy : 0 < d ∧ |y| ≤ 60 * d) (h : Vox.is_root (sh d y * Vox.one) r) (c : Vox.sure_north (sh d y) r) : Vox.scale_north (sh d y) r = round (scaleNorth (angle d y)) :=
  (clear_right (by have := north_below_pos hy h; unfold Vox.billion; linarith) c (north_bounds hy h)).symm

theorem scales_within {d y r : ℤ} (hy : 0 < d ∧ |y| ≤ 60 * d) (h : Vox.is_root (sh d y * Vox.one) r) :
    |((Vox.billion * Vox.east_above (co d y) : ℤ) : ℝ) / ((Vox.billion * Vox.east_below r : ℤ) : ℝ) - scaleEast (angle d y)| ≤ 1e-9 ∧
    |((Vox.billion * Vox.north_above : ℤ) : ℝ) / ((Vox.billion * Vox.north_below (sh d y) r : ℤ) : ℝ) - scaleNorth (angle d y)| ≤ 1e-9 := by
  have p := east_bounds hy h; have q := north_bounds hy h
  rw [(scaled (n := Vox.east_above (co d y)) (east_below_pos hy h)).2] at p
  rw [(scaled (n := Vox.north_above) (north_below_pos hy h)).2] at q
  exact ⟨p, q⟩

theorem scales_near {d y r : ℤ} (hy : 0 < d ∧ |y| ≤ 60 * d) (h : Vox.is_root (sh d y * Vox.one) r) :
    |(Vox.scale_east (co d y) r : ℝ) - scaleEast (angle d y)| ≤ 1 / 2 + 1e-9 ∧ |(Vox.scale_north (sh d y) r : ℝ) - scaleNorth (angle d y)| ≤ 1 / 2 + 1e-9 := by
  have b : 0 < Vox.billion := by norm_num [Vox.billion]
  have p := nearest_within (mul_pos b (east_below_pos hy h)) (east_bounds hy h)
  have q := nearest_within (mul_pos b (north_below_pos hy h)) (north_bounds hy h)
  rw [(scaled (n := 0) (east_below_pos hy h)).2] at p
  rw [(scaled (n := 0) (north_below_pos hy h)).2] at q
  exact ⟨p, q⟩

theorem scales_pos {d y r : ℤ} (hy : 0 < d ∧ |y| ≤ 60 * d) (h : Vox.is_root (sh d y * Vox.one) r) :
    0 < Vox.scale_east (co d y) r ∧ 0 < Vox.scale_north (sh d y) r := by
  obtain ⟨p, q⟩ := scales_near hy h
  obtain ⟨w1, w2⟩ := w_range (angle d y)
  have S0 : 0.99 ≤ √(w (angle d y)) := le_sqrt_of_sq_le (by norm_num; linarith)
  have S1 : √(w (angle d y)) ≤ 1 := sqrt_le_one.2 w2
  have a := (angle_near hy).2.1
  have c : 1 / 4 ≤ cos (angle d y) := by
    have := one_sub_sq_div_two_le_cos (x := angle d y)
    have : (angle d y) ^ 2 ≤ 1.0472 ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) a 2
    norm_num at this; linarith
  have pi3 := pi_gt_three
  have e : 10 ≤ scaleEast (angle d y) := by
    unfold scaleEast axis; rw [le_div_iff₀ (by linarith)]
    have : 3 * (1 / 4) ≤ π * cos (angle d y) := mul_le_mul pi3.le c (by norm_num) pi_pos.le
    nlinarith
  have n : 10 ≤ scaleNorth (angle d y) := by
    have : w (angle d y) * √(w (angle d y)) ≤ 1 := by nlinarith
    unfold scaleNorth axis; rw [le_div_iff₀ (by nlinarith)]
    have := ecc_small; nlinarith
  constructor
  · have := (abs_le.1 p).1
    have : (0:ℝ) < Vox.scale_east (co d y) r := by norm_num at this; linarith
    exact_mod_cast this
  · have := (abs_le.1 q).1
    have : (0:ℝ) < Vox.scale_north (sh d y) r := by norm_num at this; linarith
    exact_mod_cast this

/-- There is one root, so the numbers do not depend on how it is found. -/
theorem one_root {n r t : ℤ} (h : Vox.is_root n r) (k : Vox.is_root n t) : r = t := by
  obtain ⟨⟨a, b⟩, c⟩ := h; obtain ⟨⟨d, e⟩, f⟩ := k
  apply le_antisymm <;> by_contra q <;> push Not at q <;> nlinarith

/-- A larger number does not have a smaller nearest one. -/
theorem nearest_mono {a b d : ℤ} (hd : 0 < d) (h : a ≤ b) : Vox.nearest a d ≤ Vox.nearest b d := by
  unfold Vox.nearest; exact Int.ediv_le_ediv (by linarith) (by linarith)
theorem clear_iff {n d s : ℤ} (hd : 0 < d) (hs : 0 ≤ s) : Vox.clear n d s ↔ Vox.nearest (n - s) d = Vox.nearest (n + s) d := by
  have l := nearest_mono hd (show n - s ≤ n by linarith)
  have r := nearest_mono hd (show n ≤ n + s by linarith)
  unfold Vox.clear; constructor
  · rintro ⟨a, b⟩; rw [a, b]
  · intro e; constructor <;> omega
end Near
