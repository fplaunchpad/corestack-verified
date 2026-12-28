import Functions
import Defs

/-! # The numbers of ../real_spec.ml, in `Vox`, are those of the rule

`K` is 10^36. A whole number `v` of real_spec.ml stands for `v / K`, and `ε` is one unit, 1 / K. -/
open Real
noncomputable section
namespace Zone

local notation "K" => (1000000000000000000000000000000000000 : ℝ)
local notation "ε" => (1 / 1000000000000000000000000000000000000 : ℝ)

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
  unfold round Vox.nearest
  have d0 : (0:ℝ) < d := by exact_mod_cast hd
  have d2 : (0:ℤ) < 2 * d := by linarith
  have a1 := Int.ediv_mul_le (2 * n - 2 * s + d) d2.ne'
  have a2 := Int.lt_ediv_add_one_mul_self (2 * n + 2 * s + d) d2
  rw [h1] at a1; rw [h2] at a2
  generalize (2 * n + d) / (2 * d) = q at *
  have b1 : (q:ℝ) * (2 * d) ≤ 2 * n - 2 * s + d := by exact_mod_cast a1
  have b2 : 2 * n + 2 * s + d < ((q:ℝ) + 1) * (2 * d) := by exact_mod_cast a2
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

theorem nearest_mono {m n d : ℤ} (hd : 0 < d) (h : m ≤ n) : Vox.nearest m d ≤ Vox.nearest n d :=
  Int.ediv_le_ediv (by linarith) (by linarith)

/-! ## The logarithm -/

theorem odd_near {k x y : ℤ} {X Y : ℝ} (hk : 1 ≤ k) (hx : |x / K - X| ≤ 1.4 * ε) (hX : 0 ≤ X ∧ X ≤ 0.0312) (hy : |y / K - Y| ≤ 5 * ε)
    (hY : 0 ≤ Y ∧ Y ≤ 1.04) :
    |(Vox.odd k x y : ℝ) / K - (1 / k + X * Y)| ≤ 5 * ε ∧ 0 ≤ 1 / (k:ℝ) + X * Y ∧ 1 / (k:ℝ) + X * Y ≤ 1.04 := by
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have k2 : 1 / (k:ℝ) ≤ 1 := by rw [div_le_one] <;> linarith
  have k3 : 0 ≤ 1 / (k:ℝ) := by positivity
  have p := product1 hx hy (M := 0.0312) (N := 1.04) (by rw [abs_of_nonneg hX.1]; exact hX.2) (by rw [abs_of_nonneg hY.1]; exact hY.2)
  have q := unit_floor Vox.one (d := k) (by linarith)
  have e : (Vox.one : ℝ) / k / K = 1 / k := by push_cast [Vox.one]; field_simp
  rw [e] at q
  have xy : 0 ≤ X * Y ∧ X * Y ≤ 0.0312 * 1.04 := ⟨mul_nonneg hX.1 hY.1, mul_le_mul hX.2 hY.2 hY.1 (by norm_num)⟩
  refine ⟨?_, by linarith, by linarith⟩
  have : (Vox.odd k x y : ℝ) / K - (1 / k + X * Y) = (((Vox.one / k : ℤ) : ℝ) / K - 1 / k) + (((x * y / Vox.one : ℤ) : ℝ) / K - X * Y) := by
    unfold Vox.odd; push_cast; ring
  rw [this]; refine (abs_add_le _ _).trans ?_
  norm_num at p q ⊢; linarith

theorem series_near {z : ℤ} {Z : ℝ} (hz : |z / K - Z| ≤ ε) (hZ : |Z| ≤ 3 / 17) : |(Vox.series z : ℝ) / K - (log (1 + Z) - log (1 - Z))| ≤ 2.1e-26 := by
  have x2 := product1 hz hz hZ hZ
  have hX : 0 ≤ Z ^ 2 ∧ Z ^ 2 ≤ 0.0312 := ⟨sq_nonneg _, by rw [← sq_abs]; nlinarith [abs_nonneg Z]⟩
  have hx : |((z * z / Vox.one : ℤ) : ℝ) / K - Z ^ 2| ≤ 1.4 * ε := by rw [sq]; refine x2.trans ?_; norm_num
  have t := odds_near hZ
  unfold Vox.series odds at *
  generalize z * z / Vox.one = x at *
  have b33 := odd_near (k := 33) (y := 0) (Y := 0) (by norm_num) hx hX (by norm_num) (by norm_num)
  have b31 := odd_near (k := 31) (by norm_num) hx hX b33.1 b33.2
  have b29 := odd_near (k := 29) (by norm_num) hx hX b31.1 b31.2
  have b27 := odd_near (k := 27) (by norm_num) hx hX b29.1 b29.2
  have b25 := odd_near (k := 25) (by norm_num) hx hX b27.1 b27.2
  have b23 := odd_near (k := 23) (by norm_num) hx hX b25.1 b25.2
  have b21 := odd_near (k := 21) (by norm_num) hx hX b23.1 b23.2
  have b19 := odd_near (k := 19) (by norm_num) hx hX b21.1 b21.2
  have b17 := odd_near (k := 17) (by norm_num) hx hX b19.1 b19.2
  have b15 := odd_near (k := 15) (by norm_num) hx hX b17.1 b17.2
  have b13 := odd_near (k := 13) (by norm_num) hx hX b15.1 b15.2
  have b11 := odd_near (k := 11) (by norm_num) hx hX b13.1 b13.2
  have b9 := odd_near (k := 9) (by norm_num) hx hX b11.1 b11.2
  have b7 := odd_near (k := 7) (by norm_num) hx hX b9.1 b9.2
  have b5 := odd_near (k := 5) (by norm_num) hx hX b7.1 b7.2
  have b3 := odd_near (k := 3) (by norm_num) hx hX b5.1 b5.2
  have b1 := odd_near (k := 1) (by norm_num) hx hX b3.1 b3.2
  clear b3 b5 b7 b9 b11 b13 b15 b17 b19 b21 b23 b25 b27 b29 b31 b33
  dsimp only
  generalize Vox.odd 1 x _ = y at *
  have e : 2 * Z * (1 + Z ^ 2 * (1/3 + Z ^ 2 * (1/5 + Z ^ 2 * (1/7 + Z ^ 2 * (1/9 + Z ^ 2 * (1/11 + Z ^ 2 *
    (1/13 + Z ^ 2 * (1/15 + Z ^ 2 * (1/17 + Z ^ 2 * (1/19 + Z ^ 2 * (1/21 + Z ^ 2 * (1/23 + Z ^ 2 * (1/25 + Z ^ 2 *
    (1/27 + Z ^ 2 * (1/29 + Z ^ 2 * (1/31 + Z ^ 2 * (1/33))))))))))))))))) = 2 * Z * (1 / ((1:ℤ):ℝ) + Z ^ 2 * (1 / ((3:ℤ):ℝ) + Z ^ 2 * (1 / ((5:ℤ):ℝ) + Z ^ 2 *
      (1 / ((7:ℤ):ℝ) + Z ^ 2 * (1 / ((9:ℤ):ℝ) + Z ^ 2 * (1 / ((11:ℤ):ℝ) + Z ^ 2 * (1 / ((13:ℤ):ℝ) + Z ^ 2 * (1 / ((15:ℤ):ℝ) + Z ^ 2 *
      (1 / ((17:ℤ):ℝ) + Z ^ 2 * (1 / ((19:ℤ):ℝ) + Z ^ 2 * (1 / ((21:ℤ):ℝ) + Z ^ 2 * (1 / ((23:ℤ):ℝ) + Z ^ 2 * (1 / ((25:ℤ):ℝ) + Z ^ 2 *
      (1 / ((27:ℤ):ℝ) + Z ^ 2 * (1 / ((29:ℤ):ℝ) + Z ^ 2 * (1 / ((31:ℤ):ℝ) + Z ^ 2 * (1 / ((33:ℤ):ℝ) + Z ^ 2 * 0))))))))))))))))) := by
    push_cast; ring
  rw [e] at t
  generalize 1 / ((1:ℤ):ℝ) + Z ^ 2 * _ = Y at *
  have hz2 : |((2 * z : ℤ) : ℝ) / K - 2 * Z| ≤ 2 * ε := by
    have : ((2 * z : ℤ) : ℝ) / K - 2 * Z = 2 * (z / K - Z) := by push_cast; ring
    rw [this, abs_mul, abs_two]; linarith
  have p := product1 hz2 b1.1 (M := 6 / 17) (N := 1.04) (by rw [abs_mul, abs_two]; linarith) (by rw [abs_of_nonneg b1.2.1]; exact b1.2.2)
  have := abs_add_le (((2 * z * y / Vox.one : ℤ) : ℝ) / K - 2 * Z * Y) (2 * Z * Y - (log (1 + Z) - log (1 - Z)))
  rw [sub_add_sub_cancel] at this
  norm_num at p t this ⊢; linarith

/-- One step that takes out a power of 2. -/
theorem step {n d p : ℤ} (k : ℕ) (hp : p = 2 ^ k) (hd : 0 < d) (h1 : 7 * d ≤ 10 * n) (h2 : 10 * n < 7 * (p * p) * d) :
    0 < Vox.below n p d ∧ 7 * Vox.below n p d ≤ 10 * n ∧ 10 * n < 7 * p * Vox.below n p d
      ∧ log (Vox.below n p d) = log d + (Vox.power n p d k : ℤ) * log 2 := by
  have p0 : 0 < p := by rw [hp]; positivity
  have p1 : 1 ≤ p := p0
  unfold Vox.below Vox.power
  split_ifs with h
  · refine ⟨by positivity, by nlinarith [mul_pos p0 hd], by linarith, ?_⟩
    have d0 : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    have e : ((p * d : ℤ) : ℝ) = 2 ^ k * d := by rw [hp]; push_cast; ring
    rw [e, log_mul (by positivity) d0, log_pow]; push_cast; ring
  · exact ⟨hd, h1, by linarith, by simp⟩

theorem log_near {a : ℤ} (h1 : 1 ≤ a) (h2 : a ≤ 10 ^ 15) : |(Vox.log a : ℝ) / K - log (hectares a + 0.05)| ≤ 3e-26 := by
  obtain ⟨n, hn⟩ : ∃ n, n = Vox.above a := ⟨_, rfl⟩
  have n1 : 80000000 ≤ n := by rw [hn]; unfold Vox.above; linarith
  have n2 : n ≤ 16000000080000000 := by rw [hn]; unfold Vox.above; linarith
  obtain ⟨p1, q1, r1, l1⟩ := step (n := n) (d := 100000000) 16 (p := 65536) (by norm_num) (by norm_num) (by linarith) (by linarith)
  obtain ⟨d1, hd1⟩ : ∃ d, d = Vox.below n 65536 100000000 := ⟨_, rfl⟩
  rw [← hd1] at p1 q1 r1 l1
  obtain ⟨p2, q2, r2, l2⟩ := step (n := n) (d := d1) 8 (p := 256) (by norm_num) p1 q1 (by linarith)
  obtain ⟨d2, hd2⟩ : ∃ d, d = Vox.below n 256 d1 := ⟨_, rfl⟩
  rw [← hd2] at p2 q2 r2 l2
  obtain ⟨p3, q3, r3, l3⟩ := step (n := n) (d := d2) 4 (p := 16) (by norm_num) p2 q2 (by linarith)
  obtain ⟨d3, hd3⟩ : ∃ d, d = Vox.below n 16 d2 := ⟨_, rfl⟩
  rw [← hd3] at p3 q3 r3 l3
  obtain ⟨p4, q4, r4, l4⟩ := step (n := n) (d := d3) 2 (p := 4) (by norm_num) p3 q3 (by linarith)
  obtain ⟨d4, hd4⟩ : ∃ d, d = Vox.below n 4 d3 := ⟨_, rfl⟩
  rw [← hd4] at p4 q4 r4 l4
  obtain ⟨p5, q5, r5, l5⟩ := step (n := n) (d := d4) 1 (p := 2) (by norm_num) p4 q4 (by linarith)
  obtain ⟨d5, hd5⟩ : ∃ d, d = Vox.below n 2 d4 := ⟨_, rfl⟩
  rw [← hd5] at p5 q5 r5 l5
  have r5' : 10 * n < 14 * d5 := by linarith
  have L : (Vox.log a : ℝ) / K = ((Vox.power n 65536 100000000 16 + Vox.power n 256 d1 8 + Vox.power n 16 d2 4 + Vox.power n 4 d3 2 + Vox.power n 2 d4 1 - 4 : ℤ) : ℝ)
      * (Vox.ln2 / K) + (Vox.series ((n - d5) * Vox.one / (n + d5)) : ℝ) / K := by
    rw [hd5, hd4, hd3, hd2, hd1, hn]; unfold Vox.log; push_cast; ring
  obtain ⟨k, hk⟩ : ∃ k, k = Vox.power n 65536 100000000 16 + Vox.power n 256 d1 8 + Vox.power n 16 d2 4 + Vox.power n 4 d3 2 + Vox.power n 2 d4 1 := ⟨_, rfl⟩
  have k0 : -4 ≤ k - 4 ∧ k - 4 ≤ 27 := by
    rw [hk]; unfold Vox.power; constructor <;> split_ifs <;> norm_num
  have ld : log d5 = log 100000000 + k * log 2 := by
    rw [l5, l4, l3, l2, l1, hk]; push_cast; ring
  rw [← hk] at L
  have d0 : (0:ℝ) < d5 := by exact_mod_cast p5
  have n0 : (0:ℝ) < n := by exact_mod_cast (by linarith : 0 < n)
  have q' : 7 * (d5:ℝ) ≤ 10 * n := by exact_mod_cast q5
  have r' : 10 * (n:ℝ) < 14 * d5 := by exact_mod_cast r5'
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = (n - d5) / (n + d5) := ⟨_, rfl⟩
  have z1 : |Z| ≤ 3 / 17 := by
    rw [hZ, abs_le]; constructor
    · rw [le_div_iff₀ (by linarith)]; linarith
    · rw [div_le_iff₀ (by linarith)]; linarith
  have z2 : |(((n - d5) * Vox.one / (n + d5) : ℤ) : ℝ) / K - Z| ≤ ε := by
    have := unit_floor ((n - d5) * Vox.one) (d := n + d5) (by linarith)
    have e : (((n - d5) * Vox.one : ℤ) : ℝ) / ((n + d5 : ℤ) : ℝ) / K = Z := by rw [hZ]; push_cast [Vox.one]; field_simp
    rwa [e] at this
  have t := series_near z2 z1
  have e : log (1 + Z) - log (1 - Z) = log n - log d5 := by
    have a1 : 1 + Z = 2 * n / (n + d5) := by rw [hZ]; field_simp; ring
    have a2 : 1 - Z = 2 * d5 / (n + d5) := by rw [hZ]; field_simp; ring
    rw [a1, a2, log_div (by positivity) (by positivity), log_div (by positivity) (by positivity), log_mul (by norm_num) n0.ne',
      log_mul (by norm_num) d0.ne']; ring
  have g : log (hectares a + 0.05) = log n - 4 * log 2 - log 100000000 := by
    have : hectares a + 0.05 = n / (2 ^ 4 * 100000000) := by rw [hn]; unfold hectares Vox.above; push_cast; norm_num; ring
    rw [this, log_div n0.ne' (by norm_num), log_mul (by norm_num) (by norm_num), log_pow]; push_cast; ring
  have w : |((k - 4 : ℤ) : ℝ) * (Vox.ln2 / K) - ((k - 4 : ℤ) : ℝ) * log 2| ≤ 27 * ε := by
    rw [← mul_sub, abs_mul]
    have b1 : |((k - 4 : ℤ) : ℝ)| ≤ 27 := by
      rw [abs_le]; constructor
      · have : (-4 : ℝ) ≤ ((k - 4 : ℤ) : ℝ) := by exact_mod_cast k0.1
        linarith
      · exact_mod_cast k0.2
    have b2 : |(Vox.ln2 : ℝ) / K - log 2| ≤ ε := by
      have := log_two_near; norm_num [Vox.ln2] at this ⊢; exact this
    exact mul_le_mul b1 b2 (abs_nonneg _) (by norm_num)
  rw [e] at t
  rw [L, g]
  have := abs_add_le (((k - 4 : ℤ) : ℝ) * (Vox.ln2 / K) - ((k - 4 : ℤ) : ℝ) * log 2)
    ((Vox.series ((n - d5) * Vox.one / (n + d5)) : ℝ) / K - (log n - log d5))
  refine le_trans (le_of_eq ?_) (this.trans ?_)
  · congr 1; rw [ld]; push_cast; ring
  · norm_num at w t ⊢; linarith

/-! ## The weight -/

theorem grow_near {k x y : ℤ} {X Y : ℝ} (hk : 1 ≤ k) (hx : |x / K - X| ≤ ε) (hX : |X| ≤ 1 / 2) (hy : |y / K - Y| ≤ 7 * ε)
    (hY : 0 ≤ Y ∧ Y ≤ 2) :
    |(Vox.grow k x y : ℝ) / K - (1 + X * Y / k)| ≤ 7 * ε ∧ 0 ≤ 1 + X * Y / k ∧ 1 + X * Y / k ≤ 2 := by
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have p := product hk hx hy hX (N := 2) (by rw [abs_of_nonneg hY.1]; exact hY.2)
  have q : |X * Y / k| ≤ 1 := by
    rw [abs_div, abs_of_pos (by linarith : (0:ℝ) < k), div_le_one (by linarith), abs_mul, abs_of_nonneg hY.1]
    nlinarith [abs_nonneg X]
  obtain ⟨q1, q2⟩ := abs_le.1 q
  refine ⟨?_, by linarith, by linarith⟩
  have e : (Vox.grow k x y : ℝ) / K - (1 + X * Y / k) = ((x * y / (k * Vox.one) : ℤ) : ℝ) / K - X * Y / k := by
    unfold Vox.grow; push_cast [Vox.one]; ring
  rw [e]; refine p.trans ?_
  have : (ε * (2 + 7 * ε) + 1 / 2 * (7 * ε)) / k ≤ ε * (2 + 7 * ε) + 1 / 2 * (7 * ε) := div_le_self (by positivity) k1
  norm_num at this ⊢; linarith

theorem exponential_near {x : ℤ} {X : ℝ} (hx : |x / K - X| ≤ ε) (hX : |X| ≤ 1 / 2) : |(Vox.exponential x : ℝ) / K - exp X| ≤ 8 * ε := by
  have t := powers_near hX
  have b26 := grow_near (k := 26) (y := Vox.one) (Y := 1) (by norm_num) hx hX (by norm_num [Vox.one]) (by norm_num)
  have b25 := grow_near (k := 25) (by norm_num) hx hX b26.1 b26.2
  have b24 := grow_near (k := 24) (by norm_num) hx hX b25.1 b25.2
  have b23 := grow_near (k := 23) (by norm_num) hx hX b24.1 b24.2
  have b22 := grow_near (k := 22) (by norm_num) hx hX b23.1 b23.2
  have b21 := grow_near (k := 21) (by norm_num) hx hX b22.1 b22.2
  have b20 := grow_near (k := 20) (by norm_num) hx hX b21.1 b21.2
  have b19 := grow_near (k := 19) (by norm_num) hx hX b20.1 b20.2
  have b18 := grow_near (k := 18) (by norm_num) hx hX b19.1 b19.2
  have b17 := grow_near (k := 17) (by norm_num) hx hX b18.1 b18.2
  have b16 := grow_near (k := 16) (by norm_num) hx hX b17.1 b17.2
  have b15 := grow_near (k := 15) (by norm_num) hx hX b16.1 b16.2
  have b14 := grow_near (k := 14) (by norm_num) hx hX b15.1 b15.2
  have b13 := grow_near (k := 13) (by norm_num) hx hX b14.1 b14.2
  have b12 := grow_near (k := 12) (by norm_num) hx hX b13.1 b13.2
  have b11 := grow_near (k := 11) (by norm_num) hx hX b12.1 b12.2
  have b10 := grow_near (k := 10) (by norm_num) hx hX b11.1 b11.2
  have b9 := grow_near (k := 9) (by norm_num) hx hX b10.1 b10.2
  have b8 := grow_near (k := 8) (by norm_num) hx hX b9.1 b9.2
  have b7 := grow_near (k := 7) (by norm_num) hx hX b8.1 b8.2
  have b6 := grow_near (k := 6) (by norm_num) hx hX b7.1 b7.2
  have b5 := grow_near (k := 5) (by norm_num) hx hX b6.1 b6.2
  have b4 := grow_near (k := 4) (by norm_num) hx hX b5.1 b5.2
  have b3 := grow_near (k := 3) (by norm_num) hx hX b4.1 b4.2
  have b2 := grow_near (k := 2) (by norm_num) hx hX b3.1 b3.2
  have b1 := grow_near (k := 1) (by norm_num) hx hX b2.1 b2.2
  have e : powers X = (1 + X * (1 + X * (1 + X * (1 + X * (1 + X * (1 + X * (1 + X * (1 + X * (1 + X * (1 + X * (1 + X * (1 + X * (1 + X * (1 + X * (1 + X * (1 + X * (1 + X * (1 + X * (1 + X * (1 + X * (1 + X * (1 + X * (1 + X * (1 + X * (1 + X * (1 + X * 1 / ((26:ℤ):ℝ)) / ((25:ℤ):ℝ)) / ((24:ℤ):ℝ)) / ((23:ℤ):ℝ)) / ((22:ℤ):ℝ)) / ((21:ℤ):ℝ)) / ((20:ℤ):ℝ)) / ((19:ℤ):ℝ)) / ((18:ℤ):ℝ)) / ((17:ℤ):ℝ)) / ((16:ℤ):ℝ)) / ((15:ℤ):ℝ)) / ((14:ℤ):ℝ)) / ((13:ℤ):ℝ)) / ((12:ℤ):ℝ)) / ((11:ℤ):ℝ)) / ((10:ℤ):ℝ)) / ((9:ℤ):ℝ)) / ((8:ℤ):ℝ)) / ((7:ℤ):ℝ)) / ((6:ℤ):ℝ)) / ((5:ℤ):ℝ)) / ((4:ℤ):ℝ)) / ((3:ℤ):ℝ)) / ((2:ℤ):ℝ)) / ((1:ℤ):ℝ)) := by
    unfold powers; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; push_cast; ring
  rw [← e] at b1
  have := abs_add_le ((Vox.exponential x : ℝ) / K - powers X) (powers X - exp X)
  rw [sub_add_sub_cancel] at this
  have b : |(Vox.exponential x : ℝ) / K - powers X| ≤ 7 * ε := b1.1
  norm_num at b t ⊢; linarith

theorem square_near {u : ℤ} {U e M : ℝ} (hu : |u / K - U| ≤ e) (hU : 0 ≤ U ∧ U ≤ M) (he : e ≤ 1) :
    |(Vox.square u : ℝ) / K - U ^ 2| ≤ (2 * M + 1) * e + ε ∧ 0 ≤ U ^ 2 ∧ U ^ 2 ≤ M ^ 2 := by
  have e0 : 0 ≤ e := (abs_nonneg _).trans hu
  have m0 : |U| ≤ M := by rw [abs_of_nonneg hU.1]; exact hU.2
  have p := product1 hu hu m0 m0
  refine ⟨?_, sq_nonneg _, pow_le_pow_left₀ hU.1 hU.2 2⟩
  unfold Vox.square; rw [sq]; refine p.trans ?_
  nlinarith

theorem decay_near {a : ℤ} (h1 : 1 ≤ a) : |(Vox.decay a : ℝ) / K - exp (-50 * (hectares a - 0.2))| ≤ 2e-28 := by
  unfold Vox.decay
  split_ifs with h
  · obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (20000000 - a) / 256000000 := ⟨_, rfl⟩
    have a1 : (1:ℝ) ≤ a := by exact_mod_cast h1
    have a2 : (a:ℝ) < 148000000 := by exact_mod_cast h
    have x1 : -(1 / 2) ≤ X ∧ X ≤ 10 / 128 := by rw [hX]; constructor <;> linarith
    have x2 : |X| ≤ 1 / 2 := abs_le.2 ⟨x1.1, by linarith⟩
    have x3 : |(((20000000 - a) * Vox.one / 256000000 : ℤ) : ℝ) / K - X| ≤ ε := by
      have := unit_floor ((20000000 - a) * Vox.one) (d := 256000000) (by norm_num)
      have e : (((20000000 - a) * Vox.one : ℤ) : ℝ) / ((256000000 : ℤ) : ℝ) / K = X := by rw [hX]; push_cast [Vox.one]; field_simp
      rwa [e] at this
    have c0 := exponential_near x3 x2
    have u : exp X ≤ 1.085 := by
      have := exp_bound_div_one_sub_of_interval' (x := X)
      by_cases p : 0 < X
      · refine (this p (by linarith)).le.trans ?_
        rw [div_le_iff₀ (by linarith)]; linarith
      · have := exp_le_one_iff.2 (not_lt.1 p); linarith
    have c1 := square_near c0 ⟨(exp_pos X).le, u⟩ (by norm_num)
    have c2 := square_near c1.1 c1.2 (by norm_num)
    have c3 := square_near c2.1 c2.2 (by norm_num)
    have c4 := square_near c3.1 c3.2 (by norm_num)
    have c5 := square_near c4.1 c4.2 (by norm_num)
    have c6 := square_near c5.1 c5.2 (by norm_num)
    have c7 := (square_near c6.1 c6.2 (by norm_num)).1
    have e : ((((((exp X ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 = exp (-50 * (hectares a - 0.2)) := by
      simp only [← pow_mul]; norm_num; rw [← exp_nat_mul]; congr 1; rw [hX]; unfold hectares; push_cast; ring
    rw [e] at c7
    refine c7.trans ?_; norm_num
  · have a2 : (148000000:ℝ) ≤ a := by exact_mod_cast not_lt.1 h
    have e1 : exp (-50 * (hectares a - 0.2)) ≤ exp (-64) := by rw [exp_le_exp]; unfold hectares; linarith
    have e2 : exp (-64) * exp 1 ^ 64 = 1 := by rw [← exp_nat_mul, ← exp_add]; norm_num
    have e3 : (2.718 : ℝ) ^ 64 ≤ exp 1 ^ 64 := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) 64
    have e4 : (6e27 : ℝ) ≤ exp 1 ^ 64 := le_trans (by norm_num) e3
    have := exp_pos (-50 * (hectares a - 0.2))
    rw [Int.cast_zero, zero_div, zero_sub, abs_neg, abs_of_pos this]
    nlinarith [exp_pos (-64)]

theorem weight_near {a : ℤ} (h1 : 1 ≤ a) : |(Vox.weight a : ℝ) / K - s (hectares a)| ≤ 3e-28 := by
  have d := decay_near h1
  unfold Vox.weight s
  have E0 := exp_pos (-50 * (hectares a - 0.2))
  generalize exp (-50 * (hectares a - 0.2)) = E at *
  generalize Vox.decay a = D at *
  obtain ⟨d1, d2⟩ := abs_le.1 d
  have p : 0 < Vox.one + D := by
    have : (0:ℝ) < K + D := by
      have : -2e-28 < (D:ℝ) / K := by linarith
      rw [lt_div_iff₀ (by norm_num)] at this; linarith
    have : (0:ℝ) < ((Vox.one + D : ℤ) : ℝ) := by push_cast [Vox.one]; exact this
    exact_mod_cast this
  have q := unit_floor (Vox.one * Vox.one) p
  have e : ((Vox.one * Vox.one : ℤ) : ℝ) / ((Vox.one + D : ℤ) : ℝ) / K = 1 / (1 + D / K) := by
    have : ((Vox.one + D : ℤ) : ℝ) ≠ 0 := by exact_mod_cast p.ne'
    push_cast [Vox.one] at this ⊢; field_simp; norm_num
  rw [e] at q
  generalize (D:ℝ) / K = δ at *
  have r : |1 / (1 + δ) - 1 / (1 + E)| ≤ 2.1e-28 := by
    have p1 : 0 < 1 + δ := by linarith
    have : 1 / (1 + δ) - 1 / (1 + E) = (E - δ) / ((1 + δ) * (1 + E)) := by field_simp; ring
    rw [this, abs_div, abs_of_pos (by positivity : 0 < (1 + δ) * (1 + E)), div_le_iff₀ (by positivity), abs_sub_comm]
    have : 0.99 ≤ (1 + δ) * (1 + E) := by nlinarith
    linarith
  have := abs_add_le (((Vox.one * Vox.one / (Vox.one + D) : ℤ) : ℝ) / K - 1 / (1 + δ)) (1 / (1 + δ) - 1 / (1 + E))
  rw [sub_add_sub_cancel] at this
  refine this.trans ((add_le_add q r).trans ?_); norm_num

theorem weight_range {a : ℤ} (h1 : 1 ≤ a) : -1e-27 ≤ (Vox.weight a : ℝ) / K ∧ (Vox.weight a : ℝ) / K ≤ 1 + 1e-27 := by
  obtain ⟨p, q⟩ := abs_le.1 (weight_near h1); obtain ⟨u, v⟩ := s_range (hectares a)
  constructor <;> linarith

/-! ## The radius -/

local notation "B" => (1000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)

theorem hectares_range {a : ℤ} (h1 : 1 ≤ a) (h2 : a ≤ 10 ^ 15) : 0 ≤ hectares a ∧ hectares a ≤ 10 ^ 7 := by
  have a1 : (1:ℝ) ≤ a := by exact_mod_cast h1
  have a2 : (a:ℝ) ≤ 10 ^ 15 := by exact_mod_cast h2
  unfold hectares; constructor
  · positivity
  · rw [div_le_iff₀ (by norm_num)]; linarith

/-- A weight times a line in the logarithm. -/
theorem part_near {t t' l L c d : ℝ} (ht : |t' - t| ≤ 3e-28) (h0 : 0 ≤ t ∧ t ≤ 1) (hl : |l - L| ≤ 3e-26) (hL : -3 ≤ L ∧ L ≤ 17)
    (hc : 0 ≤ c ∧ c ≤ 14000) (hd : 0 ≤ d ∧ d ≤ 50000) : |10 * t' * (c * l + d) - 10 * t * (c * L + d)| ≤ 1e-20 := by
  have e : 10 * t' * (c * l + d) - 10 * t * (c * L + d) = 10 * ((t' - t) * (c * l + d) + t * (c * (l - L))) := by ring
  obtain ⟨l1, l2⟩ := abs_le.1 hl
  have m : |c * l + d| ≤ 3e5 := by rw [abs_le]; constructor <;> nlinarith
  have n : |c * (l - L)| ≤ 14000 * 3e-26 := by rw [abs_mul, abs_of_nonneg hc.1]; exact mul_le_mul hc.2 hl (abs_nonneg _) (by norm_num)
  have p : |(t' - t) * (c * l + d)| ≤ 3e-28 * 3e5 := by rw [abs_mul]; exact mul_le_mul ht m (abs_nonneg _) (by norm_num)
  have q : |t * (c * (l - L))| ≤ 1 * (14000 * 3e-26) := by
    rw [abs_mul, abs_of_nonneg h0.1]; exact mul_le_mul h0.2 n (abs_nonneg _) (by norm_num)
  rw [e, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 10)]
  have := abs_add_le ((t' - t) * (c * l + d)) (t * (c * (l - L)))
  refine (mul_le_mul_of_nonneg_left (this.trans (add_le_add p q)) (by norm_num)).trans ?_
  norm_num

theorem first_near {a : ℤ} (h1 : 1 ≤ a) (h2 : a ≤ 10 ^ 15) :
    |(Vox.first a : ℝ) / B - 1000 * ((1 - s (hectares a)) * small (hectares a))| ≤ 1e-20 := by
  obtain ⟨r1, r2⟩ := hectares_range h1 h2; obtain ⟨u, v⟩ := s_range (hectares a)
  have p := part_near (t := 1 - s (hectares a)) (t' := 1 - Vox.weight a / K) (c := 12684) (d := 38357)
    (by have := weight_near h1; rw [abs_sub_comm] at this; refine le_trans (le_of_eq ?_) this; congr 1; ring)
    ⟨by linarith, by linarith⟩ (log_near h1 h2) ⟨log_low r1, log_high r1 r2⟩ (by norm_num) (by norm_num)
  refine le_trans (le_of_eq ?_) p
  congr 1; unfold Vox.first small; push_cast [Vox.one]; ring

theorem second_near {a : ℤ} (h1 : 1 ≤ a) (h2 : a ≤ 10 ^ 15) :
    |(Vox.second a : ℝ) / B - 1000 * (s (hectares a) * large (hectares a))| ≤ 1e-20 := by
  obtain ⟨r1, r2⟩ := hectares_range h1 h2; obtain ⟨u, v⟩ := s_range (hectares a)
  have p := part_near (c := 14000) (d := 50000) (weight_near h1)
    ⟨by linarith, by linarith⟩ (log_near h1 h2) ⟨log_low r1, log_high r1 r2⟩ (by norm_num) (by norm_num)
  refine le_trans (le_of_eq ?_) p
  congr 1; unfold Vox.second large; push_cast [Vox.one]; ring

theorem unit_eq : (Vox.unit_of : ℝ) = B := by push_cast [Vox.unit_of, Vox.one]; norm_num
theorem unit_pos : 0 < Vox.unit_of := by norm_num [Vox.unit_of, Vox.one]
theorem slack_eq : (Vox.slack : ℝ) / Vox.unit_of = 1e-12 := by rw [unit_eq]; norm_num [Vox.slack]

theorem sum_near {a : ℤ} (h1 : 1 ≤ a) (h2 : a ≤ 10 ^ 15) :
    |((Vox.first a + Vox.second a : ℤ) : ℝ) / Vox.unit_of - 1000 * f (hectares a)| ≤ 2e-20 := by
  have := abs_add_le _ _ |>.trans (add_le_add (first_near h1 h2) (second_near h1 h2))
  rw [unit_eq]; refine le_trans (le_of_eq ?_) (this.trans (by norm_num))
  congr 1; unfold f; push_cast; ring

/-- The bounds of real_spec.ml: 10^-12 mm on either side. -/
theorem none_bounds {a : ℤ} (h1 : 1 ≤ a) (h2 : a ≤ 10 ^ 15) :
    |((Vox.first a + Vox.second a : ℤ) : ℝ) / Vox.unit_of - 1000 * f (hectares a)| ≤ Vox.slack / Vox.unit_of := by
  rw [slack_eq]; exact (sum_near h1 h2).trans (by norm_num)

theorem thousand {n : ℤ} {V : ℝ} {e : ℝ} (h : |(n:ℝ) / Vox.unit_of - 1000 * V| ≤ e) : |(n:ℝ) / ((1000 * Vox.unit_of : ℤ) : ℝ) - V| ≤ e / 1000 := by
  have u : (0:ℝ) < Vox.unit_of := by exact_mod_cast unit_pos
  have : (n:ℝ) / ((1000 * Vox.unit_of : ℤ) : ℝ) - V = ((n:ℝ) / Vox.unit_of - 1000 * V) / 1000 := by push_cast; field_simp
  rw [this, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 1000)]; gcongr

theorem slack_thousand : (Vox.slack : ℝ) / ((1000 * Vox.unit_of : ℤ) : ℝ) = 1e-15 := by push_cast; rw [unit_eq]; norm_num [Vox.slack]

/-- `m` of the rule, in metres. -/
theorem metres_bounds {a : ℤ} (h1 : 1 ≤ a) (h2 : a ≤ 10 ^ 15) :
    |(Vox.second a : ℝ) / ((1000 * Vox.unit_of : ℤ) : ℝ) - s (hectares a) * large (hectares a)| ≤ Vox.slack / ((1000 * Vox.unit_of : ℤ) : ℝ) := by
  rw [slack_thousand]; have := second_near h1 h2; rw [← unit_eq] at this; exact (thousand this).trans (by norm_num)

/-- The number that `second` rounds, for any whole `m`. -/
theorem second_bounds {a : ℤ} (h1 : 1 ≤ a) (h2 : a ≤ 10 ^ 15) (m : ℤ) :
    |((Vox.first a + 1000 * m * Vox.unit_of : ℤ) : ℝ) / Vox.unit_of - 1000 * ((1 - s (hectares a)) * small (hectares a) + m)| ≤ Vox.slack / Vox.unit_of := by
  have u : (0:ℝ) < Vox.unit_of := by exact_mod_cast unit_pos
  have := first_near h1 h2; rw [← unit_eq] at this
  rw [slack_eq]; refine le_trans (le_of_eq ?_) (this.trans (by norm_num))
  congr 1; push_cast; field_simp; ring

theorem whole_bounds {a : ℤ} (h1 : 1 ≤ a) (h2 : a ≤ 10 ^ 15) :
    |((Vox.first a + Vox.second a : ℤ) : ℝ) / ((1000 * Vox.unit_of : ℤ) : ℝ) - f (hectares a)| ≤ Vox.slack / ((1000 * Vox.unit_of : ℤ) : ℝ) := by
  rw [slack_thousand]; exact (thousand (sum_near h1 h2)).trans (by norm_num)

theorem none_right {a : ℤ} (h1 : 1 ≤ a) (h2 : a ≤ 10 ^ 15) (h : Vox.sure_none a) : Vox.radius_none a = radiusNone (hectares a) :=
  (clear_right unit_pos h (none_bounds h1 h2)).symm
theorem second_right {a : ℤ} (h1 : 1 ≤ a) (h2 : a ≤ 10 ^ 15) (h : Vox.sure_second a) : Vox.radius_second a = radiusSecond (hectares a) := by
  have m : round (s (hectares a) * large (hectares a)) = Vox.whole_metres a :=
    clear_right (by have := unit_pos; linarith) h.1 (metres_bounds h1 h2)
  unfold radiusSecond; rw [m]
  exact (clear_right unit_pos h.2 (second_bounds h1 h2 _)).symm
theorem whole_right {a : ℤ} (h1 : 1 ≤ a) (h2 : a ≤ 10 ^ 15) (h : Vox.sure_whole a) : Vox.radius_whole a = radiusWhole (hectares a) := by
  unfold radiusWhole Vox.radius_whole
  rw [clear_right (by have := unit_pos; linarith) h (whole_bounds h1 h2)]

/-- Also without `sure` the radius is one of the two whole numbers on either side. -/
theorem none_within {a : ℤ} (h1 : 1 ≤ a) (h2 : a ≤ 10 ^ 15) : |(Vox.radius_none a : ℝ) - 1000 * f (hectares a)| ≤ 1 / 2 + 1e-12 := by
  have := nearest_within unit_pos (none_bounds h1 h2); rwa [slack_eq] at this
theorem whole_within {a : ℤ} (h1 : 1 ≤ a) (h2 : a ≤ 10 ^ 15) : |(Vox.radius_whole a : ℝ) / 1000 - f (hectares a)| ≤ 1 / 2 + 1e-15 := by
  have := nearest_within (by have := unit_pos; linarith) (whole_bounds h1 h2); rw [slack_thousand] at this
  refine le_trans (le_of_eq ?_) this; unfold Vox.radius_whole; push_cast; congr 2; ring
theorem second_within {a : ℤ} (h1 : 1 ≤ a) (h2 : a ≤ 10 ^ 15) :
    |(Vox.whole_metres a : ℝ) - s (hectares a) * large (hectares a)| ≤ 1 / 2 + 1e-15 ∧
    |(Vox.radius_second a : ℝ) - 1000 * ((1 - s (hectares a)) * small (hectares a) + Vox.whole_metres a)| ≤ 1 / 2 + 1e-12 := by
  have p := nearest_within (by have := unit_pos; linarith) (metres_bounds h1 h2); rw [slack_thousand] at p
  have q := nearest_within unit_pos (second_bounds h1 h2 (Vox.whole_metres a)); rw [slack_eq] at q
  exact ⟨p, q⟩

/-- For whole square centimetres the bounds are close enough to tell two areas apart, so that nothing about `sure` is asked. -/
theorem sum_grows {a b : ℤ} (h1 : 1 ≤ a) (h : a < b) (h2 : b ≤ 10 ^ 15) : Vox.first a + Vox.second a < Vox.first b + Vox.second b := by
  have na := (abs_le.1 (sum_near h1 (by linarith))).2
  have nb := (abs_le.1 (sum_near (by linarith : 1 ≤ b) h2)).1
  obtain ⟨r1, r2⟩ := hectares_range (by linarith : 1 ≤ b) h2
  have ab : (a:ℝ) + 1 ≤ b := by exact_mod_cast h
  have d : 1 / 10 ^ 8 ≤ hectares b - hectares a := by unfold hectares; rw [← sub_div]; gcongr; linarith
  have g := f_grows (hectares_range h1 (by linarith)).1 (by have : (0:ℝ) < 1 / 10 ^ 8 := by norm_num
                                                            linarith : hectares a ≤ hectares b)
  have q : 9e-16 ≤ (hectares b - hectares a) / (hectares b + 0.05) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith
  have u : (0:ℝ) < Vox.unit_of := by exact_mod_cast unit_pos
  have : ((Vox.first a + Vox.second a : ℤ) : ℝ) / Vox.unit_of < ((Vox.first b + Vox.second b : ℤ) : ℝ) / Vox.unit_of := by linarith
  rw [div_lt_div_iff_of_pos_right u] at this; exact_mod_cast this

theorem none_grows {a b : ℤ} (h1 : 1 ≤ a) (h : a ≤ b) (h2 : b ≤ 10 ^ 15) : Vox.radius_none a ≤ Vox.radius_none b := by
  rcases h.eq_or_lt with e | e
  · rw [e]
  · exact nearest_mono unit_pos (sum_grows h1 e h2).le
theorem whole_grows {a b : ℤ} (h1 : 1 ≤ a) (h : a ≤ b) (h2 : b ≤ 10 ^ 15) : Vox.radius_whole a ≤ Vox.radius_whole b := by
  rcases h.eq_or_lt with e | e
  · rw [e]
  · exact mul_le_mul_of_nonneg_left (nearest_mono (by have := unit_pos; linarith) (sum_grows h1 e h2).le) (by norm_num)

/-- Every radius is from 1 mm to 3 km. -/
theorem radius_range {a : ℤ} (h1 : 1 ≤ a) (h2 : a ≤ 10 ^ 15) : (1 ≤ Vox.radius_none a ∧ Vox.radius_none a ≤ 3000000)
    ∧ (1 ≤ Vox.radius_second a ∧ Vox.radius_second a ≤ 3000000) ∧ 1 ≤ Vox.radius_whole a ∧ Vox.radius_whole a ≤ 3000000 := by
  obtain ⟨r1, r2⟩ := hectares_range h1 h2; obtain ⟨u, v⟩ := s_range (hectares a)
  have l1 := log_low r1; have l2 := log_high r1 r2
  have b1 : 3 ≤ small (hectares a) ∧ small (hectares a) ≤ 2900 := by unfold small; constructor <;> linarith
  have b2 : 3 ≤ large (hectares a) ∧ large (hectares a) ≤ 2900 := by unfold large; constructor <;> linarith
  have p1 : (1 - s (hectares a)) * 3 ≤ (1 - s (hectares a)) * small (hectares a) ∧ (1 - s (hectares a)) * small (hectares a) ≤ (1 - s (hectares a)) * 2900 :=
    ⟨mul_le_mul_of_nonneg_left b1.1 (by linarith), mul_le_mul_of_nonneg_left b1.2 (by linarith)⟩
  have p2 : s (hectares a) * 3 ≤ s (hectares a) * large (hectares a) ∧ s (hectares a) * large (hectares a) ≤ s (hectares a) * 2900 :=
    ⟨mul_le_mul_of_nonneg_left b2.1 u.le, mul_le_mul_of_nonneg_left b2.2 u.le⟩
  have f1 : 3 ≤ f (hectares a) ∧ f (hectares a) ≤ 2900 := by unfold f; constructor <;> linarith [p1.1, p1.2, p2.1, p2.2]
  obtain ⟨n1, n2⟩ := abs_le.1 (none_within h1 h2)
  obtain ⟨w1, w2⟩ := abs_le.1 (whole_within h1 h2)
  obtain ⟨t, t'⟩ := second_within h1 h2
  obtain ⟨m1, m2⟩ := abs_le.1 t; obtain ⟨q1, q2⟩ := abs_le.1 t'
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · have : (1:ℝ) ≤ Vox.radius_none a := by linarith [f1.1]
    exact_mod_cast this
  · have : (Vox.radius_none a : ℝ) ≤ 3000000 := by linarith [f1.2]
    exact_mod_cast this
  · have : (1:ℝ) ≤ Vox.radius_second a := by linarith [p1.1, p2.1]
    exact_mod_cast this
  · have : (Vox.radius_second a : ℝ) ≤ 3000000 := by linarith [p1.2, p2.2]
    exact_mod_cast this
  · have : (1:ℝ) ≤ Vox.radius_whole a := by linarith [f1.1]
    exact_mod_cast this
  · have : (Vox.radius_whole a : ℝ) ≤ 3000000 := by linarith [f1.2]
    exact_mod_cast this

/-! ## The zone -/

theorem pi_near : |(Vox.pi20 : ℝ) / Vox.ten20 - π| ≤ 1 / Vox.ten20 := by
  have := pi_gt_d20; have := pi_lt_d20
  norm_num [Vox.pi20, Vox.ten20]; rw [abs_le]; constructor <;> linarith

theorem area_bounds (r : ℤ) : |((Vox.pi20 * r * r : ℤ) : ℝ) / ((100000000 * Vox.ten20 : ℤ) : ℝ) - zoneArea r| ≤ ((r * r : ℤ) : ℝ) / ((100000000 * Vox.ten20 : ℤ) : ℝ) := by
  have t : (0:ℝ) < Vox.ten20 := by norm_num [Vox.ten20]
  have r0 : (0:ℝ) ≤ r ^ 2 / 100000000 := by positivity
  have e : ((Vox.pi20 * r * r : ℤ) : ℝ) / ((100000000 * Vox.ten20 : ℤ) : ℝ) - zoneArea r = (Vox.pi20 / Vox.ten20 - π) * (r ^ 2 / 100000000) := by
    unfold zoneArea; push_cast; field_simp; ring
  rw [e, abs_mul, abs_of_nonneg r0]
  refine (mul_le_mul_of_nonneg_right pi_near r0).trans (le_of_eq ?_); push_cast; field_simp

theorem area_right {r : ℤ} (h : Vox.sure_area r) : Vox.zone_area r = round (zoneArea r) :=
  (clear_right (by norm_num [Vox.ten20]) h (area_bounds r)).symm

theorem pi_between : (Vox.pi20 : ℝ) < π * Vox.ten20 ∧ π * Vox.ten20 < Vox.pi20 + 1 := by
  have := pi_gt_d20; have := pi_lt_d20
  norm_num [Vox.pi20, Vox.ten20]; constructor <;> linarith

theorem beyond_right {r a : ℤ} (hr : 1 ≤ r) (h : Vox.sure_beyond r a) : Vox.is_beyond r a ↔ π * r ^ 2 / 100 < a := by
  obtain ⟨p, q⟩ := pi_between
  have r0 : (0:ℝ) < r ^ 2 := by have : (1:ℝ) ≤ r := by exact_mod_cast hr
                                positivity
  have t : (0:ℝ) < Vox.ten20 := by norm_num [Vox.ten20]
  have e : π * r ^ 2 / 100 < a ↔ π * Vox.ten20 * r ^ 2 < 100 * Vox.ten20 * a := by
    rw [div_lt_iff₀ (by norm_num)]; constructor <;> intro h <;> nlinarith
  rw [e]; constructor
  · intro k
    have k' : ((Vox.pi20:ℝ) + 1) * r * r ≤ 100 * Vox.ten20 * a := by exact_mod_cast k
    nlinarith
  · intro k; rcases h with h | h
    · exact h
    · have h' : 100 * Vox.ten20 * a ≤ (Vox.pi20:ℝ) * r * r := by exact_mod_cast h
      nlinarith

/-! ## The scales -/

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

theorem angle_near {y : ℤ} (hy : |y| ≤ 60000000000) : |(Vox.angle y : ℝ) / K - angle y| ≤ 4e-21 ∧ |angle y| ≤ 1.0472 ∧ |y / 180000000000 * (Vox.pi20 / Vox.ten20 : ℝ)| ≤ 1.0473
    ∧ |(Vox.angle y : ℝ) / K - y / 180000000000 * (Vox.pi20 / Vox.ten20)| ≤ ε := by
  have y1 : |(y:ℝ)| ≤ 60000000000 := by exact_mod_cast hy
  have y2 : |(y:ℝ) / 180000000000| ≤ 1 / 3 := by rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 180000000000)]; linarith
  have a1 : angle y = y / 180000000000 * π := by unfold angle; ring
  have p := unit_floor (y * Vox.pi20 * Vox.one) (d := 180000000000 * Vox.ten20) (by norm_num [Vox.ten20])
  have e : ((y * Vox.pi20 * Vox.one : ℤ) : ℝ) / ((180000000000 * Vox.ten20 : ℤ) : ℝ) / K = y / 180000000000 * (Vox.pi20 / Vox.ten20) := by
    push_cast [Vox.one, Vox.ten20, Vox.pi20]; ring
  rw [e] at p
  have q : |y / 180000000000 * (Vox.pi20 / Vox.ten20 : ℝ) - y / 180000000000 * π| ≤ 1 / 3 * (1 / Vox.ten20) := by
    rw [← mul_sub, abs_mul]; exact mul_le_mul y2 pi_near (abs_nonneg _) (by norm_num)
  have pi1 := pi_gt_d20; have pi2 := pi_lt_d20
  have r : |angle y| ≤ 1.0472 := by
    rw [a1, abs_mul, abs_of_pos pi_pos]
    refine (mul_le_mul y2 pi2.le pi_pos.le (by norm_num)).trans ?_; norm_num
  refine ⟨?_, r, ?_, p⟩
  · rw [a1]; refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans ((add_le_add p q).trans ?_))
    · congr 1; unfold Vox.angle; ring
    · norm_num [Vox.ten20]
  · rw [abs_mul]; refine (mul_le_mul y2 (le_of_eq (abs_of_pos (by norm_num [Vox.pi20, Vox.ten20]))) (abs_nonneg _) (by norm_num)).trans ?_
    norm_num [Vox.pi20, Vox.ten20]

theorem cosine_at {y : ℤ} (hy : |y| ≤ 60000000000) : |(Vox.cosine (Vox.angle y) : ℝ) / K - cos (angle y)| ≤ 5e-21 := by
  obtain ⟨p, _, q, r⟩ := angle_near hy
  have t := cosine_near r (by linarith)
  have l := abs_cos_sub_cos_le (y / 180000000000 * (Vox.pi20 / Vox.ten20 : ℝ)) (angle y)
  have l2 : |y / 180000000000 * (Vox.pi20 / Vox.ten20 : ℝ) - angle y| ≤ 4e-21 + ε := by
    have h := abs_add_le (y / 180000000000 * (Vox.pi20 / Vox.ten20 : ℝ) - Vox.angle y / K) (Vox.angle y / K - angle y)
    rw [sub_add_sub_cancel] at h; rw [abs_sub_comm] at r; linarith
  have h := abs_add_le ((Vox.cosine (Vox.angle y) : ℝ) / K - cos (y / 180000000000 * (Vox.pi20 / Vox.ten20 : ℝ)))
    (cos (y / 180000000000 * (Vox.pi20 / Vox.ten20 : ℝ)) - cos (angle y))
  rw [sub_add_sub_cancel] at h
  refine h.trans ((add_le_add t (l.trans l2)).trans ?_); norm_num

theorem ecc_eq : ecc = (Vox.e_above : ℝ) / Vox.e_below := by norm_num [ecc, flattening, Vox.e_above, Vox.e_below, Vox.flat]
theorem ecc_pos : 0 < ecc := by norm_num [ecc, flattening]
theorem ecc_small : ecc < 0.0067 := by norm_num [ecc, flattening]
theorem e_below_pos : 0 < Vox.e_below := by norm_num [Vox.e_below, Vox.flat]

theorem w_range (φ : ℝ) : 0.9933 ≤ w φ ∧ w φ ≤ 1 := by
  have h1 := sin_sq_le_one φ; have h0 := sq_nonneg (sin φ); have := ecc_pos; have := ecc_small
  unfold w; constructor <;> nlinarith

theorem shrink_near {y : ℤ} (hy : |y| ≤ 60000000000) : |(Vox.shrink y : ℝ) / K - w (angle y)| ≤ 1e-22 := by
  have c := cosine_at hy
  have c1 : |cos (angle y)| ≤ 1 := abs_cos_le_one _
  have p := product1 c c c1 c1
  unfold Vox.shrink
  generalize Vox.cosine (Vox.angle y) = C at *
  dsimp only
  generalize C * C / Vox.one = D at *
  have q := unit_floor (Vox.e_above * (Vox.one - D)) e_below_pos
  have e : ((Vox.e_above * (Vox.one - D) : ℤ) : ℝ) / Vox.e_below / K = ecc * (1 - D / K) := by
    rw [ecc_eq]; push_cast [Vox.one]; field_simp
  rw [e] at q
  have W : w (angle y) = 1 - ecc * (1 - cos (angle y) * cos (angle y)) := by unfold w; rw [sin_sq]; ring
  have r : |ecc * (1 - D / K) - ecc * (1 - cos (angle y) * cos (angle y))| ≤ 0.0067 * 1.1e-20 := by
    rw [← mul_sub, abs_mul, abs_of_pos ecc_pos]
    refine mul_le_mul ecc_small.le ?_ (abs_nonneg _) (by norm_num)
    rw [abs_sub_comm] at p; refine le_trans (le_of_eq ?_) (p.trans (by norm_num)); congr 1; ring
  have h := abs_add_le (((Vox.e_above * (Vox.one - D) / Vox.e_below : ℤ) : ℝ) / K - ecc * (1 - D / K)) (ecc * (1 - D / K) - ecc * (1 - cos (angle y) * cos (angle y)))
  rw [sub_add_sub_cancel] at h
  rw [W]; refine le_trans (le_of_eq ?_) (h.trans ((add_le_add q r).trans (by norm_num)))
  rw [abs_sub_comm]; congr 1; push_cast [Vox.one]; ring

theorem root_near {y r : ℤ} (hy : |y| ≤ 60000000000) (h : Vox.is_root y r) : |(r:ℝ) / K - √(w (angle y))| ≤ 2e-22 ∧ 0.99 ≤ (r:ℝ) / K := by
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  have n := shrink_near hy
  obtain ⟨w1, w2⟩ := w_range (angle y)
  have r0 : (0:ℝ) ≤ r := by exact_mod_cast h0
  have k1 : (r:ℝ) * r ≤ Vox.shrink y * K := by have : ((r * r : ℤ) : ℝ) ≤ ((Vox.shrink y * Vox.one : ℤ) : ℝ) := by exact_mod_cast h1
                                               push_cast [Vox.one] at this; exact this
  have k2 : Vox.shrink y * K < ((r:ℝ) + 1) * (r + 1) := by have : ((Vox.shrink y * Vox.one : ℤ) : ℝ) < (((r + 1) * (r + 1) : ℤ) : ℝ) := by exact_mod_cast h2
                                                           push_cast [Vox.one] at this; exact this
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = r / K := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = √(w (angle y)) := ⟨_, rfl⟩
  have s2 : S * S = w (angle y) := by rw [hS]; exact mul_self_sqrt (by linarith)
  have s0 : 0.991 ≤ S := by rw [hS]; exact le_sqrt_of_sq_le (by norm_num; linarith)
  have j1 : R * R ≤ Vox.shrink y / K := by rw [hR, le_div_iff₀ (by norm_num)]; refine le_trans (le_of_eq ?_) (le_of_le_of_eq (div_le_div_of_nonneg_right k1 (by norm_num : (0:ℝ) ≤ K)) ?_) <;> field_simp
  have j2 : Vox.shrink y / K < (R + ε) * (R + ε) := by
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

theorem root_pos {y r : ℤ} (hy : |y| ≤ 60000000000) (h : Vox.is_root y r) : 0 < r := by
  have := (root_near hy h).2
  have : (0:ℝ) < r := by rw [le_div_iff₀ (by norm_num)] at this; linarith
  exact_mod_cast this

theorem scaled {n d : ℤ} (hd : 0 < d) : ((1000000000 * n : ℤ) : ℝ) / ((1000000000 * d : ℤ) : ℝ) = n / d ∧ (d : ℝ) / ((1000000000 * d : ℤ) : ℝ) = 1e-9 := by
  have : (0:ℝ) < d := by exact_mod_cast hd
  constructor <;> (push_cast; field_simp; try norm_num)

theorem east_below_pos {y r : ℤ} (hy : |y| ≤ 60000000000) (h : Vox.is_root y r) : 0 < Vox.east_below r := by
  have := root_pos hy h; unfold Vox.east_below Vox.ten20; positivity
theorem east_bounds {y r : ℤ} (hy : |y| ≤ 60000000000) (h : Vox.is_root y r) :
    |((1000000000 * Vox.east_above y : ℤ) : ℝ) / ((1000000000 * Vox.east_below r : ℤ) : ℝ) - scaleEast (angle y)|
      ≤ (Vox.east_below r : ℝ) / ((1000000000 * Vox.east_below r : ℤ) : ℝ) := by
  obtain ⟨s1, s2⟩ := scaled (n := Vox.east_above y) (east_below_pos hy h)
  obtain ⟨r1, r2⟩ := root_near hy h
  have S0 : 0.99 ≤ √(w (angle y)) := le_sqrt_of_sq_le (by norm_num; linarith [(w_range (angle y)).1])
  have c1 := abs_cos_le_one (angle y)
  have q := quotient (cosine_at hy) r1 c1 (by linarith) (by linarith)
  have Q : |cos (angle y) / √(w (angle y))| ≤ 1.1 := by
    rw [abs_div, abs_of_pos (by linarith : 0 < √(w (angle y))), div_le_iff₀ (by linarith)]; linarith
  have p := with_pi q Q
  have r0 : (0:ℝ) < r := by exact_mod_cast root_pos hy h
  rw [s1, s2]; refine le_trans (le_of_eq ?_) (p.trans (by norm_num))
  congr 1; unfold Vox.east_above Vox.east_below scaleEast axis; push_cast [Vox.axis]
  have : (Vox.ten20:ℝ) ≠ 0 := by norm_num [Vox.ten20]
  field_simp

theorem north_below_pos {y r : ℤ} (hy : |y| ≤ 60000000000) (h : Vox.is_root y r) : 0 < Vox.north_below y r := by
  have := root_pos hy h; have := e_below_pos
  have : 0 < Vox.shrink y := by
    have n := (abs_le.1 (shrink_near hy)).1; have := (w_range (angle y)).1
    have : (0:ℝ) < Vox.shrink y / K := by linarith
    have : (0:ℝ) < Vox.shrink y := by rwa [lt_div_iff₀ (by norm_num), zero_mul] at this
    exact_mod_cast this
  unfold Vox.north_below Vox.ten20; positivity
theorem north_bounds {y r : ℤ} (hy : |y| ≤ 60000000000) (h : Vox.is_root y r) :
    |((1000000000 * Vox.north_above : ℤ) : ℝ) / ((1000000000 * Vox.north_below y r : ℤ) : ℝ) - scaleNorth (angle y)|
      ≤ (Vox.north_below y r : ℝ) / ((1000000000 * Vox.north_below y r : ℤ) : ℝ) := by
  obtain ⟨s1, s2⟩ := scaled (n := Vox.north_above) (north_below_pos hy h)
  obtain ⟨r1, r2⟩ := root_near hy h
  obtain ⟨w1, w2⟩ := w_range (angle y)
  have n := shrink_near hy
  have S0 : 0.99 ≤ √(w (angle y)) := le_sqrt_of_sq_le (by norm_num; linarith)
  have S1 : √(w (angle y)) ≤ 1 := sqrt_le_one.2 w2
  obtain ⟨n1, n2⟩ := abs_le.1 n; obtain ⟨m1, m2⟩ := abs_le.1 r1
  have d : |(Vox.shrink y : ℝ) / K * (r / K) - w (angle y) * √(w (angle y))| ≤ 4e-22 := by
    have e : (Vox.shrink y : ℝ) / K * (r / K) - w (angle y) * √(w (angle y)) = (Vox.shrink y / K - w (angle y)) * (r / K) + w (angle y) * (r / K - √(w (angle y))) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (by linarith : (0:ℝ) < r / K), abs_of_pos (by linarith : 0 < w (angle y))]
    have : |(Vox.shrink y : ℝ) / K - w (angle y)| * (r / K) ≤ 1e-22 * 1.1 := mul_le_mul n (by linarith) (by linarith) (by norm_num)
    have : w (angle y) * |r / K - √(w (angle y))| ≤ 1 * 2e-22 := mul_le_mul w2 r1 (abs_nonneg _) (by norm_num)
    linarith
  have c1 : |1 - ecc| ≤ 1 := by rw [abs_le]; constructor <;> linarith [ecc_pos, ecc_small]
  have q := quotient (x := 1 - ecc) (X := 1 - ecc) (a := 0) (by simp) d c1 (by nlinarith) (by nlinarith)
  have Q : |(1 - ecc) / (w (angle y) * √(w (angle y)))| ≤ 1.1 := by
    have : 0.98 ≤ w (angle y) * √(w (angle y)) := by nlinarith
    rw [abs_div, abs_of_pos (by linarith : 0 < w (angle y) * √(w (angle y))), div_le_iff₀ (by linarith)]; linarith
  have p := with_pi q Q
  rw [s1, s2]; refine le_trans (le_of_eq ?_) (p.trans (by norm_num))
  congr 1; rw [ecc_eq]; unfold Vox.north_above Vox.north_below scaleNorth axis; rw [ecc_eq]; push_cast [Vox.axis, Vox.one]
  have : (Vox.ten20:ℝ) ≠ 0 := by norm_num [Vox.ten20]
  have : (Vox.e_below:ℝ) ≠ 0 := by exact_mod_cast e_below_pos.ne'
  have r0 : (r:ℝ) ≠ 0 := by exact_mod_cast (root_pos hy h).ne'
  have w0 : (Vox.shrink y:ℝ) ≠ 0 := by
    intro z; rw [z] at n1; norm_num at n1; linarith
  field_simp

theorem east_right {y r : ℤ} (hy : |y| ≤ 60000000000) (h : Vox.is_root y r) (c : Vox.sure_east y r) : Vox.scale_east y r = round (scaleEast (angle y)) :=
  (clear_right (by have := east_below_pos hy h; linarith) c (east_bounds hy h)).symm
theorem north_right {y r : ℤ} (hy : |y| ≤ 60000000000) (h : Vox.is_root y r) (c : Vox.sure_north y r) : Vox.scale_north y r = round (scaleNorth (angle y)) :=
  (clear_right (by have := north_below_pos hy h; linarith) c (north_bounds hy h)).symm

theorem scales_within {y r : ℤ} (hy : |y| ≤ 60000000000) (h : Vox.is_root y r) :
    |((1000000000 * Vox.east_above y : ℤ) : ℝ) / ((1000000000 * Vox.east_below r : ℤ) : ℝ) - scaleEast (angle y)| ≤ 1e-9 ∧
    |((1000000000 * Vox.north_above : ℤ) : ℝ) / ((1000000000 * Vox.north_below y r : ℤ) : ℝ) - scaleNorth (angle y)| ≤ 1e-9 := by
  have p := east_bounds hy h; have q := north_bounds hy h
  rw [(scaled (n := Vox.east_above y) (east_below_pos hy h)).2] at p
  rw [(scaled (n := Vox.north_above) (north_below_pos hy h)).2] at q
  exact ⟨p, q⟩

/-- There is one root, so the numbers do not depend on how it is found. -/
theorem one_root {y r t : ℤ} (h : Vox.is_root y r) (k : Vox.is_root y t) : r = t := by
  obtain ⟨⟨a, b⟩, c⟩ := h; obtain ⟨⟨d, e⟩, f⟩ := k
  apply le_antisymm <;> by_contra q <;> push Not at q <;> nlinarith

end Zone
