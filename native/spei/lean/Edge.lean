import Normal

/-! An edge: how far `edge_by_sums` is from ln (N / (1 - N)). `U` is 10^60, the unit of the two sums. -/
open Finset
namespace Spei
open Vox

noncomputable def U : ℝ := 10 ^ 60
theorem U_pos : 0 < U := by unfold U; positivity
theorem two_real : ((one60 : ℤ) : ℝ) = U := by unfold one60 U; norm_num
theorem two_pos : 0 < one60 := by decide

/-! ### The sums from their last term on -/
/-- 1 + x / d j (1 + x / d (j + 1) (...)), n terms behind the first. -/
noncomputable def nest (x : ℝ) (d : ℕ → ℕ) : ℕ → ℕ → ℝ
  | _, 0 => 1
  | j, n + 1 => 1 + x / d j * nest x d (j + 1) n
theorem nest_one (x : ℝ) (hx : 0 ≤ x) (d : ℕ → ℕ) (n : ℕ) : ∀ j, 1 ≤ nest x d j n := by
  induction n with
  | zero => intro j; simp [nest]
  | succ n ih => intro j; rw [nest]; have := ih (j + 1); have : 0 ≤ x / d j * nest x d (j + 1) n := by positivity
                 linarith
theorem nest_expo (x : ℝ) (n : ℕ) : ∀ j : ℕ, x ^ j / j.factorial * nest x (fun j => j + 1) j n = ∑ i ∈ range (n + 1), x ^ (j + i) / (j + i).factorial := by
  induction n with
  | zero => intro j; simp [nest]
  | succ n ih =>
    intro j; rw [Finset.sum_range_succ', nest]
    have h := ih (j + 1)
    have s : ∀ i, j + 1 + i = j + (i + 1) := by intro i; omega
    simp only [s] at h; rw [← h, Nat.factorial_succ]; push_cast; have : (j.factorial : ℝ) ≠ 0 := by positivity
    simp only [Nat.add_zero]; field_simp; ring
theorem nest_steps (e : ℝ) (n : ℕ) : ∀ j : ℕ, e ^ (2 * j + 1) / odd j * nest (e ^ 2) (fun j => 2 * j + 3) j n = ∑ i ∈ range (n + 1), e ^ (2 * (j + i) + 1) / odd (j + i) := by
  induction n with
  | zero => intro j; simp [nest]
  | succ n ih =>
    intro j; rw [Finset.sum_range_succ', nest]
    have h := ih (j + 1)
    have s : ∀ i, j + 1 + i = j + (i + 1) := by intro i; omega
    simp only [s] at h; rw [← h, odd_succ]; push_cast; have := (odd_pos j).ne'
    have : (2 * (j : ℝ) + 3) ≠ 0 := by positivity
    simp only [Nat.add_zero]; field_simp; ring

theorem exp_parts_zero (p q k : ℤ) : exp_parts p q k 0 = one60 := by rw [exp_parts]; simp
theorem exp_parts_succ (p q k : ℤ) (n : ℕ) : exp_parts p q k ((n + 1 : ℕ) : ℤ) = one60 + p * exp_parts p q (k + 1) n / (q * k) := by
  rw [exp_parts, dif_neg (by push_cast; omega)]; congr 4; push_cast; ring
theorem step_parts_zero (p q k : ℤ) : step_parts p q k 0 = one60 := by rw [step_parts]; simp
theorem step_parts_succ (p q k : ℤ) (n : ℕ) : step_parts p q k ((n + 1 : ℕ) : ℤ) = one60 + p * step_parts p q (k + 2) n / (q * k) := by
  rw [step_parts, dif_neg (by push_cast; omega)]; congr 4; push_cast; ring
/-- One step of either sum. -/
theorem nest_near (p q k o : ℤ) (d : ℕ → ℕ) (j n : ℕ) (hp : 0 ≤ p) (hq : 0 < q) (hk : 0 < k) (e : (d j : ℤ) = k)
    (i : (o : ℝ) ≤ nest ((p : ℝ) / q) d (j + 1) n * U ∧ nest ((p : ℝ) / q) d (j + 1) n * U ≤ o + nest ((p : ℝ) / q) d (j + 1) n) :
    ((one60 + p * o / (q * k) : ℤ) : ℝ) ≤ nest ((p : ℝ) / q) d j (n + 1) * U ∧ nest ((p : ℝ) / q) d j (n + 1) * U ≤ ((one60 + p * o / (q * k) : ℤ) : ℝ) + nest ((p : ℝ) / q) d j (n + 1) := by
  have q' : (0 : ℝ) < q := by exact_mod_cast hq
  have k' : (0 : ℝ) < k := by exact_mod_cast hk
  have p' : (0 : ℝ) ≤ p := by exact_mod_cast hp
  have a := div_le (p * o) (q * k) (mul_pos hq hk); have b := lt_div (p * o) (q * k) (mul_pos hq hk)
  have dk : (d j : ℝ) = k := by exact_mod_cast e
  rw [nest, dk]; set T := nest ((p : ℝ) / q) d (j + 1) n
  have c : ((p * o : ℤ) : ℝ) / ((q * k : ℤ) : ℝ) = (p : ℝ) / q / k * o := by push_cast; field_simp
  rw [c] at a b; push_cast; rw [two_real]
  have f : 0 ≤ (p : ℝ) / q / k := by positivity
  have g1 := mul_le_mul_of_nonneg_left i.1 f; have g2 := mul_le_mul_of_nonneg_left i.2 f
  constructor <;> nlinarith
theorem exp_parts_near (p q : ℤ) (hp : 0 ≤ p) (hq : 0 < q) (n : ℕ) : ∀ j : ℕ, let T := nest ((p : ℝ) / q) (fun j => j + 1) j n
    (exp_parts p q (j + 1) n : ℝ) ≤ T * U ∧ T * U ≤ exp_parts p q (j + 1) n + T := by
  induction n with
  | zero => intro j; simp [nest, exp_parts_zero, two_real]
  | succ n ih =>
    intro j; rw [exp_parts_succ]; have := ih (j + 1); push_cast at this
    exact nest_near p q (j + 1) _ (fun j => j + 1) j n hp hq (by omega) (by push_cast; rfl) this
theorem step_parts_near (p q : ℤ) (hp : 0 ≤ p) (hq : 0 < q) (n : ℕ) : ∀ j : ℕ, let T := nest ((p : ℝ) / q) (fun j => 2 * j + 3) j n
    (step_parts p q (2 * j + 3) n : ℝ) ≤ T * U ∧ T * U ≤ step_parts p q (2 * j + 3) n + T := by
  induction n with
  | zero => intro j; simp [nest, step_parts_zero, two_real]
  | succ n ih =>
    intro j; rw [step_parts_succ]; have := ih (j + 1); push_cast at this
    have s : 2 * (j : ℤ) + 3 + 2 = 2 * (j + 1) + 3 := by ring
    rw [s]; exact nest_near p q (2 * j + 3) _ (fun j => 2 * j + 3) j n hp hq (by omega) (by push_cast; rfl) this

/-! ### What is left out, and what lies beyond e -/
theorem odd_large (i : ℕ) : (2 : ℝ) ^ i * i.factorial ≤ odd i := by
  induction i with
  | zero => simp [odd]
  | succ i ih => rw [odd_succ, pow_succ, Nat.factorial_succ]; push_cast; have : (0 : ℝ) ≤ 2 ^ i * i.factorial := by positivity
                 have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
                 nlinarith
theorem rest_near (e : ℝ) (h : 0 ≤ e) (n : ℕ) : e ^ (2 * n + 3) / odd (n + 1) ≤ e * ((e ^ 2 / 2) ^ (n + 1) / (n + 1).factorial) := by
  have a := odd_large (n + 1)
  have b : e * ((e ^ 2 / 2) ^ (n + 1) / (n + 1).factorial) = e ^ (2 * n + 3) / (2 ^ (n + 1) * (n + 1).factorial) := by
    rw [div_pow, ← pow_mul]; field_simp; rw [← pow_succ']; congr 1
  rw [b]; exact div_le_div_of_nonneg_left (by positivity) (by positivity) a
theorem beyond (e : ℝ) (h0 : 0 ≤ e) (k : ℕ) (hk : (e + 1) ^ 2 / 2 ≤ k) : 1 / 3 ^ k ≤ h - G e := by
  have a := G_below (e + 1)
  have b : G (e + 1) - G e = ∫ u in e..(e + 1), bell u := by
    unfold G; exact intervalIntegral.integral_interval_sub_left (bell_continuous.intervalIntegrable _ _) (bell_continuous.intervalIntegrable _ _)
  have c : ∫ u in e..(e + 1), bell (e + 1) ≤ ∫ u in e..(e + 1), bell u := by
    refine intervalIntegral.integral_mono_on (by linarith) (continuous_const.intervalIntegrable _ _) (bell_continuous.intervalIntegrable _ _) fun u hu => ?_
    unfold bell; refine Real.exp_le_exp.2 ?_; have := hu.1; have := hu.2; nlinarith
  rw [intervalIntegral.integral_const] at c; simp only [add_sub_cancel_left, one_smul] at c
  have d : 1 / 3 ^ k ≤ bell (e + 1) := by
    have x : Real.exp (-(k : ℝ)) ≤ bell (e + 1) := by unfold bell; exact Real.exp_le_exp.2 (by linarith)
    refine le_trans ?_ x
    rw [Real.exp_neg, one_div]; refine inv_anti₀ (Real.exp_pos _) ?_
    have : Real.exp (k : ℝ) = Real.exp 1 ^ k := by rw [← Real.exp_nat_mul, mul_one]
    rw [this]; exact pow_le_pow_left₀ (Real.exp_pos _).le (by have := Real.exp_one_lt_d9; linarith) k
  linarith
theorem h_near : |(half_root : ℝ) / U - h| ≤ 2 / U ∧ h ≤ 13 / 10 := by
  obtain ⟨a, b⟩ := pi_near
  have r : (half_root : ℝ) / U ≤ h ∧ h ≤ (half_root : ℝ) / U + 2 / U := by
    unfold h; constructor
    · refine Real.le_sqrt_of_sq_le ?_; refine le_trans ?_ (div_le_div_of_nonneg_right a.le (by norm_num)); unfold half_root U; norm_num
    · refine Real.sqrt_le_iff.2 ⟨by unfold half_root U; norm_num, ?_⟩; refine le_trans (div_le_div_of_nonneg_right b.le (by norm_num)) ?_; unfold half_root U; norm_num
  have p : 0 ≤ 2 / U := by have := U_pos; positivity
  refine ⟨by rw [abs_le]; constructor <;> linarith [r.1, r.2], r.2.trans ?_⟩
  unfold half_root U; norm_num
theorem log_close (u v d t : ℝ) (ht : 0 < t) (hu : t ≤ u) (hd : 0 ≤ d) (hd2 : 2 * d ≤ t) (h : |v - u| ≤ d) : 0 < v ∧ |Real.log v - Real.log u| ≤ 2 * d / t := by
  rw [abs_le] at h
  have v0 : t / 2 ≤ v := by linarith [h.1]
  have vp : 0 < v := by linarith
  have up : 0 < u := by linarith
  refine ⟨vp, ?_⟩
  have a := Real.log_le_sub_one_of_pos (div_pos vp up); have b := Real.log_le_sub_one_of_pos (div_pos up vp)
  rw [Real.log_div vp.ne' up.ne'] at a; rw [Real.log_div up.ne' vp.ne'] at b
  have a' : v / u - 1 ≤ 2 * d / t := by rw [div_sub_one up.ne', div_le_div_iff₀ up ht]; nlinarith [h.1, h.2]
  have b' : u / v - 1 ≤ 2 * d / t := by rw [div_sub_one vp.ne', div_le_div_iff₀ vp ht]; nlinarith [h.1, h.2]
  rw [abs_le]; constructor <;> linarith

/-- What the two whole numbers A' and B' of the sums stand for, times the bell: 1 and G e. -/
theorem sums_close (e a b r : ℝ) (n : ℕ) (e0 : 0 < e) (h12 : e ≤ 12) (hr : (e ^ 2 / 2) ^ (n + 1) / (n + 1).factorial ≤ r)
    (A : a ≤ expo (e ^ 2 / 2) n * U ∧ expo (e ^ 2 / 2) n * U ≤ a + expo (e ^ 2 / 2) n) (T : ℝ) (st : e * T = steps e n) (B : b ≤ T * U ∧ T * U ≤ b + T) :
    (1 - r - 1 / U ≤ bell e * (a / U) ∧ bell e * (a / U) ≤ 1) ∧ (G e - 12 * r - 2 * (1 / U) ≤ bell e * (e * (b / U)) ∧ bell e * (e * (b / U)) ≤ G e) := by
  have hU := U_pos
  have c := expo_near (e ^ 2 / 2) (by positivity) n; have d := steps_near e e0.le n
  have be : Real.exp (-(e ^ 2 / 2)) = bell e := by unfold bell; congr 1; ring
  rw [be] at c; rw [← st] at d
  have rn := rest_near e e0.le n
  have bp := bell_pos e
  have U1 : 0 < 1 / U := by positivity
  have Gh := G_below e; have h13 := h_near.2
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · have x : expo (e ^ 2 / 2) n - 1 / U * expo (e ^ 2 / 2) n ≤ a / U := by
      rw [le_div_iff₀ hU, sub_mul]; have : 1 / U * expo (e ^ 2 / 2) n * U = expo (e ^ 2 / 2) n := by field_simp
      linarith [A.2]
    have y := mul_le_mul_of_nonneg_left x bp.le
    have z := mul_le_mul_of_nonneg_left c.2 U1.le
    have w : bell e * (expo (e ^ 2 / 2) n - 1 / U * expo (e ^ 2 / 2) n) = bell e * expo (e ^ 2 / 2) n - 1 / U * (bell e * expo (e ^ 2 / 2) n) := by ring
    linarith [c.1]
  · have x : a / U ≤ expo (e ^ 2 / 2) n := by rw [div_le_iff₀ hU]; exact A.1
    exact (mul_le_mul_of_nonneg_left x bp.le).trans c.2
  · have x : T - 1 / U * T ≤ b / U := by
      rw [le_div_iff₀ hU, sub_mul]; have : 1 / U * T * U = T := by field_simp
      linarith [B.2]
    have y := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left x e0.le) bp.le
    have k1 := mul_le_mul_of_nonneg_left d.2 U1.le
    have k2 : 1 / U * G e ≤ 1 / U * 2 := mul_le_mul_of_nonneg_left (by linarith) U1.le
    have k3 : e * ((e ^ 2 / 2) ^ (n + 1) / (n + 1).factorial) ≤ 12 * r := mul_le_mul h12 hr (by positivity) (by norm_num)
    have w : bell e * (e * (T - 1 / U * T)) = bell e * (e * T) - 1 / U * (bell e * (e * T)) := by ring
    linarith [d.1]
  · have x : b / U ≤ T := by rw [div_le_iff₀ hU]; exact B.1
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left x e0.le) bp.le).trans d.2
theorem half_close (al r : ℝ) (al0 : 0 ≤ al) (r0 : 0 ≤ r) (al1 : al ≤ 1) (al2 : 1 - r - 1 / U ≤ al) : |(half_root : ℝ) / U * al - h| ≤ 2 * r + 4 * (1 / U) := by
  obtain ⟨hh, h13⟩ := h_near; have hp := h_pos
  have U1 : 0 < 1 / U := by have := U_pos; positivity
  have U2 : 2 / U = 2 * (1 / U) := by ring
  rw [U2, abs_le] at hh
  have x1 : (half_root : ℝ) / U * al ≤ (h + 2 * (1 / U)) * al := mul_le_mul_of_nonneg_right (by linarith [hh.2]) al0
  have x2 : (h - 2 * (1 / U)) * al ≤ (half_root : ℝ) / U * al := mul_le_mul_of_nonneg_right (by linarith [hh.1]) al0
  have x3 : h * al ≤ h := mul_le_of_le_one_right hp.le al1
  have x4 : h * (1 - r - 1 / U) ≤ h * al := mul_le_mul_of_nonneg_left al2 hp.le
  have x5 : 1 / U * al ≤ 1 / U := mul_le_of_le_one_right U1.le al1
  have x8 : h * r ≤ 13 / 10 * r := mul_le_mul_of_nonneg_right h13 r0
  have x9 : h * (1 / U) ≤ 13 / 10 * (1 / U) := mul_le_mul_of_nonneg_right h13 U1.le
  have y1 : (h + 2 * (1 / U)) * al = h * al + 2 * (1 / U * al) := by ring
  have y2 : (h - 2 * (1 / U)) * al = h * al - 2 * (1 / U * al) := by ring
  have y4 : h * (1 - r - 1 / U) = h - h * r - h * (1 / U) := by ring
  rw [abs_le]; constructor <;> linarith
/-- The logarithm of the two numbers u + g and u - g, when u is near h and g near G e. -/
theorem logs_close (e u g r : ℝ) (k : ℕ) (e0 : 0 < e) (r0 : 0 ≤ r) (hk : (e + 1) ^ 2 / 2 ≤ k) (hk2 : k ≤ 85) (small : 14 * r * 3 ^ k ≤ 1 / 10 ^ 18)
    (q1 : |u - h| ≤ 2 * r + 4 * (1 / U)) (q2 : |g - G e| ≤ 12 * r + 2 * (1 / U)) :
    1 / 3 ^ 85 / 2 ≤ u - g ∧ u + g ≤ 4 ∧ |Real.log ((u + g) / (u - g)) - L e| ≤ 1 / 10 ^ 16 := by
  have U1 : 0 < 1 / U := by have := U_pos; positivity
  have hp := h_pos; have h13 := h_near.2; have Gh := G_below e
  set del : ℝ := 14 * r + 6 * (1 / U) with hdel
  have tb := beyond e e0.le k hk
  have ta : 1 / 3 ^ k ≤ h + G e := by
    have : 0 ≤ G e := by { have := G_grows.monotone e0.le; rwa [G_zero] at this }
    linarith
  have t0 : (0 : ℝ) < 1 / 3 ^ k := by positivity
  have del0 : 0 ≤ del := by positivity
  have U6 : 0 ≤ 6 * (1 / U) := by positivity
  have p3 : (0 : ℝ) < 3 ^ k := by positivity
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 3 ^ 85 := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; positivity
  have three : (3 : ℝ) ^ k ≤ c := hc ▸ pow_le_pow_right₀ (by norm_num) hk2
  have dt : del * 3 ^ k ≤ 2 / 10 ^ 18 := by
    have x : 6 * (1 / U) * 3 ^ k ≤ 6 * (1 / U) * c := mul_le_mul_of_nonneg_left three U6
    have y : 6 * (1 / U) * c ≤ 1 / 10 ^ 18 := by rw [hc]; unfold U; norm_num
    rw [hdel, add_mul]; linarith
  have d2 : 2 * del ≤ 1 / 3 ^ k := by
    rw [le_div_iff₀ p3]
    have : (2 : ℝ) * (2 / 10 ^ 18) ≤ 1 := by norm_num
    linarith
  have ratio : 2 * del / (1 / 3 ^ k) ≤ 4 / 10 ^ 18 := by rw [div_div_eq_mul_div, div_one]; linarith
  rw [abs_le] at q1 q2
  obtain ⟨up, ul⟩ := log_close (h + G e) (u + g) del _ t0 ta del0 d2 (by rw [abs_le]; constructor <;> linarith [q1.1, q1.2, q2.1, q2.2])
  obtain ⟨vp, vl⟩ := log_close (h - G e) (u - g) del _ t0 tb del0 d2 (by rw [abs_le]; constructor <;> linarith [q1.1, q1.2, q2.1, q2.2])
  have k85 : 1 / c ≤ 1 / 3 ^ k := one_div_le_one_div_of_le p3 three
  have k1 : (1 : ℝ) / 3 ^ k ≤ 1 := by rw [div_le_one p3]; exact one_le_pow₀ (by norm_num)
  rw [← hc]; refine ⟨by linarith [q1.1, q2.2], by linarith [q1.2, q2.2], ?_⟩
  rw [L_eq, Real.log_div up.ne' vp.ne', Real.log_div (by linarith) (by linarith)]
  have w : (4 : ℝ) / 10 ^ 18 + 4 / 10 ^ 18 ≤ 1 / 10 ^ 16 := by norm_num
  rw [abs_le] at *; constructor <;> linarith [ul.1, ul.2, vl.1, vl.2]
/-- For n terms, when the rest `r` of the sum for e^x is known, and that it is small beside what lies beyond e. -/
theorem edge_with (top low : ℤ) (ht : 0 < top) (hl : 0 < low) (n k : ℕ) (r : ℝ) (h12 : (top : ℝ) / low ≤ 12)
    (hk : ((top : ℝ) / low + 1) ^ 2 / 2 ≤ k) (hk2 : k ≤ 85)
    (hr : (((top : ℝ) / low) ^ 2 / 2) ^ (n + 1) / (n + 1).factorial ≤ r) (small : 14 * r * 3 ^ k ≤ 1 / 10 ^ 18) :
    |(edge_from top low (exp_parts (top * top) (2 * (low * low)) 1 n) (step_parts (top * top) (low * low) 3 n) : ℝ) / W - L ((top : ℝ) / low)| ≤ 2 / 10 ^ 16 := by
  have t' : (0 : ℝ) < top := by exact_mod_cast ht
  have l' : (0 : ℝ) < low := by exact_mod_cast hl
  have hU := U_pos; have hW := W_pos
  have llz : 0 < low * low := mul_pos hl hl
  have A := exp_parts_near (top * top) (2 * (low * low)) (mul_self_nonneg _) (by omega) n 0
  have B := step_parts_near (top * top) (low * low) (mul_self_nonneg _) llz n 0
  have xe : ((top * top : ℤ) : ℝ) / ((2 * (low * low) : ℤ) : ℝ) = ((top : ℝ) / low) ^ 2 / 2 := by push_cast; field_simp
  have ye : ((top * top : ℤ) : ℝ) / ((low * low : ℤ) : ℝ) = ((top : ℝ) / low) ^ 2 := by push_cast; field_simp
  have te : (top : ℝ) = low * ((top : ℝ) / low) := by field_simp
  generalize (top : ℝ) / low = e at *
  have e0 : 0 < e := by by_contra x; have := mul_nonpos_of_nonneg_of_nonpos l'.le (not_lt.1 x); linarith
  simp only [xe, ye, Nat.cast_zero, zero_add, mul_zero] at A B
  have a0 := nest_expo (e ^ 2 / 2) n 0; have b0 := nest_steps e n 0
  have o0 : odd 0 = 1 := by simp [odd]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, zero_add, mul_zero, pow_one, o0] at a0 b0
  change _ = expo (e ^ 2 / 2) n at a0; change _ = steps e n at b0
  have p1 := nest_one (e ^ 2 / 2) (by positivity) (fun j => j + 1) n 0
  have p2 := nest_one (e ^ 2) (by positivity) (fun j => 2 * j + 3) n 0
  rw [a0] at A p1
  generalize exp_parts (top * top) (2 * (low * low)) 1 n = A' at *; generalize step_parts (top * top) (low * low) 3 n = B' at *
  have r0 : 0 ≤ r := le_trans (by positivity) hr
  have bp := bell_pos e
  obtain ⟨⟨al2, al1⟩, g2, g1⟩ := sums_close e A' B' r n e0 h12 hr A _ b0 B
  have U60 : (1 : ℝ) ≤ U := by unfold U; norm_num
  have al0 : 0 ≤ bell e * ((A' : ℝ) / U) := by
    have : (0 : ℝ) ≤ A' := by nlinarith [A.2]
    positivity
  have g0 : 0 ≤ bell e * (e * ((B' : ℝ) / U)) := by
    have : (0 : ℝ) ≤ B' := by nlinarith [B.2]
    positivity
  have q1 := half_close _ r al0 r0 al1 al2
  have U1 : 0 < 1 / U := by positivity
  have q2 : |bell e * (e * ((B' : ℝ) / U)) - G e| ≤ 12 * r + 2 * (1 / U) := by rw [abs_le]; constructor <;> linarith
  obtain ⟨v1, u1, lo⟩ := logs_close e _ _ r k e0 r0 hk hk2 small q1 q2
  have v0 : (0 : ℝ) < 1 / 3 ^ 85 / 2 := by positivity
  -- the two whole numbers of the logarithm
  have F : 0 < (low : ℝ) * U * U / bell e := by positivity
  have Pe : ((half_root * (low * A') + one60 * (top * B') : ℤ) : ℝ) = (low : ℝ) * U * U / bell e * ((half_root : ℝ) / U * (bell e * ((A' : ℝ) / U)) + bell e * (e * ((B' : ℝ) / U))) := by
    push_cast; rw [two_real, te]; field_simp
  have Qe : ((half_root * (low * A') - one60 * (top * B') : ℤ) : ℝ) = (low : ℝ) * U * U / bell e * ((half_root : ℝ) / U * (bell e * ((A' : ℝ) / U)) - bell e * (e * ((B' : ℝ) / U))) := by
    push_cast; rw [two_real, te]; field_simp
  unfold edge_from
  generalize half_root * (low * A') + one60 * (top * B') = P at *; generalize half_root * (low * A') - one60 * (top * B') = Q at *
  generalize (half_root : ℝ) / U * (bell e * ((A' : ℝ) / U)) = u at *; generalize bell e * (e * ((B' : ℝ) / U)) = g at *
  have Pp : 0 < P := by
    have x : (0 : ℝ) < P := by rw [Pe]; exact mul_pos F (by linarith)
    exact_mod_cast x
  have Qp : 0 < Q := by
    have x : (0 : ℝ) < Q := by rw [Qe]; exact mul_pos F (by linarith)
    exact_mod_cast x
  have QP : Q < 2 ^ 161 * P := by
    have x : (Q : ℝ) ≤ P := by rw [Pe, Qe]; exact mul_le_mul_of_nonneg_left (by linarith) F.le
    have : Q ≤ P := by exact_mod_cast x
    omega
  have PQ : P < 2 ^ 161 * Q := by
    have x : (P : ℝ) < 2 ^ 161 * Q := by
      rw [Pe, Qe, mul_left_comm]; refine mul_lt_mul_of_pos_left ?_ F
      have : (4 : ℝ) < 2 ^ 161 * (1 / 3 ^ 85 / 2) := by norm_num
      linarith
    exact_mod_cast x
  have n1 := ln_of_near P Q Pp Qp PQ QP
  rw [Pe, Qe, mul_div_mul_left _ _ F.ne'] at n1
  have n2 : |(ln_of P Q : ℝ) / W - Real.log ((u + g) / (u - g))| ≤ 6425 / W := by
    have : (ln_of P Q : ℝ) / W - Real.log ((u + g) / (u - g)) = ((ln_of P Q : ℝ) - Real.log ((u + g) / (u - g)) * W) / W := by field_simp
    rw [this, abs_div, abs_of_pos hW]; exact div_le_div_of_nonneg_right n1 hW.le
  have w1 : 6425 / W ≤ 1 / 10 ^ 16 := by unfold W; norm_num
  rw [abs_le] at *; constructor <;> linarith [n2.1, n2.2, lo.1, lo.2]
theorem edge_near (top low : ℤ) (ht : 0 < top) (hl : 0 < low) (h12 : top ≤ 12 * low) : |(edge_by_sums top low : ℝ) / W - L ((top : ℝ) / low)| ≤ 2 / 10 ^ 16 := by
  have t' : (0 : ℝ) < top := by exact_mod_cast ht
  have l' : (0 : ℝ) < low := by exact_mod_cast hl
  have e0 : 0 < (top : ℝ) / low := div_pos t' l'
  have ub : ∀ (c : ℝ) (n : ℕ), (top : ℝ) / low ≤ c → (((top : ℝ) / low) ^ 2 / 2) ^ (n + 1) / (n + 1).factorial ≤ (c ^ 2 / 2) ^ (n + 1) / (n + 1).factorial := by
    intro c n hc; gcongr
  have a12 : (top : ℝ) / low ≤ 12 := by rw [div_le_iff₀ l']; exact_mod_cast h12
  unfold edge_by_sums terms
  split_ifs with s1 s2
  · have c : (top : ℝ) / low ≤ 5 := by rw [div_le_iff₀ l']; exact_mod_cast s1
    exact edge_with top low ht hl 90 18 _ a12 (by push_cast; nlinarith) (by norm_num) (ub 5 90 c) (by norm_num [Nat.factorial])
  · have c : (top : ℝ) / low ≤ 17 / 2 := by rw [div_le_iff₀ l']; have : (2 * top : ℝ) ≤ 17 * low := by exact_mod_cast s2
                                            linarith
    exact edge_with top low ht hl 170 46 _ a12 (by push_cast; nlinarith) (by norm_num) (ub (17 / 2) 170 c) (by norm_num [Nat.factorial])
  · exact edge_with top low ht hl 320 85 _ a12 (by push_cast; nlinarith) (by norm_num) (ub 12 320 a12)
      (by rw [show (320 + 1) = 160 + 161 by norm_num, pow_add]; norm_num [Nat.factorial])
end Spei
