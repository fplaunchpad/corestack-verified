import Series

/-! ln G as it is worked out, and how far it is from ln G. -/
namespace Rain
open Real Set MeasureTheory ProbabilityTheory
open Spei (U W)
open Spei.Vox (one36 one60 series ln_long ln_up ln_of far_top far_low many_terms exponent_for ln_gamma)

lemma log_far {t : ℝ} (h : 1 / 2 ^ 110 ≤ t) (h1 : t ≤ 1) : |log t| ≤ 110 := by
  have t0 : 0 < t := lt_of_lt_of_le (by positivity) h
  have a := log_le_log (by positivity) h
  rw [one_div, log_inv, log_pow] at a
  have b := log_two_lt_d9
  rw [abs_of_nonpos (log_nonpos t0.le h1)]; push_cast at a; linarith

lemma not_far {x y : ℤ} (y0 : 0 < y) (h : x ≤ 10 ^ 40 * y) : x < 2 ^ 161 * y :=
  h.trans_lt (mul_lt_mul_of_pos_right (by norm_num) y0)

theorem ln_gamma_near (p q a : ℤ) (s : ℝ) (hp : 0 < p) (hq : 0 < q) (p27 : p ≤ 10 ^ 27) (q27 : q ≤ 10 ^ 27) (ha : 1 / 30 ≤ (a : ℝ) / W) (h1 : (a : ℝ) / W ≤ s)
    (h2 : s ≤ (a : ℝ) / W * (1 + 1 / 10 ^ 24)) (h3 : s ≤ 10100) :
    0 < P s ((p : ℝ) / q * s) ∧ |(ln_gamma p q a : ℝ) / W - log (P s ((p : ℝ) / q * s))| ≤ 6 / 10 ^ 15 := by
  have hW := Spei.W_pos
  have q' : (0:ℝ) < q := by exact_mod_cast hq
  have p' : (0:ℝ) < p := by exact_mod_cast hp
  have al0 : 0 < (a : ℝ) / W := by linarith
  have a' : (0:ℝ) < a := by have := mul_pos al0 hW; rwa [div_mul_cancel₀ _ hW.ne'] at this
  have a0 : 0 < a := by exact_mod_cast a'
  have s0 : 0 < s := by linarith
  have a30 : one36 ≤ 30 * a := by
    have : (one36 : ℝ) ≤ ((30 * a : ℤ) : ℝ) := by rw [W_one]; push_cast; rw [div_le_div_iff₀ (by norm_num) hW] at ha; linarith
    exact_mod_cast this
  have o := one36_pos
  have fl0 : 0 < far_low a := by unfold far_low; omega
  have ft0 : 0 < far_top a := by unfold far_top; omega
  have fl' : (0:ℝ) < far_low a := by exact_mod_cast fl0
  have ft' : (0:ℝ) < far_top a := by exact_mod_cast ft0
  have ftl : far_top a ≤ 1982 * far_low a := by unfold far_top far_low; omega
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (far_top a : ℝ) / far_low a := ⟨_, rfl⟩
  have hw' : w = 7 / 5 + 66 / ((a : ℝ) / W) := by rw [hw]; unfold far_top far_low; push_cast; rw [W_one]; field_simp; ring
  have w0 : 0 < w := by rw [hw]; positivity
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (p : ℝ) / q := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; positivity
  have wal : w * ((a : ℝ) / W) = 7 / 5 * ((a : ℝ) / W) + 66 := by rw [hw', add_mul, div_mul_cancel₀ _ al0.ne']
  have w1 : w ≤ 1982 := by rw [hw, div_le_iff₀ fl']; exact_mod_cast ftl
  rw [← hr]; unfold ln_gamma
  split_ifs with c
  · have rw' : w ≤ r := by rw [hw, hr, div_le_div_iff₀ fl' q']; have : ((q * far_top a : ℤ) : ℝ) ≤ ((p * far_low a : ℤ) : ℝ) := by exact_mod_cast c
                           push_cast at this; linarith
    have far : 7 / 5 * s + 66 ≤ r * s := by
      have k : 66 ≤ 66 / ((a : ℝ) / W) * s := by rw [div_mul_eq_mul_div, le_div_iff₀ al0]; linarith
      have k2 := mul_le_mul_of_nonneg_right rw' s0.le
      rw [hw', add_mul] at k2; linarith
    obtain ⟨x, y, z⟩ := ln_far s0 far
    refine ⟨x, ?_⟩; rw [Int.cast_zero, zero_div, abs_le]; constructor <;> linarith
  · have c' : p * far_low a < q * far_top a := not_le.mp c
    have rw' : r < w := by rw [hw, hr, div_lt_div_iff₀ q' fl']; have : ((p * far_low a : ℤ) : ℝ) < ((q * far_top a : ℤ) : ℝ) := by exact_mod_cast c'
                           push_cast at this; linarith
    have big1 : (p : ℝ) / q * ((a : ℝ) / W) ≤ 15000 := by rw [← hr]; have := mul_le_mul_of_nonneg_right rw'.le al0.le; linarith
    have big2 : (far_top a : ℝ) / far_low a * ((a : ℝ) / W) ≤ 15000 := by rw [← hw]; linarith
    obtain ⟨n, n1, n2, n3⟩ := terms_enough p q a hp.le hq a0 big1
    obtain ⟨m, m1, m2, m3⟩ := terms_enough (far_top a) (far_low a) a ft0.le fl0 a0 big2
    have rwq : r / w = ((p * far_low a : ℤ) : ℝ) / ((q * far_top a : ℤ) : ℝ) := by rw [hr, hw]; push_cast; field_simp
    have low : 1 / 2 ^ 110 ≤ r / w := by
      rw [div_le_div_iff₀ (by positivity) w0, one_mul]
      have r1 : 1 / 10 ^ 27 ≤ r := by rw [hr, div_le_div_iff₀ (by positivity) q']; have : (q : ℝ) ≤ 10 ^ 27 := by exact_mod_cast q27
                                      have : (1:ℝ) ≤ p := by exact_mod_cast hp
                                      nlinarith
      calc w ≤ 1982 := w1
        _ ≤ 1 / 10 ^ 27 * 2 ^ 110 := by norm_num
        _ ≤ _ := by gcongr
    have lb := log_far low (by rw [div_le_one w0]; exact rw'.le)
    have hl : |log (r / w) + (w - r)| ≤ 3000 := by
      refine (abs_add_le _ _).trans ?_
      have : |w - r| ≤ 1982 := by rw [abs_of_pos (by linarith)]; linarith
      linarith
    have main := ln_near (n := n) (m := m) ha h1 h2 h3 r0 hw' hl (by rw [hr]; exact n3 s h2) (by rw [hw]; exact m3 s h2) n2 m2
    refine ⟨main.1, ?_⟩
    -- the two series
    obtain ⟨sa, sb⟩ := series_near p q a hp.le hq a0 (n + 60) 0
    obtain ⟨sc, sd⟩ := series_near (far_top a) (far_low a) a ft0.le fl0 a0 (m + 60) 0
    simp only [Nat.cast_zero, zero_add] at sa sb sc sd
    rw [← hr] at sa sb; rw [← hw] at sc sd
    have t1 := part_ge al0 (mul_pos r0 al0).le (n + 60) 0
    have t2 := part_ge al0 (mul_pos w0 al0).le (m + 60) 0
    have u1 := part_exp al0 (mul_pos r0 al0).le (n + 60)
    have u2 := part_exp al0 (mul_pos w0 al0).le (m + 60)
    obtain ⟨S0, l1⟩ := ln_rounded t1 sa sb
    obtain ⟨S0', l2⟩ := ln_rounded t2 sc sd
    rw [n1, m1]
    generalize series p q a 1 ((n + 60 : ℕ) : ℤ) = X at *
    generalize series (far_top a) (far_low a) a 1 ((m + 60 : ℕ) : ℤ) = Y at *
    have hU := Spei.U_pos
    -- both sums are below 2^30000 times the other
    have bound : ∀ (t t' : ℝ) (A B : ℤ), t ≤ exp 15000 → 1 ≤ t' → (A : ℝ) ≤ t * U → t' * U ≤ B + t' → A < 2 ^ (30000 + 1) * B := by
      intro t t' A B x1 x2 x3 x4
      have e : exp 15000 ≤ 2 ^ 30000 := by
        have e1 : exp 15000 = (exp 1) ^ 15000 := by rw [← exp_nat_mul]; norm_num
        have e2 : (2:ℝ) ^ 30000 = (2 ^ 2) ^ 15000 := by rw [← pow_mul]
        rw [e1, e2]; exact pow_le_pow_left₀ (exp_pos _).le (by have := exp_one_lt_d9; linarith) _
      have U2 : 3 ≤ U := by unfold U; norm_num
      have b1 : U / 2 < B := by nlinarith [mul_nonneg (sub_nonneg.mpr x2) (show (0:ℝ) ≤ U - 1 by linarith)]
      have : (A : ℝ) < ((2 ^ (30000 + 1) * B : ℤ) : ℝ) := by
        rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, pow_succ]
        have g0 : (0:ℝ) < 2 ^ 30000 := by positivity
        have tg := x1.trans e
        generalize (2:ℝ) ^ 30000 = g at *
        calc (A : ℝ) ≤ g * U := x3.trans (mul_le_mul_of_nonneg_right tg hU.le)
          _ = g * 2 * (U / 2) := by ring
          _ < _ := mul_lt_mul_of_pos_left b1 (by positivity)
      exact_mod_cast this
    have y1 : exp (r * ((a : ℝ) / W)) ≤ exp 15000 := exp_le_exp.mpr (by rw [hr]; exact big1)
    have y2 : exp (w * ((a : ℝ) / W)) ≤ exp 15000 := exp_le_exp.mpr (by rw [hw]; exact big2)
    have L := ln_long_near X Y (by exact_mod_cast S0) (by exact_mod_cast S0') (bound _ _ X Y (u1.trans y1) t2 sa sd) (bound _ _ Y X (u2.trans y2) t1 sc sb)
    rw [log_div S0.ne' S0'.ne'] at L
    -- the exponent
    have pf : 0 < p * far_low a := by positivity
    have qf : 0 < q * far_top a := by positivity
    have far1 : p * far_low a ≤ 10 ^ 40 * (q * far_top a) := by
      generalize p * far_low a = x at *; generalize q * far_top a = y at *; linarith
    have far2 : q * far_top a ≤ 10 ^ 40 * (p * far_low a) := by
      have x1 : q * far_top a ≤ 10 ^ 27 * (1982 * far_low a) := mul_le_mul q27 ftl ft0.le (by norm_num)
      have x2 : 1 * far_low a ≤ p * far_low a := mul_le_mul_of_nonneg_right (by omega) fl0.le
      generalize p * far_low a = x at *; generalize q * far_top a = y at *; linarith
    have M := ln_of_near' (p * far_low a) (q * far_top a) pf qf (not_far qf far1) (not_far pf far2)
    rw [← rwq] at M
    have dq : 0 < far_low a * q := by positivity
    have D := Spei.div_near ((far_top a * q - p * far_low a) * one36) (far_low a * q) dq
    have de : (((far_top a * q - p * far_low a) * one36 : ℤ) : ℝ) / ((far_low a * q : ℤ) : ℝ) = (w - r) * W := by rw [hw, hr]; push_cast; rw [W_one]; field_simp
    rw [de] at D
    unfold exponent_for
    generalize (far_top a * q - p * far_low a) * one36 / (far_low a * q) = d at *
    generalize ln_of (p * far_low a) (q * far_top a) = v at *
    have F := Spei.div_near (a * (v + d)) one36 o
    generalize a * (v + d) / one36 = f at *
    generalize ln_long X Y = g at *
    have fe : ((a * (v + d) : ℤ) : ℝ) / (one36 : ℝ) = (a : ℝ) / W * ((v : ℝ) / W + d / W) * W := by push_cast; rw [W_one]; field_simp
    rw [fe] at F
    have F' : |(f : ℝ) / W - (a : ℝ) / W * ((v : ℝ) / W + d / W)| ≤ 1 / W := by
      have : (f : ℝ) / W - (a : ℝ) / W * ((v : ℝ) / W + d / W) = (f - (a : ℝ) / W * ((v : ℝ) / W + d / W) * W) / W := by field_simp
      rw [this, abs_div, abs_of_pos hW]; gcongr
    have D' : |(d : ℝ) / W - (w - r)| ≤ 1 / W := by
      have : (d : ℝ) / W - (w - r) = (d - (w - r) * W) / W := by field_simp
      rw [this, abs_div, abs_of_pos hW]; gcongr
    have W1 : 1 / W ≤ 1 / 10 ^ 36 := by unfold W; norm_num
    have E : |(a : ℝ) / W * ((v : ℝ) / W + d / W) - (a : ℝ) / W * (log (r / w) + (w - r))| ≤ 10100 * (66 / 10 ^ 34) := by
      rw [← mul_sub, abs_mul, abs_of_pos al0]
      refine mul_le_mul (h1.trans h3) ?_ (abs_nonneg _) (by norm_num)
      rw [show (v : ℝ) / W + d / W - (log (r / w) + (w - r)) = ((v : ℝ) / W - log (r / w)) + ((d : ℝ) / W - (w - r)) by ring]
      refine (abs_add_le _ _).trans ?_
      linarith [show (65:ℝ) / 10 ^ 34 + 1 / 10 ^ 36 ≤ 66 / 10 ^ 34 by norm_num]
    have N := main.2
    have sum : ((f + g : ℤ) : ℝ) / W = (f : ℝ) / W + g / W := by push_cast; ring
    have c1 : (1:ℝ) / 10 ^ 36 + 10100 * (66 / 10 ^ 34) + 1 / 10 ^ 29 + 1 / 10 ^ 50 + 1 / 10 ^ 50 + 51 / 10 ^ 16 ≤ 6 / 10 ^ 15 := by norm_num
    rw [sum]
    rw [abs_le] at *; constructor <;> linarith [F'.1, F'.2, E.1, E.2, N.1, N.2, L.1, L.2, l1.1, l1.2, l2.1, l2.2]
end Rain
