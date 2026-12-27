import Gamma
import Spi
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # What the arithmetic of `gamma_spec.ml` says about the real numbers

The first part has the definitions of `gamma_spec.ml` in the same order, over whole numbers. `join.py` runs both on
the same inputs. The second part proves that `valid` gives bounds of `Spi.G`, and with them the side of -1.5. -/

namespace Answer
open Real

/-! ## The arithmetic -/

/-- Fractions are given as whole numbers over this one. -/
def D : ℤ := 10 ^ 60

/-- Bounds of the numbers of a recursion, from the first to the one where it starts. -/
inductive Chain where
  | stop (low high : ℤ)
  | step (low high : ℤ) (next : Chain)

def Chain.low : Chain → ℤ | stop a _ => a | step a _ _ => a
def Chain.high : Chain → ℤ | stop _ b => b | step _ b _ => b

structure Certificate where
  window : ℤ
  halvings : ℤ
  ratio : ℤ × ℤ
  square : ℤ × ℤ
  odd : Chain
  log : ℤ × ℤ
  shape : ℤ × ℤ
  rate : ℤ × ℤ
  below : Chain
  above : Chain

def count (p : ℕ → ℤ) : ℕ → ℤ | 0 => 0 | n + 1 => count p n + if 0 < p n then 1 else 0
def total (p : ℕ → ℤ) : ℕ → ℤ | 0 => 0 | n + 1 => total p n + if 0 < p n then p n else 0
def tops (p : ℕ → ℤ) (s : ℤ) : ℕ → ℤ | 0 => 1 | n + 1 => tops p s n * if 0 < p n then s else 1
def bottoms (p : ℕ → ℤ) (w : ℤ) : ℕ → ℤ | 0 => 1 | n + 1 => bottoms p w n * if 0 < p n then w * p n else 1
def doubled (m : ℤ) : ℕ → ℤ | 0 => m | k + 1 => 2 * doubled m k

def oddOk (q : ℤ × ℤ) (i : ℤ) : Chain → Bool
  | .stop a b => a ≤ 0 && D * D ≤ b * (D - q.2)
  | .step a b next => a * i * D ≤ D * D + i * q.1 * next.low && D * D + i * q.2 * next.high ≤ b * i * D && oddOk q (i + 2) next

def logOk (n m : ℤ) (c : Certificate) : Bool :=
  let m := doubled m c.halvings.toNat; let k := c.halvings
  0 ≤ k && m ≤ n && 0 ≤ c.ratio.1 && c.ratio.1 * (n + m) ≤ D * (n - m) && D * (n - m) ≤ c.ratio.2 * (n + m)
  && 0 ≤ c.square.1 && c.square.1 * D ≤ c.ratio.1 * c.ratio.1 && c.ratio.2 * c.ratio.2 ≤ c.square.2 * D && c.square.2 < D
  && oddOk c.square 1 c.odd
  && 10 ^ 10 * D * c.log.1 ≤ k * 6931471803 * D * D + 2 * 10 ^ 10 * c.ratio.1 * c.odd.low
  && k * 6931471808 * D * D + 2 * 10 ^ 10 * c.ratio.2 * c.odd.high ≤ 10 ^ 10 * D * c.log.2

def shapeOk (w : ℤ) (l a : ℤ × ℤ) : Bool :=
  0 < a.1 && 0 < a.2 && 12 * l.2 * a.1 * a.1 ≤ w * (6 * a.1 + D) * D * D && w * (6 * a.2 + D) * D * D ≤ 12 * l.1 * a.2 * a.2

def rateOk (w s x : ℤ) (a y : ℤ × ℤ) : Bool := 0 ≤ y.1 && y.1 * s ≤ a.1 * x * w && a.2 * x * w ≤ y.2 * s

def belowOk (a y : ℤ × ℤ) (i : ℤ) : Chain → Bool
  | .stop l h => l ≤ 0 && y.2 < a.1 + i * D && D * D ≤ h * (a.1 + i * D - y.2)
  | .step l h next => l * (a.2 + i * D) ≤ D * D + y.1 * next.low && D * D + y.2 * next.high ≤ h * (a.1 + i * D)
      && belowOk a y (i + 1) next

def lowEnd (a y : ℤ × ℤ) (i : ℤ) (c : Chain) : ℤ :=
  let k := (i + 1) * D - a.2; y.1 * D + k * if 0 ≤ k then c.low else c.high
def highEnd (a y : ℤ × ℤ) (i : ℤ) (c : Chain) : ℤ :=
  let k := (i + 1) * D - a.1; y.2 * D + k * if 0 ≤ k then c.high else c.low

def aboveOk (a y : ℤ × ℤ) (i : ℤ) : Chain → Bool
  | .stop l h => l ≤ 0 && D ≤ h
  | .step l h next =>
      let f := lowEnd a y (i + 1) next; let g := highEnd a y (i + 1) next
      (l ≤ 0 || 0 < f && l * (f + (i + 1) * D * D) ≤ D * f) && D * g ≤ h * (g + (i + 1) * D * D) && aboveOk a y (i + 1) next

def endOk (c : Certificate) (low high : ℤ) : Bool :=
  let f := lowEnd c.shape c.rate 0 c.above; let g := highEnd c.shape c.rate 0 c.above; let s := c.below.low; let t := c.below.high
  (low ≤ 0 || 0 < f && 0 ≤ s && low * (D * D * D + s * f) ≤ 10 ^ 9 * s * f) && 10 ^ 9 * t * g ≤ high * (D * D * D + t * g)

def windowOk (x v low high : ℤ) : Bool := v = x || x < v && low ≤ 0 || v < x && 10 ^ 9 ≤ high

def valid (p : ℕ → ℤ) (n : ℕ) (x : ℤ) (c : Certificate) (low high : ℤ) : Bool :=
  let w := count p n; let s := total p n
  0 < w && 0 < c.window && windowOk x c.window low high && logOk (tops p s n) (bottoms p w n) c && shapeOk w c.log c.shape && rateOk w s c.window c.shape c.rate
  && belowOk c.shape c.rate 0 c.below && aboveOk c.shape c.rate 0 c.above && endOk c low high

/-- What the program promises. When it cannot decide it gives 0 and 1, which are always right. -/
def bounded (p : ℕ → ℤ) (n : ℕ) (x : ℤ) (c : Certificate) (low high : ℤ) : Bool :=
  0 ≤ low && low ≤ high && high ≤ 10 ^ 9 && (low = 0 && high = 10 ^ 9 || valid p n x c low high)

/-! ## The logarithm -/

/-- The number that `v` stands for. -/
noncomputable def F (v : ℤ) : ℝ := v / D

lemma D_pos : (0 : ℝ) < D := by norm_num [D]

lemma F_eq (v : ℤ) : (v : ℝ) = F v * D := by have := D_pos; unfold F; field_simp
lemma F_nonneg {v : ℤ} : 0 ≤ v ↔ 0 ≤ F v := by
  rw [F, le_div_iff₀ D_pos, zero_mul]; exact_mod_cast Iff.rfl
lemma F_pos {v : ℤ} : 0 < v ↔ 0 < F v := by
  rw [F, lt_div_iff₀ D_pos, zero_mul]; exact_mod_cast Iff.rfl
lemma F_nonpos {v : ℤ} : v ≤ 0 ↔ F v ≤ 0 := by
  rw [F, div_le_iff₀ D_pos, zero_mul]; exact_mod_cast Iff.rfl

def Chain.length : Chain → ℕ | stop _ _ => 0 | step _ _ next => next.length + 1

lemma odd_right {q : ℝ} (s : ℤ × ℤ) (h0 : 0 ≤ s.1) (h1 : s.2 < D) (l : F s.1 ≤ q) (u : q ≤ F s.2) (c : Chain) (i : ℤ) (hi : 0 < i)
    (h : oddOk s i c) :
    F c.low ≤ ∑ j ∈ Finset.range c.length, q ^ j / (i + 2 * j)
    ∧ ∑ j ∈ Finset.range c.length, q ^ j / (i + 2 * j) + q ^ c.length / (1 - q) ≤ F c.high := by
  have d := D_pos
  have h0 := F_nonneg.mp h0
  have h1 : (s.2:ℝ) < D := by exact_mod_cast h1
  rw [F_eq s.2] at h1
  have q0 : 0 ≤ q := h0.trans l
  have q1 : 0 < 1 - F s.2 := by by_contra k; nlinarith
  have q2 : 0 < 1 - q := by linarith
  induction c generalizing i with
  | stop a b =>
    simp only [oddOk, Bool.and_eq_true, decide_eq_true_eq] at h
    have b0 : (D * D : ℝ) ≤ b * (D - s.2) := by exact_mod_cast h.2
    rw [F_eq b, F_eq s.2] at b0
    have b1 : 1 ≤ F b * (1 - F s.2) := le_of_mul_le_mul_right (by linarith) (mul_pos d d)
    have bp : 0 < F b := pos_of_mul_pos_left (one_pos.trans_le b1) q1.le
    simp only [Chain.length, Chain.low, Chain.high, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero]
    refine ⟨F_nonpos.mp h.1, ?_⟩
    rw [div_le_iff₀ q2]
    nlinarith
  | step a b next ih =>
    simp only [oddOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨la, hb⟩, r⟩ := h
    have k := ih (i + 2) (by omega) r
    have i0 : (0:ℝ) < i := by exact_mod_cast hi
    have la : (a * i * D : ℝ) ≤ D * D + i * s.1 * next.low := by exact_mod_cast la
    have hb : (D * D + i * s.2 * next.high : ℝ) ≤ b * i * D := by exact_mod_cast hb
    rw [F_eq a, F_eq s.1, F_eq next.low] at la
    rw [F_eq b, F_eq s.2, F_eq next.high] at hb
    have la : F a * i ≤ 1 + i * (F s.1 * F next.low) := le_of_mul_le_mul_right (by linarith) (mul_pos d d)
    have hb : 1 + i * (F s.2 * F next.high) ≤ F b * i := le_of_mul_le_mul_right (by linarith) (mul_pos d d)
    have e : ∑ j ∈ Finset.range (next.length + 1), q ^ j / (i + 2 * j)
        = 1 / i + q * ∑ j ∈ Finset.range next.length, q ^ j / (((i + 2 : ℤ) : ℝ) + 2 * j) := by
      rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]; congr 1
      · simp
      · refine Finset.sum_congr rfl fun j _ => ?_
        push_cast; rw [pow_succ]; ring
    simp only [Chain.length, Chain.low, Chain.high]
    rw [e, pow_succ]
    have t0 : 0 ≤ ∑ j ∈ Finset.range next.length, q ^ j / (((i + 2 : ℤ) : ℝ) + 2 * j) :=
      Finset.sum_nonneg fun j _ => by push_cast; positivity
    generalize (∑ j ∈ Finset.range next.length, q ^ j / (((i + 2 : ℤ) : ℝ) + 2 * j)) = t at k t0 ⊢
    have g0 : 0 ≤ q ^ next.length / (1 - q) := by positivity
    constructor
    · have m := (mul_le_mul_of_nonneg_left k.1 h0).trans (mul_le_mul_of_nonneg_right l t0)
      rw [← mul_le_mul_iff_left₀ i0, add_mul, one_div_mul_cancel i0.ne']
      nlinarith
    · rw [show 1 / (i:ℝ) + q * t + q ^ next.length * q / (1 - q) = 1 / i + q * (t + q ^ next.length / (1 - q)) by ring]
      have m := (mul_le_mul_of_nonneg_right u (by linarith)).trans (mul_le_mul_of_nonneg_left k.2 (q0.trans u))
      rw [← mul_le_mul_iff_left₀ i0, add_mul, one_div_mul_cancel i0.ne']
      nlinarith

lemma doubled_eq (m : ℤ) (k : ℕ) : doubled m k = 2 ^ k * m := by
  induction k with
  | zero => simp [doubled]
  | succ k h => rw [doubled, h, pow_succ]; ring

theorem log_right {n m : ℤ} (hn : 0 < n) (hm : 0 < m) (c : Certificate) (h : logOk n m c) :
    F c.log.1 ≤ log n - log m ∧ log n - log m ≤ F c.log.2 := by
  simp only [logOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨k0, le⟩, x0⟩, xl⟩, xh⟩, q0⟩, ql⟩, qh⟩, q1⟩, o⟩, l⟩, u⟩ := h
  have d := D_pos
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  have ck : ((c.halvings.toNat : ℝ)) = c.halvings := by exact_mod_cast Int.toNat_of_nonneg k0
  have k0 : (0:ℝ) ≤ c.halvings := by exact_mod_cast k0
  have mk : (0:ℝ) < doubled m c.halvings.toNat := by rw [doubled_eq]; push_cast; positivity
  have e : log n - log m = c.halvings * log 2 + log (n / doubled m c.halvings.toNat) := by
    rw [log_div n0.ne' mk.ne', doubled_eq]; push_cast; rw [log_mul (by positivity) m0.ne', log_pow, ck]; ring
  generalize doubled m c.halvings.toNat = m' at *
  set x : ℝ := (n - m') / (n + m') with hx
  have s : (0:ℝ) < n + m' := by positivity
  have le : (m':ℝ) ≤ n := by exact_mod_cast le
  have x1 : x < 1 := by rw [hx, div_lt_one s]; linarith
  have x2 : 0 ≤ x := div_nonneg (by linarith) s.le
  have f : (n:ℝ) / m' = (1 + x) / (1 - x) := by
    have : (n:ℝ) + m' - (n - m') ≠ 0 := by linarith
    rw [hx]; field_simp; ring
  have xl : (c.ratio.1 * (n + m') : ℝ) ≤ D * (n - m') := by exact_mod_cast xl
  have xh : (D * (n - m') : ℝ) ≤ c.ratio.2 * (n + m') := by exact_mod_cast xh
  have xl : F c.ratio.1 ≤ x := by rw [F, hx, div_le_div_iff₀ d s]; linarith
  have xh : x ≤ F c.ratio.2 := by rw [F, hx, div_le_div_iff₀ s d]; linarith
  have x0 := F_nonneg.mp x0
  have ql : (c.square.1 * D : ℝ) ≤ c.ratio.1 * c.ratio.1 := by exact_mod_cast ql
  have qh : (c.ratio.2 * c.ratio.2 : ℝ) ≤ c.square.2 * D := by exact_mod_cast qh
  rw [F_eq c.square.1, F_eq c.ratio.1] at ql
  rw [F_eq c.square.2, F_eq c.ratio.2] at qh
  have ql : F c.square.1 ≤ F c.ratio.1 * F c.ratio.1 := le_of_mul_le_mul_right (by linarith) (mul_pos d d)
  have qh : F c.ratio.2 * F c.ratio.2 ≤ F c.square.2 := le_of_mul_le_mul_right (by linarith) (mul_pos d d)
  have r := odd_right (q := x ^ 2) c.square q0 q1 (by nlinarith) (by nlinarith) c.odd 1 one_pos o
  have b1 := sum_range_le_log_div x2 x1 c.odd.length
  have b2 := log_div_le_sum_range_add x2 x1 c.odd.length
  have g : ∑ i ∈ Finset.range c.odd.length, x ^ (2 * i + 1) / (2 * i + 1)
      = x * ∑ j ∈ Finset.range c.odd.length, (x ^ 2) ^ j / (((1:ℤ):ℝ) + 2 * j) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    push_cast; rw [pow_succ, pow_mul]; ring
  rw [g] at b1 b2
  rw [show x ^ (2 * c.odd.length + 1) / (1 - x ^ 2) = x * ((x ^ 2) ^ c.odd.length / (1 - x ^ 2)) by rw [pow_succ, pow_mul]; ring,
    ← mul_add] at b2
  have t0 : 0 ≤ ∑ j ∈ Finset.range c.odd.length, (x ^ 2) ^ j / (((1:ℤ):ℝ) + 2 * j) :=
    Finset.sum_nonneg fun j _ => by push_cast; positivity
  have m1 := (mul_le_mul_of_nonneg_left r.1 x0).trans (mul_le_mul_of_nonneg_right xl t0)
  have g0 : 0 ≤ (x ^ 2) ^ c.odd.length / (1 - x ^ 2) := div_nonneg (by positivity) (by nlinarith)
  have m2 := (mul_le_mul_of_nonneg_right xh (by linarith)).trans (mul_le_mul_of_nonneg_left r.2 (x2.trans xh))
  have l : (10 ^ 10 * D * c.log.1 : ℝ) ≤ c.halvings * 6931471803 * D * D + 2 * 10 ^ 10 * c.ratio.1 * c.odd.low := by exact_mod_cast l
  have u : (c.halvings * 6931471808 * D * D + 2 * 10 ^ 10 * c.ratio.2 * c.odd.high : ℝ) ≤ 10 ^ 10 * D * c.log.2 := by exact_mod_cast u
  rw [F_eq c.log.1, F_eq c.ratio.1, F_eq c.odd.low] at l
  rw [F_eq c.log.2, F_eq c.ratio.2, F_eq c.odd.high] at u
  have l : F c.log.1 ≤ c.halvings * 0.6931471803 + 2 * (F c.ratio.1 * F c.odd.low) :=
    le_of_mul_le_mul_right (by linarith) (mul_pos d d)
  have u : c.halvings * 0.6931471808 + 2 * (F c.ratio.2 * F c.odd.high) ≤ F c.log.2 :=
    le_of_mul_le_mul_right (by linarith) (mul_pos d d)
  have k1 := mul_le_mul_of_nonneg_left log_two_gt_d9.le k0
  have k2 := mul_le_mul_of_nonneg_left log_two_lt_d9.le k0
  rw [e, f]
  constructor <;> linarith

/-! ## The shape and the rate -/

/-- Thom's shape is where `12 g a^2 = 6 a + 1`. -/
lemma shape_root {g a : ℝ} (hg : 0 < g) (h : a = (1 + √(1 + 4 * g / 3)) / (4 * g)) : 0 < a ∧ 12 * g * a * a = 6 * a + 1 := by
  have s := sq_sqrt (show 0 ≤ 1 + 4 * g / 3 by positivity)
  refine ⟨h ▸ by positivity, ?_⟩
  generalize √(1 + 4 * g / 3) = r at *
  rw [h]; field_simp; linear_combination 12 * s

theorem shape_right {w : ℤ} (hw : 0 < w) {g a : ℝ} (h : a = (1 + √(1 + 4 * g / 3)) / (4 * g)) (l b : ℤ × ℤ)
    (hl : F l.1 ≤ w * g) (hu : w * g ≤ F l.2) (ok : shapeOk w l b) : 0 < g ∧ 0 < F b.1 ∧ F b.1 ≤ a ∧ a ≤ F b.2 := by
  simp only [shapeOk, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨p1, p2⟩, k1⟩, k2⟩ := ok
  have d := D_pos
  have w0 : (0:ℝ) < w := by exact_mod_cast hw
  have p1 := F_pos.mp p1
  have p2 := F_pos.mp p2
  have k1 : (12 * l.2 * b.1 * b.1 : ℝ) ≤ w * (6 * b.1 + D) * D * D := by exact_mod_cast k1
  have k2 : (w * (6 * b.2 + D) * D * D : ℝ) ≤ 12 * l.1 * b.2 * b.2 := by exact_mod_cast k2
  rw [F_eq l.2, F_eq b.1] at k1
  rw [F_eq l.1, F_eq b.2] at k2
  have k1 : 12 * F l.2 * F b.1 * F b.1 ≤ w * (6 * F b.1 + 1) := le_of_mul_le_mul_right (by linarith) (mul_pos (mul_pos d d) d)
  have k2 : w * (6 * F b.2 + 1) ≤ 12 * F l.1 * F b.2 * F b.2 := le_of_mul_le_mul_right (by linarith) (mul_pos (mul_pos d d) d)
  have k1 : 12 * g * F b.1 * F b.1 ≤ 6 * F b.1 + 1 := by
    refine le_of_mul_le_mul_left (a := (w:ℝ)) ?_ w0
    linarith [mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ 12 * (F b.1 * F b.1))]
  have k2 : 6 * F b.2 + 1 ≤ 12 * g * F b.2 * F b.2 := by
    refine le_of_mul_le_mul_left (a := (w:ℝ)) ?_ w0
    linarith [mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ 12 * (F b.2 * F b.2))]
  have g0 : 0 < g := by
    by_contra k
    have : g * (F b.2 * F b.2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp k) (by positivity)
    linarith
  obtain ⟨a0, r⟩ := shape_root g0 h
  -- 12 g - 6 / v - 1 / v^2 rises with v
  have rises : ∀ v z : ℝ, 0 < v → v < z → 12 * g * z * z ≤ 6 * z + 1 → 12 * g * v * v < 6 * v + 1 := by
    intro v z v0 vz hz
    have z0 := v0.trans vz
    refine lt_of_mul_lt_mul_right (a := z * z) ?_ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hz (by positivity : 0 ≤ v * v), mul_pos v0 z0, mul_pos (mul_pos v0 z0) (sub_pos.mpr vz)]
  refine ⟨g0, p1, ?_, ?_⟩
  · by_contra k; exact (rises a _ a0 (not_le.mp k) k1).ne r
  · by_contra k; exact absurd k2 (not_le.mpr (rises _ a p2 (not_le.mp k) r.le))

theorem rate_right {w s x : ℤ} (hw : 0 < w) (hs : 0 < s) (hx : 0 < x) {a : ℝ} (b y : ℤ × ℤ) (hl : F b.1 ≤ a) (hu : a ≤ F b.2)
    (ok : rateOk w s x b y) : 0 ≤ F y.1 ∧ F y.1 ≤ a * x * w / s ∧ a * x * w / s ≤ F y.2 := by
  simp only [rateOk, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨p, k1⟩, k2⟩ := ok
  have d := D_pos
  have w0 : (0:ℝ) < w := by exact_mod_cast hw
  have s0 : (0:ℝ) < s := by exact_mod_cast hs
  have x0 : (0:ℝ) < x := by exact_mod_cast hx
  have k1 : (y.1 * s : ℝ) ≤ b.1 * x * w := by exact_mod_cast k1
  have k2 : (b.2 * x * w : ℝ) ≤ y.2 * s := by exact_mod_cast k2
  rw [F_eq y.1, F_eq b.1] at k1
  rw [F_eq y.2, F_eq b.2] at k2
  have k1 : F y.1 * s ≤ F b.1 * x * w := le_of_mul_le_mul_right (by linarith) d
  have k2 : F b.2 * x * w ≤ F y.2 * s := le_of_mul_le_mul_right (by linarith) d
  refine ⟨F_nonneg.mp p, ?_, ?_⟩
  · rw [le_div_iff₀ s0]; refine k1.trans ?_; gcongr
  · rw [div_le_iff₀ s0]; refine le_trans ?_ k2; gcongr

/-! ## The two recursions -/

section
variable {a y : ℝ} (b r : ℤ × ℤ) (a0 : 0 < F b.1) (al : F b.1 ≤ a) (ah : a ≤ F b.2) (y0 : 0 < y) (r0 : 0 ≤ F r.1)
  (yl : F r.1 ≤ y) (yh : y ≤ F r.2)
include a0 al ah y0 r0 yl yh

theorem below_right (c : Chain) (i : ℕ) (h : belowOk b r i c) : F c.low ≤ Gamma.S y (a + i) ∧ Gamma.S y (a + i) ≤ F c.high := by
  have d := D_pos
  induction c generalizing i with
  | stop l h' =>
    simp only [belowOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨l0, k⟩, m⟩ := h
    have i0 : (0:ℝ) ≤ i := i.cast_nonneg
    have k : (r.2 : ℝ) < b.1 + i * D := by exact_mod_cast k
    have m : (D * D : ℝ) ≤ h' * (b.1 + i * D - r.2) := by exact_mod_cast m
    rw [F_eq r.2, F_eq b.1] at k m
    rw [F_eq h'] at m
    have k : F r.2 < F b.1 + i := lt_of_mul_lt_mul_right (by linarith) d.le
    have m : 1 ≤ F h' * (F b.1 + i - F r.2) := le_of_mul_le_mul_right (by linarith) (mul_pos d d)
    have hp : 0 < F h' := pos_of_mul_pos_left (one_pos.trans_le m) (by linarith)
    refine ⟨(F_nonpos.mp l0).trans (Gamma.S_nonneg _ _), (Gamma.S_start (by linarith) y0.le (by linarith)).trans ?_⟩
    simp only [Chain.high]
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  | step l h' next ih =>
    simp only [belowOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨k, m⟩, o⟩ := h
    have t := ih (i + 1) (by exact_mod_cast o)
    have i0 : (0:ℝ) ≤ i := i.cast_nonneg
    have e := Gamma.S_step y (show 0 < a + i by linarith)
    have s0 := Gamma.S_nonneg y (a + i)
    have s1 := Gamma.S_nonneg y (a + i + 1)
    push_cast at t; rw [← add_assoc] at t
    have k : (l * (b.2 + i * D) : ℝ) ≤ D * D + r.1 * next.low := by exact_mod_cast k
    have m : (D * D + r.2 * next.high : ℝ) ≤ h' * (b.1 + i * D) := by exact_mod_cast m
    rw [F_eq l, F_eq b.2, F_eq r.1, F_eq next.low] at k
    rw [F_eq h', F_eq b.1, F_eq r.2, F_eq next.high] at m
    have k : F l * (F b.2 + i) ≤ 1 + F r.1 * F next.low := le_of_mul_le_mul_right (by linarith) (mul_pos d d)
    have m : 1 + F r.2 * F next.high ≤ F h' * (F b.1 + i) := le_of_mul_le_mul_right (by linarith) (mul_pos d d)
    have k' := (mul_le_mul_of_nonneg_left t.1 r0).trans (mul_le_mul_of_nonneg_right yl s1)
    have m' := (mul_le_mul_of_nonneg_right yh s1).trans (mul_le_mul_of_nonneg_left t.2 (r0.trans (yl.trans yh)))
    simp only [Chain.low, Chain.high]
    constructor
    · by_contra z
      have z := not_le.mp z
      nlinarith [mul_lt_mul_of_pos_right z (show 0 < a + i by linarith), mul_le_mul_of_nonneg_left ah (s0.trans z.le)]
    · by_contra z
      have z := not_le.mp z
      nlinarith [mul_le_mul_of_nonneg_left al s0, mul_lt_mul_of_pos_right z (show 0 < F b.1 + i by linarith)]

omit a0 r0 in
lemma ends_right (c : Chain) (i : ℕ) (h : F c.low ≤ Gamma.u a y i ∧ Gamma.u a y i ≤ F c.high) :
    (lowEnd b r i c : ℝ) ≤ Gamma.d a y i * D * D ∧ Gamma.d a y i * D * D ≤ highEnd b r i c := by
  have d := D_pos
  have u0 := (Gamma.u_range a y0 i).1
  have scale : ∀ s t : ℝ, s ≤ t → s * D * D ≤ t * D * D := fun s t st => by gcongr
  constructor
  · have e : (lowEnd b r i c : ℝ) = (F r.1 + (i + 1 - F b.2) * if (0:ℤ) ≤ (i + 1) * D - b.2 then F c.low else F c.high) * D * D := by
      unfold lowEnd; push_cast; rw [F_eq r.1, F_eq b.2]
      split_ifs <;> [rw [F_eq c.low]; rw [F_eq c.high]] <;> ring
    rw [e]; refine scale _ _ (add_le_add yl ?_)
    have k : (((i + 1) * D - b.2 : ℤ) : ℝ) = (i + 1 - F b.2) * D := by push_cast; rw [F_eq b.2]; ring
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (by linarith : (i:ℝ) + 1 - F b.2 ≤ i + 1 - a) u0)
    split_ifs with z
    · have z : (0:ℝ) ≤ ((i + 1) * D - b.2 : ℤ) := by exact_mod_cast z
      rw [k] at z
      exact mul_le_mul_of_nonneg_left h.1 (nonneg_of_mul_nonneg_left z d)
    · have z : (((i + 1) * D - b.2 : ℤ) : ℝ) < 0 := by exact_mod_cast not_le.mp z
      rw [k] at z
      exact mul_le_mul_of_nonpos_left h.2 (by by_contra q; nlinarith)
  · have e : (highEnd b r i c : ℝ) = (F r.2 + (i + 1 - F b.1) * if (0:ℤ) ≤ (i + 1) * D - b.1 then F c.high else F c.low) * D * D := by
      unfold highEnd; push_cast; rw [F_eq r.2, F_eq b.1]
      split_ifs <;> [rw [F_eq c.high]; rw [F_eq c.low]] <;> ring
    rw [e]; refine scale _ _ (add_le_add yh ?_)
    have k : (((i + 1) * D - b.1 : ℤ) : ℝ) = (i + 1 - F b.1) * D := by push_cast; rw [F_eq b.1]; ring
    refine le_trans (mul_le_mul_of_nonneg_right (by linarith : (i:ℝ) + 1 - a ≤ i + 1 - F b.1) u0) ?_
    split_ifs with z
    · have z : (0:ℝ) ≤ ((i + 1) * D - b.1 : ℤ) := by exact_mod_cast z
      rw [k] at z
      exact mul_le_mul_of_nonneg_left h.2 (nonneg_of_mul_nonneg_left z d)
    · have z : (((i + 1) * D - b.1 : ℤ) : ℝ) < 0 := by exact_mod_cast not_le.mp z
      rw [k] at z
      exact mul_le_mul_of_nonpos_left h.1 (by by_contra q; nlinarith)

omit a0 r0 in
theorem above_right (c : Chain) (i : ℕ) (h : aboveOk b r i c) : F c.low ≤ Gamma.u a y i ∧ Gamma.u a y i ≤ F c.high := by
  have d := D_pos
  induction c generalizing i with
  | stop l h' =>
    simp only [aboveOk, Bool.and_eq_true, decide_eq_true_eq] at h
    have m : (D:ℝ) ≤ h' := by exact_mod_cast h.2
    rw [F_eq h'] at m
    have r := Gamma.u_range a y0 i
    exact ⟨(F_nonpos.mp h.1).trans r.1, r.2.trans (by simp only [Chain.high]; nlinarith)⟩
  | step l h' next ih =>
    simp only [aboveOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨k, m⟩, o⟩ := h
    have t := ends_right b r al ah y0 yl yh next (i + 1) (ih (i + 1) (by exact_mod_cast o))
    have e := Gamma.u_step a y0 i
    have q := Gamma.d_pos a y0 (i + 1)
    have i0 : (0:ℝ) < (i:ℝ) + 1 := by positivity
    push_cast at t
    generalize Gamma.d a y (i + 1) = δ at *
    generalize lowEnd b r (i + 1) next = f at *
    generalize highEnd b r (i + 1) next = g at *
    simp only [Chain.low, Chain.high]
    rw [e]
    constructor
    · rcases k with k | ⟨f0, k⟩
      · exact (F_nonpos.mp k).trans (by positivity)
      · have f0 : (0:ℝ) < f := by exact_mod_cast f0
        have k : (l * (f + (i + 1) * D * D) : ℝ) ≤ D * f := by exact_mod_cast k
        rw [F_eq l] at k
        have k : F l * (f + (i + 1) * D * D) ≤ f := le_of_mul_le_mul_right (by linarith) d
        have : F l ≤ f / (f + (i + 1) * D * D) := (le_div_iff₀ (by positivity)).mpr k
        refine this.trans ?_
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_right t.1 i0.le]
    · have g0 : (0:ℝ) < g := lt_of_lt_of_le (by positivity) t.2
      have m : (D * g : ℝ) ≤ h' * (g + (i + 1) * D * D) := by exact_mod_cast m
      rw [F_eq h'] at m
      have m : g ≤ F h' * (g + (i + 1) * D * D) := le_of_mul_le_mul_right (by linarith) d
      refine le_trans ?_ ((div_le_iff₀ (by positivity)).mpr m)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right t.2 i0.le]

theorem end_right (c : Certificate) (ha : c.shape = b) (hy : c.rate = r) (h1 : belowOk b r 0 c.below) (h2 : aboveOk b r 0 c.above)
    (low high : ℤ) (h : endOk c low high) :
    (low:ℝ) / 10 ^ 9 ≤ Gamma.S y a * Gamma.d a y 0 / (1 + Gamma.S y a * Gamma.d a y 0)
    ∧ Gamma.S y a * Gamma.d a y 0 / (1 + Gamma.S y a * Gamma.d a y 0) ≤ (high:ℝ) / 10 ^ 9 := by
  have d := D_pos
  have s := below_right b r a0 al ah y0 r0 yl yh c.below 0 (by exact_mod_cast h1)
  have t := ends_right b r al ah y0 yl yh c.above 0 (above_right b r al ah y0 yl yh c.above 0 (by exact_mod_cast h2))
  simp only [endOk, ha, hy, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨k, m⟩ := h
  have s0 := Gamma.S_nonneg y a
  have q := Gamma.d_pos a y0 0
  simp only [Nat.cast_zero, add_zero] at s t
  generalize Gamma.S y a = σ at *
  generalize Gamma.d a y 0 = δ at *
  generalize lowEnd b r 0 c.above = f at *
  generalize highEnd b r 0 c.above = g at *
  have z : 0 ≤ σ * δ := by positivity
  constructor
  · rcases k with k | ⟨⟨f0, l0⟩, k⟩
    · have : (low:ℝ) ≤ 0 := by exact_mod_cast k
      exact (div_nonpos_of_nonpos_of_nonneg this (by positivity)).trans (by positivity)
    · have f0 : (0:ℝ) < f := by exact_mod_cast f0
      have l0 := F_nonneg.mp l0
      have k : (low * (D * D * D + c.below.low * f) : ℝ) ≤ 10 ^ 9 * c.below.low * f := by exact_mod_cast k
      rw [F_eq c.below.low] at k
      have k : low * (D * D + F c.below.low * f) ≤ 10 ^ 9 * (F c.below.low * f) := le_of_mul_le_mul_right (by linarith) d
      have p : F c.below.low * f ≤ σ * δ * (D * D) := by
        refine (mul_le_mul s.1 t.1 f0.le s0).trans (le_of_eq (by ring))
      have p0 : 0 ≤ F c.below.low * f := by positivity
      generalize F c.below.low * f = v at *
      have : (low:ℝ) / 10 ^ 9 ≤ v / (D * D + v) := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      refine this.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
  · have m : (10 ^ 9 * c.below.high * g : ℝ) ≤ high * (D * D * D + c.below.high * g) := by exact_mod_cast m
    rw [F_eq c.below.high] at m
    have m : 10 ^ 9 * (F c.below.high * g) ≤ high * (D * D + F c.below.high * g) := le_of_mul_le_mul_right (by linarith) d
    have p : σ * δ * (D * D) ≤ F c.below.high * g := by
      refine (le_of_eq (by ring)).trans (mul_le_mul s.2 t.2 (by positivity) (s0.trans s.2))
    generalize F c.below.high * g = v at *
    have v0 : 0 ≤ v := le_trans (by positivity) p
    have : v / (D * D + v) ≤ (high:ℝ) / 10 ^ 9 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    refine le_trans ?_ this
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith

end

/-! ## The past years -/

/-- The past years as `Spi` has them. -/
def years (p : ℕ → ℤ) (n : ℕ) : Fin n → ℝ := fun i => (p i : ℝ)

lemma sum_wet (p : ℕ → ℤ) (n : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Spi.wet (years p n), f (years p n i) = ∑ i ∈ Finset.range n, if 0 < p i then f (p i) else 0 := by
  rw [Spi.wet, Finset.sum_filter, ← Fin.sum_univ_eq_sum_range (fun i => if 0 < p i then f (p i) else 0)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [years]

lemma count_right (p : ℕ → ℤ) (n : ℕ) : ((Spi.wet (years p n)).card : ℝ) = count p n := by
  have h := sum_wet p n fun _ => 1
  rw [Finset.sum_const, nsmul_one] at h; rw [h]; clear h
  induction n with
  | zero => simp [count]
  | succ n ih => rw [Finset.sum_range_succ, ih, count]; split_ifs <;> simp

lemma total_right (p : ℕ → ℤ) (n : ℕ) : ∑ i ∈ Spi.wet (years p n), years p n i = total p n := by
  have h := sum_wet p n id
  simp only [id] at h; rw [h]; clear h
  induction n with
  | zero => simp [total]
  | succ n ih => rw [Finset.sum_range_succ, ih, total]; split_ifs <;> simp

lemma tops_pos (p : ℕ → ℤ) {s : ℤ} (hs : 0 < s) (n : ℕ) : 0 < tops p s n := by
  induction n with
  | zero => simp [tops]
  | succ n ih => rw [tops]; split_ifs <;> positivity

lemma bottoms_pos (p : ℕ → ℤ) {w : ℤ} (hw : 0 < w) (n : ℕ) : 0 < bottoms p w n := by
  induction n with
  | zero => simp [bottoms]
  | succ n ih => rw [bottoms]; split_ifs <;> positivity

lemma logs_right (p : ℕ → ℤ) {s w : ℤ} (hs : 0 < s) (hw : 0 < w) (n : ℕ) :
    log (tops p s n) - log (bottoms p w n) = count p n * (log s - log w) - ∑ i ∈ Finset.range n, if 0 < p i then log (p i) else 0 := by
  have w0 : (w:ℝ) ≠ 0 := by exact_mod_cast hw.ne'
  have s0 : (s:ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  induction n with
  | zero => simp [tops, bottoms, count]
  | succ n ih =>
    have t : (tops p s n : ℝ) ≠ 0 := by exact_mod_cast (tops_pos p hs n).ne'
    have b : (bottoms p w n : ℝ) ≠ 0 := by exact_mod_cast (bottoms_pos p hw n).ne'
    rw [Finset.sum_range_succ, tops, bottoms, count]
    split_ifs with h
    · have q : (p n : ℝ) ≠ 0 := by exact_mod_cast h.ne'
      push_cast; rw [log_mul t s0, log_mul b (mul_ne_zero w0 q), log_mul w0 q]; linear_combination ih
    · simp only [mul_one, add_zero]; exact ih

/-! ## What is proved -/

/-- A certificate that passes gives bounds of `G`, in billionths. -/
theorem valid_is_right (p : ℕ → ℤ) (n : ℕ) (z : ℤ) (c : Certificate) (low high : ℤ) (h : valid p n z c low high) :
    (low:ℝ) / 10 ^ 9 ≤ Spi.G (years p n) z ∧ Spi.G (years p n) z ≤ (high:ℝ) / 10 ^ 9 := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨w0, x0⟩, hz⟩, hl⟩, hs⟩, hr⟩, hb⟩, ha⟩, he⟩ := h
  suffices k : (low:ℝ) / 10 ^ 9 ≤ Spi.G (years p n) c.window ∧ Spi.G (years p n) c.window ≤ (high:ℝ) / 10 ^ 9 by
    simp only [windowOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hz
    have g := Spi.G_range (years p n) z
    rcases hz with (e | ⟨v, l⟩) | ⟨v, l⟩
    · rwa [← e]
    · have l : (low:ℝ) ≤ 0 := by exact_mod_cast l
      exact ⟨(div_nonpos_of_nonpos_of_nonneg l (by norm_num)).trans g.1,
        (ProbabilityTheory.monotone_cdf _ (by exact_mod_cast v.le)).trans k.2⟩
    · have l : (10 ^ 9 : ℝ) ≤ high := by exact_mod_cast l
      exact ⟨k.1.trans (ProbabilityTheory.monotone_cdf _ (by exact_mod_cast v.le)), g.2.trans ((one_le_div (by norm_num)).mpr l)⟩
  generalize c.window = x at *
  have w0' : (0:ℝ) < count p n := by exact_mod_cast w0
  have x0' : (0:ℝ) < x := by exact_mod_cast x0
  have card := count_right p n
  have hc : 0 < (Spi.wet (years p n)).card := by exact_mod_cast card ▸ w0'
  have mean0 := Spi.mean_pos (years p n) hc
  have mean : Spi.mean (years p n) = total p n / count p n := by rw [Spi.mean, total_right, card]
  have t0' : (0:ℝ) < total p n := by rw [mean] at mean0; exact (div_pos_iff_of_pos_right w0').mp mean0
  have t0 : 0 < total p n := by exact_mod_cast t0'
  have gap : count p n * Spi.gap (years p n) = log (tops p (total p n) n) - log (bottoms p (count p n) n) := by
    rw [logs_right p t0 w0, Spi.gap, sum_wet p n log, mean, card, log_div t0'.ne' w0'.ne']; field_simp
  have l := log_right (tops_pos p t0 n) (bottoms_pos p w0 n) c hl
  rw [← gap] at l
  obtain ⟨g0, b0, b1, b2⟩ := shape_right w0 (a := Spi.shape (years p n)) rfl c.log c.shape l.1 l.2 hs
  have s0 := Spi.shape_pos (years p n) g0
  obtain ⟨r0, r1, r2⟩ := rate_right w0 t0 x0 c.shape c.rate b1 b2 hr
  have y0 : 0 < Spi.shape (years p n) * x * count p n / total p n := by positivity
  have e := end_right c.shape c.rate b0 b1 b2 y0 r0 r1 r2 c rfl rfl hb ha low high he
  rw [← Gamma.cdf_eq s0 y0, ← Spi.gamma_scaled s0 y0 x0' 1, mul_one] at e
  have k : Spi.shape (years p n) * x * count p n / total p n / x = 1 / Spi.scale (years p n) := by
    rw [Spi.scale, mean]; field_simp
  rwa [k] at e

theorem bounded_is_right (p : ℕ → ℤ) (n : ℕ) (x : ℤ) (c : Certificate) (low high : ℤ) (h : bounded p n x c low high) :
    (low:ℝ) / 10 ^ 9 ≤ Spi.G (years p n) x ∧ Spi.G (years p n) x ≤ (high:ℝ) / 10 ^ 9 := by
  simp only [bounded, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h.2 with ⟨a, b⟩ | v
  · have := Spi.G_range (years p n) x
    rw [a, b]; norm_num; exact this
  · exact valid_is_right p n x c low high v

/-! The two verdicts of `indices_spec.ml`, for a window with rain. There `dry` and `w` count the years without and
with rain. For a window without rain `Spi.H_zero` needs no bounds. -/

theorem low_verdict (p : ℕ → ℤ) (n dry w low high : ℕ) (x : ℤ) (c : Certificate) (h : bounded p n x c low high)
    (x0 : 0 < x) (n0 : 0 < n) (hw : (w:ℤ) = count p n) (hd : dry + w = n) (s : ℝ) (i : Spi.IsSpi (years p n) x s)
    (v : 10 ^ 9 * dry + high * w < 66807201 * n) : s < -3 / 2 := by
  have k : w = (Spi.wet (years p n)).card := by
    have : (w:ℝ) = count p n := by exact_mod_cast hw
    rw [← count_right] at this; exact_mod_cast this
  refine Spi.low_is_right (years p n) n0 x s i dry w high k hd ?_ v
  rw [if_pos (by exact_mod_cast x0)]
  simpa using (bounded_is_right p n x c low high h).2

theorem not_low_verdict (p : ℕ → ℤ) (n dry w low high : ℕ) (x : ℤ) (c : Certificate) (h : bounded p n x c low high)
    (x0 : 0 < x) (n0 : 0 < n) (hw : (w:ℤ) = count p n) (hd : dry + w = n) (s : ℝ) (i : Spi.IsSpi (years p n) x s)
    (v : 66807202 * n ≤ 10 ^ 9 * dry + low * w) : -3 / 2 ≤ s := by
  have k : w = (Spi.wet (years p n)).card := by
    have : (w:ℝ) = count p n := by exact_mod_cast hw
    rw [← count_right] at this; exact_mod_cast this
  refine Spi.not_low_is_right (years p n) n0 x s i dry w low k hd ?_ v
  rw [if_pos (by exact_mod_cast x0)]
  simpa using (bounded_is_right p n x c low high h).1

end Answer
#print axioms Answer.bounded_is_right
#print axioms Answer.low_verdict
#print axioms Answer.not_low_verdict
