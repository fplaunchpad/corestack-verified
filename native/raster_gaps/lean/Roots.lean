import Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The sign of a sum of at most four roots, by squares. -/
namespace Gaps

/-- The whole number z has the sign of the real number r. -/
def Same (z : ℤ) (r : ℝ) : Prop := (0 < z ↔ 0 < r) ∧ (z < 0 ↔ r < 0)

theorem same_sign {z : ℤ} {r : ℝ} (h : Same z r) : Same (Vox.sign z) r := by
  unfold Vox.sign; unfold Same at *
  rcases lt_trichotomy z 0 with g | g | g
  · rw [if_neg (by omega), if_pos g]; exact ⟨⟨fun x => by omega, fun x => by have := h.1.2 x; omega⟩, ⟨fun _ => h.2.1 g, fun _ => by omega⟩⟩
  · subst g; simpa using h
  · rw [if_pos g]; exact ⟨⟨fun _ => h.1.1 g, fun _ => by omega⟩, ⟨fun x => by omega, fun x => by have := h.2.2 x; omega⟩⟩

theorem same_cast (z : ℤ) : Same z (z : ℝ) := by unfold Same; constructor <;> norm_cast

/-- x |x| grows with x, so the sign of x |x| + y |y| is that of x + y. -/
theorem odd_squares (x y : ℝ) : (0 < x * |x| + y * |y| ↔ 0 < x + y) ∧ (x * |x| + y * |y| < 0 ↔ x + y < 0) := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy <;> simp only [abs_of_nonneg, abs_of_nonpos, hx, hy] <;> constructor <;> constructor <;> intro h <;> by_contra g <;> push Not at g <;> nlinarith [mul_self_nonneg (x - y), mul_self_nonneg (x + y)]

theorem sign_root (p m : ℤ) (hm : 0 ≤ m) : ((Vox.sign p * (p * p * m) : ℤ) : ℝ) = ((p : ℝ) * Real.sqrt m) * |(p : ℝ) * Real.sqrt m| := by
  have m' : (0 : ℝ) ≤ m := by exact_mod_cast hm
  have s := Real.mul_self_sqrt m'
  have n := Real.sqrt_nonneg (m : ℝ)
  rw [abs_mul, abs_of_nonneg n]; unfold Vox.sign
  rcases lt_trichotomy p 0 with g | g | g
  · have p' : (p : ℝ) < 0 := by exact_mod_cast g
    rw [if_neg (by omega), if_pos g, abs_of_neg p']; push_cast
    linear_combination (-1 * (p : ℝ) * p) * (-s)
  · subst g; simp
  · have p' : (0 : ℝ) < p := by exact_mod_cast g
    rw [if_pos g, abs_of_pos p']; push_cast; linear_combination ((p : ℝ) * p) * (-s)

theorem two (p m q n : ℤ) (hm : 0 ≤ m) (hn : 0 ≤ n) : Same (Vox.sign_two p m q n) (p * Real.sqrt m + q * Real.sqrt n) := by
  unfold Vox.sign_two; apply same_sign
  have h := odd_squares (p * Real.sqrt m) (q * Real.sqrt n)
  rw [← sign_root p m hm, ← sign_root q n hn, ← Int.cast_add] at h
  have c := same_cast (Vox.sign p * (p * p * m) + Vox.sign q * (q * q * n))
  exact ⟨c.1.trans h.1, c.2.trans h.2⟩

theorem joined {s u d : ℤ} {x y : ℝ} (hs : Same s x) (hu : Same u y) (hd : Same d (x ^ 2 - y ^ 2)) : Same (Vox.joined s u d) (x + y) := by
  unfold Vox.joined
  rcases lt_trichotomy s 0 with a | a | a <;> rcases lt_trichotomy u 0 with b | b | b
  · have x' := hs.2.1 a; have y' := hu.2.1 b
    rw [if_pos (by nlinarith)]; exact same_sign ⟨⟨fun g => by omega, fun g => by linarith⟩, ⟨fun _ => by linarith, fun _ => by omega⟩⟩
  · have x' := hs.2.1 a; have y' : y = 0 := le_antisymm (not_lt.1 fun g => by have := hu.1.2 g; omega) (not_lt.1 fun g => by have := hu.2.2 g; omega)
    rw [if_pos (by simp [b])]; exact same_sign ⟨⟨fun g => by omega, fun g => by linarith⟩, ⟨fun _ => by linarith, fun _ => by omega⟩⟩
  · have x' := hs.2.1 a; have y' := hu.1.1 b
    have o : s = s := rfl
    rw [if_neg (by nlinarith)]
    exact ⟨⟨fun g => by have : d < 0 := by by_contra k; nlinarith
                        nlinarith [hd.2.1 this], fun g => by have := hd.2.2 (by nlinarith); nlinarith⟩,
      ⟨fun g => by have : 0 < d := by by_contra k; nlinarith
                   nlinarith [hd.1.1 this], fun g => by have := hd.1.2 (by nlinarith); nlinarith⟩⟩
  · have y' := hu.2.1 b; have x' : x = 0 := le_antisymm (not_lt.1 fun g => by have := hs.1.2 g; omega) (not_lt.1 fun g => by have := hs.2.2 g; omega)
    rw [if_pos (by simp [a])]; exact same_sign ⟨⟨fun g => by omega, fun g => by linarith⟩, ⟨fun _ => by linarith, fun _ => by omega⟩⟩
  · have x' : x = 0 := le_antisymm (not_lt.1 fun g => by have := hs.1.2 g; omega) (not_lt.1 fun g => by have := hs.2.2 g; omega)
    have y' : y = 0 := le_antisymm (not_lt.1 fun g => by have := hu.1.2 g; omega) (not_lt.1 fun g => by have := hu.2.2 g; omega)
    rw [if_pos (by simp [a])]; exact same_sign ⟨⟨fun g => by omega, fun g => by linarith⟩, ⟨fun g => by omega, fun g => by linarith⟩⟩
  · have y' := hu.1.1 b; have x' : x = 0 := le_antisymm (not_lt.1 fun g => by have := hs.1.2 g; omega) (not_lt.1 fun g => by have := hs.2.2 g; omega)
    rw [if_pos (by simp [a])]; exact same_sign ⟨⟨fun _ => by linarith, fun _ => by omega⟩, ⟨fun g => by omega, fun g => by linarith⟩⟩
  · have x' := hs.1.1 a; have y' := hu.2.1 b
    rw [if_neg (by nlinarith)]
    exact ⟨⟨fun g => by have : 0 < d := by by_contra k; nlinarith
                        nlinarith [hd.1.1 this], fun g => by have := hd.1.2 (by nlinarith); nlinarith⟩,
      ⟨fun g => by have : d < 0 := by by_contra k; nlinarith
                   nlinarith [hd.2.1 this], fun g => by have := hd.2.2 (by nlinarith); nlinarith⟩⟩
  · have x' := hs.1.1 a; have y' : y = 0 := le_antisymm (not_lt.1 fun g => by have := hu.1.2 g; omega) (not_lt.1 fun g => by have := hu.2.2 g; omega)
    rw [if_pos (by simp [b])]; exact same_sign ⟨⟨fun _ => by linarith, fun _ => by omega⟩, ⟨fun g => by omega, fun g => by linarith⟩⟩
  · have x' := hs.1.1 a; have y' := hu.1.1 b
    rw [if_pos (by nlinarith)]; exact same_sign ⟨⟨fun _ => by linarith, fun _ => by omega⟩, ⟨fun g => by omega, fun g => by linarith⟩⟩

theorem root_mul (m n : ℤ) (hm : 0 ≤ m) : Real.sqrt ((m * n : ℤ) : ℝ) = Real.sqrt m * Real.sqrt n := by
  push_cast; exact Real.sqrt_mul (by exact_mod_cast hm) _

theorem three (p q m r n : ℤ) (hm : 0 ≤ m) (hn : 0 ≤ n) : Same (Vox.sign_three p q m r n) (p + (q * Real.sqrt m + r * Real.sqrt n)) := by
  unfold Vox.sign_three
  refine joined (same_sign (same_cast p)) (two q m r n hm hn) ?_
  have h := two (p * p - q * q * m - r * r * n) 1 (0 - 2 * (q * r)) (m * n) (by norm_num) (mul_nonneg hm hn)
  rw [root_mul m n hm] at h
  have sm := Real.mul_self_sqrt (show (0 : ℝ) ≤ m by exact_mod_cast hm)
  have sn := Real.mul_self_sqrt (show (0 : ℝ) ≤ n by exact_mod_cast hn)
  convert h using 1; push_cast; rw [Real.sqrt_one]; linear_combination (-(q : ℝ) * q) * sm + (-(r : ℝ) * r) * sn

theorem four (p k q l r m s n : ℤ) (hk : 0 ≤ k) (hl : 0 ≤ l) (hm : 0 ≤ m) (hn : 0 ≤ n) :
    Same (Vox.sign_four p k q l r m s n) ((p * Real.sqrt k + q * Real.sqrt l) + (r * Real.sqrt m + s * Real.sqrt n)) := by
  unfold Vox.sign_four
  refine joined (two p k q l hk hl) (two r m s n hm hn) ?_
  have h := three (p * p * k + q * q * l - r * r * m - s * s * n) (2 * (p * q)) (k * l) (0 - 2 * (r * s)) (m * n) (mul_nonneg hk hl) (mul_nonneg hm hn)
  rw [root_mul k l hk, root_mul m n hm] at h
  have sk := Real.mul_self_sqrt (show (0 : ℝ) ≤ k by exact_mod_cast hk)
  have sl := Real.mul_self_sqrt (show (0 : ℝ) ≤ l by exact_mod_cast hl)
  have sm := Real.mul_self_sqrt (show (0 : ℝ) ≤ m by exact_mod_cast hm)
  have sn := Real.mul_self_sqrt (show (0 : ℝ) ≤ n by exact_mod_cast hn)
  convert h using 1; push_cast; linear_combination ((p : ℝ) * p) * sk + ((q : ℝ) * q) * sl - ((r : ℝ) * r) * sm - ((s : ℝ) * s) * sn

end Gaps
