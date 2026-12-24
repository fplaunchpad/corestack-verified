import Envspec.Quotient

/-! # Exponentials over the rationals

A formula with an exponential takes the exponential as a parameter `E`. The
proofs use only the four facts in `Growth`. They hold for e to the power x, and
for b to the power x with any b from 1 to e, such as 2.718. `expo` is a rational
approximation that a program can run, and `expo_growth` proves the facts for it. -/

namespace Envspec

structure Growth (E : Rat → Rat) : Prop where
  pos : ∀ x, 0 < E x
  mono : ∀ x y, x ≤ y → E x ≤ E y
  zero : E 0 = 1
  /-- Growth over a step `h` is at most by the factor 1/(1-h). -/
  slow : ∀ x h, 0 ≤ x → 0 ≤ h → (1 - h) * E (x + h) ≤ E x

/-- Term `n` of the exponential series, and the sum up to it. -/
def expTerms (x : Rat) : Nat → Rat × Rat
  | 0 => (1, 1)
  | n+1 =>
    let (t, s) := expTerms x n
    let u := t * x / ((n+1 : Nat) : Rat)
    (u, s + u)

/-- Sixty terms of the series, and the reciprocal below zero. -/
def expo (x : Rat) : Rat :=
  if 0 ≤ x then (expTerms x 60).2 else 1 / (expTerms (-x) 60).2

theorem term_succ (x : Rat) (n : Nat) :
    (expTerms x (n+1)).1 * ((n+1 : Nat) : Rat) = (expTerms x n).1 * x := by
  have h : ((n+1 : Nat) : Rat) ≠ 0 := by
    have : (0:Rat) < ((n+1 : Nat) : Rat) := by exact_mod_cast Nat.succ_pos n
    grind
  show (expTerms x n).1 * x / _ * _ = _
  rw [Rat.div_mul_cancel h]

theorem sum_succ (x : Rat) (n : Nat) :
    (expTerms x (n+1)).2 = (expTerms x n).2 + (expTerms x (n+1)).1 := rfl

theorem term_nonneg (x : Rat) (hx : 0 ≤ x) (n : Nat) : 0 ≤ (expTerms x n).1 := by
  induction n with
  | zero => show (0:Rat) ≤ 1; decide
  | succ n ih =>
    have hn : (0:Rat) < ((n+1 : Nat) : Rat) := by exact_mod_cast Nat.succ_pos n
    exact (le_div_iff hn).mpr (by have := Rat.mul_nonneg ih hx; grind)

theorem sum_pos (x : Rat) (hx : 0 ≤ x) (n : Nat) : 1 ≤ (expTerms x n).2 := by
  induction n with
  | zero => simp [expTerms]
  | succ n ih => have := term_nonneg x hx (n+1); rw [sum_succ]; grind

theorem term_mono (a b : Rat) (hb : 0 ≤ b) (h : b ≤ a) (n : Nat) :
    (expTerms b n).1 ≤ (expTerms a n).1 := by
  induction n with
  | zero => simp [expTerms]
  | succ n ih =>
    have hn : (0:Rat) < ((n+1 : Nat) : Rat) := by exact_mod_cast Nat.succ_pos n
    have ta := term_succ a n; have tb := term_succ b n
    have p := Rat.mul_le_mul_of_nonneg_right ih hb
    have q := Rat.mul_le_mul_of_nonneg_left h (term_nonneg a (by grind) n)
    exact Rat.le_of_mul_le_mul_right (by grind) hn

theorem sum_mono (a b : Rat) (hb : 0 ≤ b) (h : b ≤ a) (n : Nat) :
    (expTerms b n).2 ≤ (expTerms a n).2 := by
  induction n with
  | zero => simp [expTerms]
  | succ n ih => have := term_mono a b hb h (n+1); rw [sum_succ, sum_succ]; grind

/-- A term grows by at most the step times the term before it. -/
theorem term_step (a b : Rat) (hb : 0 ≤ b) (h : b ≤ a) (n : Nat) :
    (expTerms a (n+1)).1 - (expTerms b (n+1)).1 ≤ (a - b) * (expTerms a n).1 := by
  induction n with
  | zero => simp [expTerms]; grind
  | succ n ih =>
    have hn : (0:Rat) < ((n+1+1 : Nat) : Rat) := by exact_mod_cast Nat.succ_pos (n+1)
    have ta := term_succ a (n+1); have tb := term_succ b (n+1); have t := term_succ a n
    have p := Rat.mul_le_mul_of_nonneg_left ih hb
    have q := Rat.mul_le_mul_of_nonneg_left h
      (Rat.mul_nonneg (show 0 ≤ a - b by grind) (term_nonneg a (by grind) n))
    have c : ((n+1+1 : Nat) : Rat) = ((n+1 : Nat) : Rat) + 1 := by push_cast; rfl
    refine Rat.le_of_mul_le_mul_right ?_ hn
    rw [c] at ta tb ⊢
    have m : (a - b) * ((expTerms a (n+1)).1 * _) = (a - b) * _ := congrArg ((a - b) * ·) t
    generalize ((n+1 : Nat) : Rat) = k at *
    generalize (expTerms a (n+1+1)).1 = a2 at *
    generalize (expTerms b (n+1+1)).1 = b2 at *
    generalize (expTerms a (n+1)).1 = a1 at *
    generalize (expTerms b (n+1)).1 = b1 at *
    generalize (expTerms a n).1 = a0 at *
    have e : (a - b) * a1 * (k + 1) - (a2 - b2) * (k + 1) =
        (b * ((a - b) * a0) - b * (a1 - b1)) + ((a - b) * a0 * a - (a - b) * a0 * b) := by grind
    rw [Rat.le_iff_sub_nonneg, e]
    exact Rat.add_nonneg ((Rat.le_iff_sub_nonneg _ _).mp p) ((Rat.le_iff_sub_nonneg _ _).mp q)

theorem sum_step (a b : Rat) (hb : 0 ≤ b) (h : b ≤ a) (n : Nat) :
    (expTerms a n).2 - (expTerms b n).2 ≤ (a - b) * (expTerms a n).2 := by
  have w : ∀ n, (expTerms a (n+1)).2 - (expTerms b (n+1)).2 ≤ (a - b) * (expTerms a n).2 := by
    intro n
    induction n with
    | zero => simp [expTerms]; grind
    | succ n ih =>
      have t := term_step a b hb h (n+1)
      rw [sum_succ a (n+1), sum_succ b (n+1)]
      have e : (a - b) * (expTerms a (n+1)).2 =
          (a - b) * (expTerms a n).2 + (a - b) * (expTerms a (n+1)).1 := by
        rw [sum_succ a n, Rat.mul_add]
      rw [e]
      generalize (a - b) * (expTerms a n).2 = p at *
      generalize (a - b) * (expTerms a (n+1)).1 = q at *
      grind
  cases n with
  | zero => simp [expTerms]; grind
  | succ n =>
    have := w n
    have p := Rat.mul_nonneg (show 0 ≤ a - b by grind) (term_nonneg a (by grind) (n+1))
    rw [sum_succ a n, Rat.mul_add]; rw [sum_succ a n] at this
    exact Rat.le_trans this (by grind)

theorem expo_growth : Growth expo where
  pos x := by
    unfold expo; split
    · have := sum_pos x (by assumption) 60; grind
    · have h := sum_pos (-x) (by grind) 60
      rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.mpr (by grind)
  mono x y h := by
    unfold expo
    split <;> split
    · exact sum_mono y x (by assumption) h 60
    · grind
    · have a := sum_pos (-x) (by grind) 60
      have b := sum_pos y (by assumption) 60
      rw [div_le_iff (by grind)]
      have := Rat.mul_le_mul_of_nonneg_left a (show 0 ≤ (expTerms y 60).2 by grind); grind
    · have a := sum_pos (-x) (by grind) 60
      have b := sum_pos (-y) (by grind) 60
      have m := sum_mono (-x) (-y) (by grind) (by grind) 60
      rw [div_le_iff (by grind), Rat.div_def, Rat.one_mul]
      have e := Rat.inv_mul_cancel (expTerms (-y) 60).2 (by grind)
      have := Rat.mul_le_mul_of_nonneg_left m
        (show 0 ≤ (expTerms (-y) 60).2⁻¹ from Rat.le_of_lt (Rat.inv_pos.mpr (by grind)))
      grind
  zero := by decide +kernel
  slow x h hx hh := by
    have := sum_step (x+h) x hx (by grind) 60
    unfold expo; rw [ite_cond_eq_true _ _ (by simp; grind), ite_cond_eq_true _ _ (by simp [hx])]
    grind

end Envspec

#print axioms Envspec.expo_growth
