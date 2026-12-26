import Envspec.Curve

/-! # Runoff in whole micrometres

The Vox code in `native/runoff` works with whole micrometres. `scsInt` is the
formula of its `spec.ml`, with the product and the quotient that `arith.ml`
defines by repeated addition and subtraction (`times_eq`, `over_eq`). Here it is
related to the rational definition `Runoff.scs`. -/

namespace Envspec.Whole

/-! ## Product and quotient -/

/-- `times` of `arith.ml`. -/
def times (x : Int) : Nat → Int
  | 0 => 0
  | y+1 => times x y + x

theorem times_eq (x : Int) (y : Nat) : times x y = x * y := by
  induction y with
  | zero => simp [times]
  | succ y ih => rw [times, ih]; grind

/-- `over` of `arith.ml`. -/
def over (n m : Nat) : Nat :=
  if h : 0 < m ∧ m ≤ n then 1 + over (n - m) m else 0
termination_by n
decreasing_by omega

theorem over_eq (n m : Nat) : over n m = n / m := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold over; split
    · rename_i h
      rw [ih (n - m) (by omega), Nat.div_eq_sub_div h.1 h.2]; omega
    · rename_i h
      by_cases z : m = 0
      · subst z; simp
      · rw [Nat.div_eq_of_lt (by omega)]

/-! ## Runoff of a day -/

/-- `scs` of `spec.ml`. Rain and retention in micrometres. -/
def scsInt (p s : Int) : Int :=
  if 5*p ≤ s then 0 else (5*p - s) * (5*p - s) / (5 * (5*p + 4*s))

open Runoff

/-- The definition does not depend on the unit of depth. -/
theorem scs_scale (k P S : Rat) (hk : 0 < k) : scs (k*P) (k*S) = k * scs P S := by
  unfold scs
  have e : k*P - k*S/5 = k*(P - S/5) := by grind
  by_cases h : P < S/5
  · have : k*P < k*S/5 := by have := Rat.mul_lt_mul_of_pos_left h hk; grind
    rw [if_pos h, if_pos this, Rat.mul_zero]
  · have : ¬ k*P < k*S/5 := by
      have := Rat.mul_le_mul_of_nonneg_left (Rat.not_lt.mp h) (Rat.le_of_lt hk); grind
    rw [if_neg h, if_neg this, e, show k*(P - S/5) + k*S = k*(P - S/5 + S) by grind]
    generalize P - S/5 = x
    by_cases z : x + S = 0
    · rw [z]; simp [Rat.div_def, Rat.inv_zero]
    · have hk' : k ≠ 0 := by grind
      rw [Rat.div_def, Rat.div_def, Rat.inv_mul_rev]
      have := Rat.mul_inv_cancel k hk'
      grind

theorem floor_div (a b : Int) (hb : 0 < b) : ((a:Rat) / (b:Rat)).floor = a / b := by
  have hb' : (0:Rat) < b := by exact_mod_cast hb
  apply Int.le_antisymm
  · rw [Int.le_ediv_iff_mul_le hb]
    have := (le_div_iff hb').mp (Rat.floor_le ((a:Rat) / b)); exact_mod_cast this
  · rw [Rat.le_floor_iff, le_div_iff hb']
    exact_mod_cast Int.ediv_mul_le a (by omega)

/-- The integer formula is the definition, rounded down. -/
theorem scsInt_floor (p s : Int) (hp : 0 ≤ p) (hs : 0 ≤ s) : scsInt p s = (scs p s).floor := by
  have hp' : (0:Rat) ≤ p := by exact_mod_cast hp
  have hs' : (0:Rat) ≤ s := by exact_mod_cast hs
  unfold scsInt; split
  · rename_i h
    have h' : 5*(p:Rat) ≤ s := by exact_mod_cast h
    have z : scs p s = 0 := by
      unfold scs; split
      · rfl
      · have : (p:Rat) - s/5 = 0 := by grind
        rw [this]; simp [Rat.div_def]
    rw [z]; rfl
  · rename_i h
    have h' : (s:Rat) < 5*p := by exact_mod_cast (Int.not_le.mp h)
    have e : scs p s = (((5*p - s) * (5*p - s) : Int) : Rat) / ((5 * (5*p + 4*s) : Int) : Rat) := by
      unfold scs; rw [if_neg (by grind)]
      push_cast
      have a : (p:Rat) - s/5 + s ≠ 0 := by grind
      have b : 5 * (5*(p:Rat) + 4*s) ≠ 0 := by grind
      have c := Rat.mul_inv_cancel _ a; have d := Rat.mul_inv_cancel _ b
      rw [Rat.div_def, Rat.div_def]
      generalize ((p:Rat) - s/5 + s)⁻¹ = u at *
      generalize (5 * (5*(p:Rat) + 4*s))⁻¹ = v at *
      grind
    rw [e, floor_div _ _ (by omega)]

theorem scsInt_bounds (p s : Int) (hp : 0 ≤ p) (hs : 0 ≤ s) :
    (scsInt p s : Rat) ≤ scs p s ∧ scs p s < scsInt p s + 1 := by
  rw [scsInt_floor p s hp hs]
  have a := Rat.floor_le (scs p s); have b := Rat.lt_floor_add_one (scs p s)
  push_cast at b; exact ⟨a, b⟩

/-- More rain never gives less runoff. -/
theorem scs_mono (P P' S : Rat) (hP : 0 ≤ P) (hS : 0 ≤ S) (h : P ≤ P') : scs P S ≤ scs P' S := by
  unfold scs
  by_cases k : P < S/5
  · rw [if_pos k]; split
    · exact Rat.le_refl
    · by_cases z : P' - S/5 + S = 0
      · rw [z, Rat.div_def, Rat.inv_zero, Rat.mul_zero]; exact Rat.le_refl
      · have := Rat.mul_nonneg (show 0 ≤ P' - S/5 by grind) (show 0 ≤ P' - S/5 by grind)
        exact (le_div_iff (by grind)).mpr (by grind)
  · rw [if_neg k, if_neg (by grind)]
    by_cases z : P - S/5 + S = 0
    · rw [z, Rat.div_def, Rat.inv_zero, Rat.mul_zero]
      by_cases y : P' - S/5 + S = 0
      · rw [y, Rat.div_def, Rat.inv_zero, Rat.mul_zero]; exact Rat.le_refl
      · have := Rat.mul_nonneg (show 0 ≤ P' - S/5 by grind) (show 0 ≤ P' - S/5 by grind)
        exact (le_div_iff (by grind)).mpr (by grind)
    · rw [div_le_div_iff (by grind) (by grind)]
      have hx : 0 ≤ P - S/5 := by grind
      have hy : P - S/5 ≤ P' - S/5 := by grind
      generalize P - S/5 = x at *; generalize P' - S/5 = y at *
      have a := Rat.mul_nonneg (Rat.mul_nonneg hx (show 0 ≤ y by grind)) (show 0 ≤ y - x by grind)
      have b := Rat.mul_nonneg hS (Rat.mul_nonneg (show 0 ≤ y - x by grind) (show 0 ≤ y + x by grind))
      grind

/-- Runoff is at most 6/5 as sensitive as the retention. -/
theorem scs_retention_error (P S S' : Rat) (hP : 0 ≤ P) (hS : 0 ≤ S) (h : S ≤ S') :
    scs P S - scs P S' ≤ 6/5 * (S' - S) := by
  by_cases z : P - S/5 + S = 0
  · have a : scs P S = 0 := by
      unfold scs; split
      · rfl
      · rw [z, Rat.div_def, Rat.inv_zero, Rat.mul_zero]
    have b : 0 ≤ scs P S' := by
      unfold scs; split
      · exact Rat.le_refl
      · by_cases y : P - S'/5 + S' = 0
        · rw [y, Rat.div_def, Rat.inv_zero, Rat.mul_zero]; exact Rat.le_refl
        · have := Rat.mul_nonneg (show 0 ≤ P - S'/5 by grind) (show 0 ≤ P - S'/5 by grind)
          exact (le_div_iff (by grind)).mpr (by grind)
    grind
  · have hy : 0 < P - S/5 + S := by grind
    unfold scs
    by_cases k : P < S/5
    · rw [if_pos k, if_pos (by grind)]; grind
    · rw [if_neg k]
      split
      · rename_i k'
        have hx : 0 ≤ P - S/5 := by grind
        have m := Rat.mul_le_mul_of_nonneg_left (show P - S/5 ≤ P - S/5 + S by grind) hx
        have : (P - S/5) * (P - S/5) / (P - S/5 + S) ≤ P - S/5 := (div_le_iff hy).mpr m
        grind
      · rename_i k'
        have hy' : 0 < P - S'/5 + S' := by grind
        have e : P - S'/5 = P - S/5 - (S' - S)/5 := by grind
        have e2 : P - S'/5 + S' = P - S/5 + S + 4*(S' - S)/5 := by grind
        have hx : 0 ≤ P - S/5 := by grind
        have hx' : 0 ≤ P - S/5 - (S' - S)/5 := by grind
        have hd : 0 ≤ S' - S := by grind
        rw [e2] at hy'; rw [e2, e]
        have goal : (P - S/5) * (P - S/5) / (P - S/5 + S) ≤
            ((P - S/5 - (S' - S)/5) * (P - S/5 - (S' - S)/5) + 6/5 * (S' - S) * (P - S/5 + S + 4*(S' - S)/5)) /
              (P - S/5 + S + 4*(S' - S)/5) := by
          rw [div_le_div_iff hy hy']
          generalize P - S/5 = x at *; generalize S' - S = d at *
          have a1 := Rat.mul_nonneg (Rat.mul_nonneg hd hx) (show 0 ≤ S by grind)
          have a2 := Rat.mul_nonneg (Rat.mul_nonneg hd hS) hS
          have a3 := Rat.mul_nonneg (Rat.mul_nonneg hd hd) hx
          have a4 := Rat.mul_nonneg (Rat.mul_nonneg hd hd) hS
          have a5 := Rat.mul_nonneg (Rat.mul_nonneg hd hx) hx
          grind
        have split : ∀ a b c : Rat, 0 < c → (a + b * c) / c = a / c + b := by
          intro a b c hc
          have := Rat.mul_inv_cancel c (by grind)
          rw [Rat.div_def, Rat.div_def]; grind
        rw [split _ _ _ hy'] at goal; grind

/-! ## The error of a day

`P` and `S` are in millimetres, `p` and `s` the whole micrometres in their place. -/

/-- With the retention off by at most half a micrometre, the runoff of a day is
    off by less than 1.6 micrometres. -/
theorem day_error (P S : Rat) (p s : Int) (hS : 0 ≤ S) (hs : 0 ≤ s) (hp : 0 ≤ p)
    (hP : (p:Rat) = 1000 * P) (e : 1000 * S - 1/2 ≤ s ∧ (s:Rat) ≤ 1000 * S + 1/2) :
    1000 * scs P S - 8/5 < scsInt p s ∧ (scsInt p s : Rat) ≤ 1000 * scs P S + 3/5 := by
  have b := scsInt_bounds p s hp hs
  have hp' : (0:Rat) ≤ p := by exact_mod_cast hp
  have hs' : (0:Rat) ≤ s := by exact_mod_cast hs
  rw [← scs_scale 1000 P S (by decide), ← hP]
  by_cases h : (s:Rat) ≤ 1000 * S
  · have x := scs_retention_error p s (1000 * S) hp' hs' h
    have y := scs_antitone p s (1000 * S) hp' hs' h
    grind
  · have x := scs_retention_error p (1000 * S) s hp' (by grind) (by grind)
    have y := scs_antitone p (1000 * S) s hp' (by grind) (by grind)
    grind

/-! ## The mean of a watershed -/

def total (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n+1 => total f n + f n

/-- `volume` and `area` of `spec.ml`, for runoffs `q` and areas `a`. -/
def totalInt (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => totalInt f n + f n

/-- When every unit is within `l` below and `u` above, the mean is within
    `l + 1` below and `u` above. The 1 is the rounding of the mean. -/
theorem mean_error (q a : Nat → Int) (x : Nat → Rat) (l u : Rat) (n : Nat)
    (ha : ∀ i, 0 ≤ a i) (h : ∀ i, x i - l ≤ q i ∧ (q i : Rat) ≤ x i + u) (hw : 0 < totalInt a n) :
    let mean := total (fun i => x i * a i) n / (totalInt a n : Rat)
    let whole := totalInt (fun i => q i * a i) n / totalInt a n
    mean - l - 1 < whole ∧ (whole : Rat) ≤ mean + u := by
  intro mean whole
  have hw' : (0:Rat) < totalInt a n := by exact_mod_cast hw
  have s : ∀ m, total (fun i => x i * a i) m - l * totalInt a m ≤ totalInt (fun i => q i * a i) m ∧
      (totalInt (fun i => q i * a i) m : Rat) ≤ total (fun i => x i * a i) m + u * totalInt a m := by
    intro m
    induction m with
    | zero => simp [total, totalInt]; grind
    | succ m ih =>
      have ham : (0:Rat) ≤ a m := by exact_mod_cast ha m
      have b := Rat.mul_le_mul_of_nonneg_right (h m).1 ham
      have c := Rat.mul_le_mul_of_nonneg_right (h m).2 ham
      simp only [total, totalInt]; push_cast; grind
  have t := s n
  have f : (whole : Rat) ≤ (totalInt (fun i => q i * a i) n : Rat) / (totalInt a n : Rat) ∧
      (totalInt (fun i => q i * a i) n : Rat) / (totalInt a n : Rat) < whole + 1 := by
    show ((totalInt (fun i => q i * a i) n / totalInt a n : Int) : Rat) ≤ _ ∧ _
    have k := floor_div (totalInt (fun i => q i * a i) n) _ hw
    have g1 := Rat.floor_le ((totalInt (fun i => q i * a i) n : Rat) / (totalInt a n : Rat))
    have g2 := Rat.lt_floor_add_one ((totalInt (fun i => q i * a i) n : Rat) / (totalInt a n : Rat))
    rw [k] at g1 g2; push_cast at g2; exact ⟨g1, g2⟩
  have c := Rat.mul_inv_cancel _ (show (totalInt a n : Rat) ≠ 0 by grind)
  have lo : mean - l ≤ (totalInt (fun i => q i * a i) n : Rat) / (totalInt a n : Rat) := by
    rw [le_div_iff hw']
    have : mean * totalInt a n = total (fun i => x i * a i) n := Rat.div_mul_cancel (by grind)
    grind
  have hi : (totalInt (fun i => q i * a i) n : Rat) / (totalInt a n : Rat) ≤ mean + u := by
    rw [div_le_iff hw']
    have : mean * totalInt a n = total (fun i => x i * a i) n := Rat.div_mul_cancel (by grind)
    grind
  grind
end Envspec.Whole

#print axioms Envspec.Whole.times_eq
#print axioms Envspec.Whole.over_eq
#print axioms Envspec.Whole.scsInt_floor
#print axioms Envspec.Whole.scs_mono
#print axioms Envspec.Whole.day_error
#print axioms Envspec.Whole.mean_error
