import Envspec.Cropping
import Envspec.Quotient

/-! # Sown area and cropping intensity from the areas of the classes

The definitions of `native/crops/crops_spec.ml`, related to the areas of lists of
pixels and to `Cropping.intensity`. The two texts have to be kept equal by hand.

That intensity divides by the land cropped in any year of a period, which cannot
be told from the areas of the classes of each year: it needs the history of
every pixel. The program divides by the land sown in the same year and by the
largest sown area of any year. The second is at least as large as the
intensity of the definition (`intensity_le`). -/

namespace Envspec.CropFigures

open Cropping

/-- Areas of the classes 8 to 11. -/
structure Year where
  kharif : Int
  other : Int
  double : Int
  triple : Int

def sown (y : Year) : Int := y.kharif + y.other + y.double + y.triple
def inKharif (y : Year) : Int := y.kharif + y.double + y.triple
def cropArea (y : Year) : Int := y.kharif + y.other + 2 * y.double + 3 * y.triple

/-- The areas are those of the classes in a list of pixels with a class each. -/
def Measures (y : Year) (z : List (Pixel Nat)) : Prop :=
  (y.kharif : Rat) = areaOf (· == 8) z ∧ (y.other : Rat) = areaOf (· == 9) z ∧
    (y.double : Rat) = areaOf (· == 10) z ∧ (y.triple : Rat) = areaOf (· == 11) z

theorem sown_eq (y : Year) (z : List (Pixel Nat)) (h : Measures y z) :
    (sown y : Rat) = areaOf (fun c => decide (0 < crops c)) z := by
  obtain ⟨a, b, c, d⟩ := h
  simp only [sown, Rat.intCast_add, a, b, c, d]
  clear a b c d
  induction z with
  | nil => simp [areaOf]; grind
  | cons x xs ih =>
    simp only [areaOf, crops, beq_iff_eq] at ih ⊢
    by_cases p : x.value = 8
    · simp [p]; grind
    by_cases q : x.value = 9
    · simp [q]; grind
    by_cases r : x.value = 10
    · simp [r]; grind
    by_cases s : x.value = 11
    · simp [s]; grind
    simp [p, q, r, s]; grind

theorem cropArea_eq (y : Year) (z : List (Pixel Nat)) (h : Measures y z) :
    (cropArea y : Rat) = areaOf (fun c => crops c == 1) z + 2 * areaOf (fun c => crops c == 2) z
      + 3 * areaOf (fun c => crops c == 3) z := by
  obtain ⟨a, b, c, d⟩ := h
  simp only [cropArea, Rat.intCast_add, Rat.intCast_mul, a, b, c, d]
  clear a b c d
  induction z with
  | nil => simp [areaOf]; grind
  | cons x xs ih =>
    simp only [areaOf, crops, beq_iff_eq] at ih ⊢
    by_cases p : x.value = 8
    · simp [p]; grind
    by_cases q : x.value = 9
    · simp [q]; grind
    by_cases r : x.value = 10
    · simp [r]; grind
    by_cases s : x.value = 11
    · simp [s]; grind
    simp [p, q, r, s]; grind

/-! ## Rounded shares -/

/-- Hundredths of a percent, rounded down. -/
def share10000 (part whole : Int) : Int := part * 10000 / whole

/-- The property that `crops_spec.ml` states, with exact products. -/
theorem share_whole (a b : Int) (hb : 0 < b) :
    share10000 a b * b ≤ a * 10000 ∧ a * 10000 < share10000 a b * b + b := by
  unfold share10000
  have h := Int.emod_add_mul_ediv (a * 10000) b
  have := Int.emod_nonneg (a * 10000) (by omega : b ≠ 0)
  have := Int.emod_lt_of_pos (a * 10000) hb
  rw [Int.mul_comm b] at h
  omega

/-- It is the only number with that property. -/
theorem share_only (a b q : Int) (hb : 0 < b) (h : q * b ≤ a * 10000)
    (k : a * 10000 < q * b + b) : q = share10000 a b := by
  unfold share10000
  have l : q ≤ a * 10000 / b := (Int.le_ediv_iff_mul_le hb).mpr h
  have m : a * 10000 / b < q + 1 := (Int.ediv_lt_iff_lt_mul hb).mpr (by rw [Int.add_mul]; omega)
  omega

/-- It is below the exact share by less than a hundredth of a percent. -/
theorem share_near (a b : Int) (hb : 0 < b) :
    (share10000 a b : Rat) / 10000 ≤ (a : Rat) / b ∧
      (a : Rat) / b < (share10000 a b : Rat) / 10000 + 1 / 10000 := by
  obtain ⟨h, k⟩ := share_whole a b hb
  have hq : (0 : Rat) < b := by exact_mod_cast hb
  have h' := Rat.intCast_le_intCast.mpr h
  have k' := Rat.intCast_lt_intCast.mpr k
  have e : ((10000 : Int) : Rat) = 10000 := by decide +kernel
  simp only [Rat.intCast_mul, Rat.intCast_add, e] at h' k'
  constructor
  · rw [le_div_iff hq]; grind
  · rw [Rat.div_lt_iff hq]; grind

/-! ## Intensity over a period -/

/-- The land sown in a year is part of the land cropped in any year. -/
theorem sown_le_ever (n y : Nat) (hy : y < n) (z : List (Pixel History)) (hz : Valid z) :
    areaOf (fun h => decide (0 < cropsIn y h)) z ≤ areaOf (ever n) z :=
  areaOf_mono _ _ z hz fun h hc => ever_of_cropped n y hy h (by simpa using hc)

/-- Dividing by the largest sown area `m` never gives less than the intensity of
    the definition. -/
theorem intensity_le (n y k : Nat) (hk : k < n) (z : List (Pixel History)) (hz : Valid z) (m i : Rat)
    (hm : m = areaOf (fun h => decide (0 < cropsIn k h)) z) (h0 : 0 < m)
    (h : intensity n y z = some i) :
    i ≤ (grown y 1 z + 2 * grown y 2 z + 3 * grown y 3 z) / m := by
  have e := sown_le_ever n k hk z hz
  rw [← hm] at e
  have w := share_mul _ _ _ h
  have a := areaOf_nonneg (fun h => cropsIn y h == 1) z hz
  have b := areaOf_nonneg (fun h => cropsIn y h == 2) z hz
  have c := areaOf_nonneg (fun h => cropsIn y h == 3) z hz
  have hi : 0 ≤ i := by
    refine Rat.not_lt.mp fun hn => ?_
    have := Rat.mul_lt_mul_of_pos_left hn (show 0 < areaOf (ever n) z by grind)
    unfold grown at w; grind
  rw [le_div_iff h0, ← w, Rat.mul_comm]
  exact Rat.mul_le_mul_of_nonneg_right e hi

end Envspec.CropFigures

#print axioms Envspec.CropFigures.sown_eq
#print axioms Envspec.CropFigures.cropArea_eq
#print axioms Envspec.CropFigures.share_only
#print axioms Envspec.CropFigures.share_near
#print axioms Envspec.CropFigures.intensity_le
