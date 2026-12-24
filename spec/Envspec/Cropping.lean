import Envspec.Area

/-! # Cropping intensity

How many crops a year are grown on the land that has been cropped in any year
of a fixed period. The period starts in 2017 whichever years are asked for. -/

namespace Envspec.Cropping

/-- Crops in one year: 0 when not cropped. -/
abbrev History := List Nat

/-- Land cover classes 8 and 9 are one crop, 10 is two and 11 is three. -/
def crops (cls : Nat) : Nat :=
  if cls = 8 ∨ cls = 9 then 1 else if cls = 10 then 2 else if cls = 11 then 3 else 0

def cropsIn (y : Nat) (h : History) : Nat := h.getD y 0

/-- Cropped in at least one of the first `n` years. -/
def ever (n : Nat) (h : History) : Bool := (h.take n).any (0 < ·)

def grown (y k : Nat) (z : List (Pixel History)) : Rat := areaOf (fun h => cropsIn y h == k) z

/-- Intensity of year `y` over a period of `n` years. Missing when nothing was ever cropped. -/
def intensity (n y : Nat) (z : List (Pixel History)) : Option Rat :=
  share (grown y 1 z + 2 * grown y 2 z + 3 * grown y 3 z) (areaOf (ever n) z)

theorem ever_of_cropped (n y : Nat) (hy : y < n) (h : History) (hc : 0 < cropsIn y h) :
    ever n h = true := by
  unfold cropsIn at hc
  have hl : y < h.length := by
    rcases Nat.lt_or_ge y h.length with h1 | h1
    · exact h1
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h1] at hc
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some] at hc
  simp only [ever, List.any_eq_true, decide_eq_true_eq]
  exact ⟨h[y], List.mem_take_iff_getElem.mpr ⟨y, by omega, rfl⟩, hc⟩

/-- The areas with one, two and three crops fit in the land ever cropped. -/
theorem grown_le_ever (n y : Nat) (hy : y < n) (z : List (Pixel History)) (hz : Valid z) :
    grown y 1 z + grown y 2 z + grown y 3 z ≤ areaOf (ever n) z := by
  have h12 := areaOf_or (fun h => cropsIn y h == 1) (fun h => cropsIn y h == 2) z (by intro a; simp; omega)
  have h123 := areaOf_or (fun h => cropsIn y h == 1 || cropsIn y h == 2) (fun h => cropsIn y h == 3) z
    (by intro a; simp; omega)
  have hm := areaOf_mono (fun h => (cropsIn y h == 1 || cropsIn y h == 2) || cropsIn y h == 3) (ever n) z hz
    (by intro a ha; apply ever_of_cropped n y hy; simp at ha; omega)
  unfold grown; grind

/-- Intensity is between 0 and 3 when the year is inside the period. -/
theorem intensity_bounds (n y : Nat) (hy : y < n) (z : List (Pixel History)) (hz : Valid z)
    (i : Rat) (h : intensity n y z = some i) : 0 ≤ i ∧ i ≤ 3 := by
  have h1 := areaOf_nonneg (fun h => cropsIn y h == 1) z hz
  have h2 := areaOf_nonneg (fun h => cropsIn y h == 2) z hz
  have h3 := areaOf_nonneg (fun h => cropsIn y h == 3) z hz
  have hs := grown_le_ever n y hy z hz
  have hd := areaOf_nonneg (ever n) z hz
  unfold intensity share at h; unfold grown at *
  split at h
  · simp at h
  · rename_i h0
    have hp : 0 < areaOf (ever n) z := by grind
    simp only [Option.some.injEq] at h
    subst h
    have hc : ∀ a : Rat, a / areaOf (ever n) z * areaOf (ever n) z = a := fun a => Rat.div_mul_cancel h0
    constructor
    · refine Rat.not_lt.mp fun hn => ?_
      have := Rat.mul_lt_mul_of_pos_right hn hp
      rw [hc] at this; grind
    · refine Rat.not_lt.mp fun hn => ?_
      have := Rat.mul_lt_mul_of_pos_right hn hp
      rw [hc] at this; grind

/-- A longer period never has less land ever cropped. -/
theorem ever_mono (m n : Nat) (h : m ≤ n) (z : List (Pixel History)) (hz : Valid z) :
    areaOf (ever m) z ≤ areaOf (ever n) z := by
  apply areaOf_mono _ _ z hz
  intro a ha
  simp only [ever, List.any_eq_true] at *
  obtain ⟨x, hx, h0⟩ := ha
  exact ⟨x, (List.take_subset_take_left a h) hx, h0⟩

/-- Two years over different periods are not comparable: the same cropping in
    both years gives 1 over the first year alone and 1/2 over both. -/
theorem periods_not_comparable :
    ∃ z : List (Pixel History), Valid z ∧ grown 0 1 z = grown 1 1 z ∧
      intensity 1 0 z = some 1 ∧ intensity 2 1 z = some (1/2) :=
  ⟨[⟨1, [1, 0]⟩, ⟨1, [0, 1]⟩], by intro x hx; simp at hx; rcases hx with h | h <;> subst h <;> decide,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- With the whole period fixed, the years asked for do not matter: the answer for
    a year is a function of the period and the year only. -/
def series (n : Nat) (years : List Nat) (z : List (Pixel History)) : List (Nat × Option Rat) :=
  years.map fun y => (y, intensity n y z)

theorem series_independent (n y : Nat) (ys zs : List Nat) (z : List (Pixel History))
    (i j : Option Rat) (hi : (y, i) ∈ series n ys z) (hj : (y, j) ∈ series n zs z) : i = j := by
  simp only [series, List.mem_map, Prod.mk.injEq] at hi hj
  obtain ⟨_, _, rfl, rfl⟩ := hi
  obtain ⟨_, _, rfl, rfl⟩ := hj
  rfl

#print axioms intensity_bounds
#print axioms ever_mono
#print axioms periods_not_comparable
#print axioms series_independent

end Envspec.Cropping
