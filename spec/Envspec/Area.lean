/-! # Areas of a zone

A zone is a list of pixels. Each pixel has its own area, because pixels of a
latitude and longitude grid shrink away from the equator. -/

namespace Envspec

structure Pixel (α : Type) where
  area : Rat
  value : α

/-- The area of the pixels of a zone that satisfy `p`. -/
def areaOf (p : α → Bool) : List (Pixel α) → Rat
  | [] => 0
  | x :: xs => (if p x.value then x.area else 0) + areaOf p xs

/-- Square metres to hectares. -/
def hectares (m2 : Rat) : Rat := m2 / 10000

/-- Part of a whole. Missing when the whole is zero. -/
def share (part whole : Rat) : Option Rat := if whole = 0 then none else some (part / whole)

/-- No pixel has a negative area. -/
def Valid (z : List (Pixel α)) : Prop := ∀ x ∈ z, 0 ≤ x.area

theorem areaOf_nonneg (p : α → Bool) (z : List (Pixel α)) (h : Valid z) : 0 ≤ areaOf p z := by
  induction z with
  | nil => simp [areaOf]
  | cons x xs ih =>
    have hx := h x (by simp)
    have := ih (fun y hy => h y (by simp [hy]))
    simp only [areaOf]; split <;> grind

/-- A wider condition never has a smaller area. -/
theorem areaOf_mono (p q : α → Bool) (z : List (Pixel α)) (h : Valid z)
    (hpq : ∀ a, p a = true → q a = true) : areaOf p z ≤ areaOf q z := by
  induction z with
  | nil => simp [areaOf]
  | cons x xs ih =>
    have hx := h x (by simp)
    have := ih (fun y hy => h y (by simp [hy]))
    have := hpq x.value
    simp only [areaOf]; split <;> split <;> grind

/-- Areas of conditions that exclude each other add up. -/
theorem areaOf_or (p q : α → Bool) (z : List (Pixel α)) (h : ∀ a, ¬(p a = true ∧ q a = true)) :
    areaOf (fun a => p a || q a) z = areaOf p z + areaOf q z := by
  induction z with
  | nil => simp only [areaOf]; grind
  | cons x xs ih =>
    have := h x.value
    simp only [areaOf, ih, Bool.or_eq_true]
    by_cases hp : p x.value = true <;> by_cases hq : q x.value = true <;> simp only [hp, hq] at this ⊢ <;> grind

/-- A zone split in two has the area of its parts. -/
theorem areaOf_append (p : α → Bool) (y z : List (Pixel α)) :
    areaOf p (y ++ z) = areaOf p y + areaOf p z := by
  induction y with
  | nil => simp only [List.nil_append, areaOf]; grind
  | cons x xs ih => simp only [List.cons_append, areaOf, ih]; grind

end Envspec
