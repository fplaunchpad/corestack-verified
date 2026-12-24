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

/-! ## Yearly maps -/

/-- The condition holds in at least one of the first `n` years. -/
def inAny (p : α → Bool) (n : Nat) (h : List α) : Bool := (h.take n).any p

/-- The condition holds in year `y`. False when there is no such year. -/
def inYear (p : α → Bool) (y : Nat) (h : List α) : Bool := (h[y]?).any p

theorem inAny_of_inYear (p : α → Bool) (n y : Nat) (hy : y < n) (h : List α)
    (hc : inYear p y h = true) : inAny p n h = true := by
  unfold inYear at hc
  cases hg : h[y]? with
  | none => simp [hg] at hc
  | some a =>
    obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.mp hg
    simp only [inAny, List.any_eq_true]
    exact ⟨h[y], List.mem_take_iff_getElem.mpr ⟨y, by omega, rfl⟩, by simpa [hg] using hc⟩

/-- A longer period never has a smaller area. -/
theorem areaOf_inAny_mono (p : α → Bool) (m n : Nat) (h : m ≤ n) (z : List (Pixel (List α)))
    (hz : Valid z) : areaOf (inAny p m) z ≤ areaOf (inAny p n) z := by
  apply areaOf_mono _ _ z hz
  intro a ha
  simp only [inAny, List.any_eq_true] at *
  obtain ⟨x, hx, h0⟩ := ha
  exact ⟨x, (List.take_subset_take_left a h) hx, h0⟩

theorem areaOf_inYear_le (p : α → Bool) (n y : Nat) (hy : y < n) (z : List (Pixel (List α)))
    (hz : Valid z) : areaOf (inYear p y) z ≤ areaOf (inAny p n) z :=
  areaOf_mono _ _ z hz (inAny_of_inYear p n y hy)

/-- Taking the share and multiplying by the same whole gives the part back. -/
theorem share_mul (part whole q : Rat) (h : share part whole = some q) : whole * q = part := by
  unfold share at h
  split at h
  · simp at h
  · rename_i h0
    simp only [Option.some.injEq] at h
    rw [← h, Rat.mul_comm, Rat.div_mul_cancel h0]

theorem share_bounds (part whole q : Rat) (h0 : 0 ≤ part) (h1 : part ≤ whole)
    (h : share part whole = some q) : 0 ≤ q ∧ q ≤ 1 := by
  have hm := share_mul part whole q h
  have hw : 0 < whole := by unfold share at h; split at h <;> grind
  constructor
  · refine Rat.not_lt.mp fun hn => ?_
    have := Rat.mul_lt_mul_of_pos_left hn hw; grind
  · refine Rat.not_lt.mp fun hn => ?_
    have := Rat.mul_lt_mul_of_pos_left hn hw; grind

end Envspec
