/-! What check.py asks for, word for word. A theorem of the same name that says less does not fit here. -/
open Ground
example : ∀ {d n s w : ℤ}, Vox.fits d n s w → ∀ l : ℝ, |pixel d n s w l - Vox.area d n s w| ≤ 0.5002 := area_within
example : ∀ {d n s w : ℤ}, Vox.fits d n s w → Vox.sure d n s w → ∀ l : ℝ, |pixel d n s w l - Vox.area d n s w| ≤ 1 / 2 ∧
    ∀ m : ℤ, |pixel d n s w l - Vox.area d n s w| ≤ |pixel d n s w l - m| := area_nearest
/-- Every pixel between the poles that is at most a degree wide is one of those. -/
example {d n s w : ℤ} (h : 0 < d ∧ -(90 * d) ≤ s ∧ s ≤ n ∧ n ≤ 90 * d ∧ 0 < w ∧ w ≤ d) : Vox.fits d n s w := h
