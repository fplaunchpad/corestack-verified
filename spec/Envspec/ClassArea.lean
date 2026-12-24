import Envspec.Area

/-! # Area of each class of land in a zone

The same definitions as `native/areas/zone.ml`, which the compiler checks the
shipped code against. Here they are related to `areaOf`, the area of a list of
pixels, and to the exact ground areas that the whole numbers stand for.

`part`, `area` and `pixels` have to be kept equal to the OCaml text by hand. -/

namespace Envspec.ClassArea

/-- Rows of codes. All pixels of a row have the same area. -/
structure Zone where
  width : Nat → Nat
  code : Nat → Nat → Nat
  area : Nat → Int

/-- Mirrors `part`: code `g` among the first `n` pixels of a row. -/
def part (code : Nat → Nat) (p : Int) (g : Nat) : Nat → Int
  | 0 => 0
  | n + 1 => part code p g n + (if code n = g then p else 0)

/-- Mirrors `area`: code `g` in the first `n` rows. -/
def areaTo (z : Zone) (g : Nat) : Nat → Int
  | 0 => 0
  | r + 1 => areaTo z g r + part (z.code r) (z.area r) g (z.width r)

/-- The pixels of a row, each with the area `p`. -/
def rowPixels (code : Nat → Nat) (p : Rat) : Nat → List (Pixel Nat)
  | 0 => []
  | n + 1 => rowPixels code p n ++ [⟨p, code n⟩]

/-- The pixels of the first `n` rows, with an area for each row. -/
def pixels (z : Zone) (area : Nat → Rat) : Nat → List (Pixel Nat)
  | 0 => []
  | r + 1 => pixels z area r ++ rowPixels (z.code r) (area r) (z.width r)

theorem part_eq (code : Nat → Nat) (p : Int) (g n : Nat) :
    ((part code p g n : Int) : Rat) = areaOf (· == g) (rowPixels code p n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [part, rowPixels, areaOf_append, areaOf, Rat.intCast_add, ih, beq_iff_eq]
    split <;> grind

/-- The total of whole numbers is the area of the pixels of that class. -/
theorem areaTo_eq (z : Zone) (g n : Nat) :
    ((areaTo z g n : Int) : Rat) = areaOf (· == g) (pixels z (fun r => (z.area r : Rat)) n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [areaTo, pixels, areaOf_append, Rat.intCast_add, ih, part_eq]

/-! ## Rounding -/

/-- How many pixels of code `g` the first `n` rows hold. -/
def count (z : Zone) (g n : Nat) : Rat := areaOf (· == g) (pixels z (fun _ => 1) n)

theorem row_near (code : Nat → Nat) (p q e : Rat) (g n : Nat) (h0 : q - e ≤ p) (h1 : p ≤ q + e) :
    areaOf (· == g) (rowPixels code q n) - e * areaOf (· == g) (rowPixels code 1 n)
      ≤ areaOf (· == g) (rowPixels code p n) ∧
    areaOf (· == g) (rowPixels code p n)
      ≤ areaOf (· == g) (rowPixels code q n) + e * areaOf (· == g) (rowPixels code 1 n) := by
  induction n with
  | zero => simp only [rowPixels, areaOf]; grind
  | succ n ih =>
    simp only [rowPixels, areaOf_append, areaOf]
    split <;> grind

/-- If each row area is within `e` of the exact ground area, a class total is
within `e` for each of its pixels. -/
theorem near (z : Zone) (exact : Nat → Rat) (e : Rat) (g n : Nat)
    (h : ∀ r, r < n → exact r - e ≤ z.area r ∧ (z.area r : Rat) ≤ exact r + e) :
    areaOf (· == g) (pixels z exact n) - e * count z g n ≤ areaTo z g n ∧
    (areaTo z g n : Rat) ≤ areaOf (· == g) (pixels z exact n) + e * count z g n := by
  rw [areaTo_eq]
  unfold count
  induction n with
  | zero => simp only [pixels, areaOf]; grind
  | succ n ih =>
    have hr := h n (by omega)
    have hn := ih fun r hr => h r (by omega)
    have := row_near (z.code n) (z.area n) (exact n) e g (z.width n) hr.1 hr.2
    simp only [pixels, areaOf_append]
    grind

/-- Classes that differ have areas that add up. -/
theorem two_classes (z : Zone) (g h n : Nat) (hne : g ≠ h) :
    ((areaTo z g n + areaTo z h n : Int) : Rat)
      = areaOf (fun c => c == g || c == h) (pixels z (fun r => (z.area r : Rat)) n) := by
  rw [areaOf_or _ _ _ (by intro a; simp only [beq_iff_eq]; omega), Rat.intCast_add, areaTo_eq,
    areaTo_eq]

end Envspec.ClassArea
