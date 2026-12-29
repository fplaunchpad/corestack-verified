import Defs

/-! The table of the edges for a = 100 b is that of the two sums, to 10^-19. The kernel of Lean works each of them out. It cannot run the definitions of
Defs.lean, which count down a whole number, so the same steps are said once more over natural numbers. This file is without Mathlib, which saves memory. -/
namespace Spei
open Vox

def oddT (x : Int) : Int → Nat → Int
  | j, 0 => one36 / j
  | j, n + 1 => one36 / j + x * oddT x (j + 2) n / one36
def smallT (p q : Int) : Int := let w := (p - q) * one36 / (p + q); 2 * (w * oddT (w * w / one36) 1 36) / one36
def upT (p : Int) : Int → Nat → Int
  | q, 0 => smallT p q
  | q, n + 1 => if p < 2 * q then smallT p q else ln_two + upT p (2 * q) n
def lnT (p q : Int) : Int := if q ≤ p then upT p q 160 else 0 - upT q p 160
def expT (p q : Int) : Int → Nat → Int
  | _, 0 => one60
  | k, n + 1 => one60 + p * expT p q (k + 1) n / (q * k)
def stepT (p q : Int) : Int → Nat → Int
  | _, 0 => one60
  | k, n + 1 => one60 + p * stepT p q (k + 2) n / (q * k)
def termsT (top low : Int) : Nat := if top ≤ 5 * low then 90 else if 2 * top ≤ 17 * low then 170 else 320
def edgeT (top low : Int) : Int :=
  let a := half_root * (low * expT (top * top) (2 * (low * low)) 1 (termsT top low)); let b := one60 * (top * stepT (top * top) (low * low) 3 (termsT top low)); lnT (a + b) (a - b)

/-- Each number of the list, from the place i on, is near its edge. -/
def nearT : List Int → Int → Bool
  | [], _ => true
  | v :: r, i => decide (v * 10 ^ 16 - 10 ^ 17 ≤ edgeT (2 * i + 1) 200 ∧ edgeT (2 * i + 1) 200 ≤ v * 10 ^ 16 + 10 ^ 17) && nearT r (i + 1)
/-- The list is looked at in parts of 25, which keeps the memory of the kernel small. -/
def chunk (i : Nat) : Bool := nearT ((known_edges.drop (25 * i)).take 25) (25 * i : Nat)
theorem chunk_0 : chunk 0 = true := by decide +kernel
theorem chunk_1 : chunk 1 = true := by decide +kernel
theorem chunk_2 : chunk 2 = true := by decide +kernel
theorem chunk_3 : chunk 3 = true := by decide +kernel
theorem chunk_4 : chunk 4 = true := by decide +kernel
theorem chunk_5 : chunk 5 = true := by decide +kernel
theorem chunk_6 : chunk 6 = true := by decide +kernel
theorem chunk_7 : chunk 7 = true := by decide +kernel
theorem chunk_8 : chunk 8 = true := by decide +kernel
theorem chunk_9 : chunk 9 = true := by decide +kernel
theorem chunk_10 : chunk 10 = true := by decide +kernel
theorem chunk_11 : chunk 11 = true := by decide +kernel
theorem chunk_12 : chunk 12 = true := by decide +kernel
theorem chunk_13 : chunk 13 = true := by decide +kernel
theorem chunk_14 : chunk 14 = true := by decide +kernel
theorem chunk_15 : chunk 15 = true := by decide +kernel
theorem chunk_16 : chunk 16 = true := by decide +kernel
theorem chunk_17 : chunk 17 = true := by decide +kernel
theorem chunk_18 : chunk 18 = true := by decide +kernel
theorem chunk_19 : chunk 19 = true := by decide +kernel
theorem chunk_20 : chunk 20 = true := by decide +kernel
theorem chunk_21 : chunk 21 = true := by decide +kernel
theorem chunk_22 : chunk 22 = true := by decide +kernel
theorem chunk_23 : chunk 23 = true := by decide +kernel
theorem chunk_24 : chunk 24 = true := by decide +kernel
theorem chunk_25 : chunk 25 = true := by decide +kernel
theorem chunk_26 : chunk 26 = true := by decide +kernel
theorem chunk_27 : chunk 27 = true := by decide +kernel
theorem chunk_28 : chunk 28 = true := by decide +kernel
theorem chunk_29 : chunk 29 = true := by decide +kernel
theorem chunk_30 : chunk 30 = true := by decide +kernel
theorem chunk_31 : chunk 31 = true := by decide +kernel
theorem chunk_32 : chunk 32 = true := by decide +kernel
theorem table_length : known_edges.length = 801 := by decide +kernel
end Spei
