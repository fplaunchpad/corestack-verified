import Same
/-! What check.py asks for, word for word. A theorem of the same name that says less does not fit here.
`l` are the past years, the last one first, and `Spi.G` and `Spi.IsSpi` are the distribution and the SPI of native/indices/lean/Spi.lean. -/
open Answer
example : ∀ (l : List ℤ) (x : ℤ) (c : Certificate) (low high : ℤ), Vox.bounded l x c low high →
    (low:ℝ) / 10 ^ 9 ≤ Spi.G (fun i : Fin l.length => (l.reverse.getD i 0 : ℝ)) x ∧
    Spi.G (fun i : Fin l.length => (l.reverse.getD i 0 : ℝ)) x ≤ (high:ℝ) / 10 ^ 9 := Same.is_right
example : ∀ (l : List ℤ) (x : ℤ) (c : Certificate) (low high w : ℕ), Vox.bounded l x c low high → 0 < x → 0 < l.length → (w:ℤ) = Vox.count l →
    w ≤ l.length → ∀ s : ℝ, Spi.IsSpi (fun i : Fin l.length => (l.reverse.getD i 0 : ℝ)) x s →
    10 ^ 9 * (l.length - w) + high * w < 66807201 * l.length → s < -3 / 2 := Same.low
example : ∀ (l : List ℤ) (x : ℤ) (c : Certificate) (low high w : ℕ), Vox.bounded l x c low high → 0 < x → 0 < l.length → (w:ℤ) = Vox.count l →
    w ≤ l.length → ∀ s : ℝ, Spi.IsSpi (fun i : Fin l.length => (l.reverse.getD i 0 : ℝ)) x s →
    66807202 * l.length ≤ 10 ^ 9 * (l.length - w) + low * w → -3 / 2 ≤ s := Same.not_low
#print axioms Same.is_right
#print axioms Same.low
#print axioms Same.not_low
