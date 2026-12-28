import Bounds
open Forest
/-- Two slopes that meet the statement of Vox are at most one step apart. With `slope_next` of unique_two.ml they are equal. -/
theorem slope_near {s t n d : ℤ} (hn : 0 ≤ n) (hd : 0 < d) (h : n ≤ 300000000 * d) (s0 : 0 ≤ s) (s1 : s ≤ 89999) (t0 : 0 ≤ t) (t1 : t ≤ 89999)
    (a : s = 0 ∨ Vox.reaches (s - 1) n d) (b : s = 89999 ∨ ¬ Vox.reaches s n d) (c : t = 0 ∨ Vox.reaches (t - 1) n d) (e : t = 89999 ∨ ¬ Vox.reaches t n d) :
    -1 ≤ t - s ∧ t - s ≤ 1 := by
  obtain ⟨p, q, -⟩ := slope_right hn hd h s0 s1 a b
  obtain ⟨p', q', -⟩ := slope_right hn hd h t0 t1 c e
  have x : (t : ℝ) < s + 2 := by linarith
  have y : (s : ℝ) < t + 2 := by linarith
  have x' : t < s + 2 := by exact_mod_cast x
  have y' : s < t + 2 := by exact_mod_cast y
  omega
#print axioms slope_near
