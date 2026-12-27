import Spec
/-! Every definition of `gamma_spec.ml`, as translate.py writes it in `Vox`, is the one of Answer.lean. So `bounded_is_right` speaks of
the program. -/
open Answer
namespace Same

theorem one : Vox.one = D := by decide
theorem least (c : Chain) : Vox.least c = c.low := by cases c <;> rfl
theorem most (c : Chain) : Vox.most c = c.high := by cases c <;> rfl

/-- The program has the past years in a list, the last one first, and Answer.lean as numbers p 0 to p (n - 1). -/
def past (p : ℕ → ℤ) : ℕ → List ℤ | 0 => [] | n + 1 => p n :: past p n
/-- Every list is one of those. -/
theorem every (l : List ℤ) : l = past (fun i => l.reverse.getD i 0) l.length := by
  have go (q : List ℤ) (n : ℕ) (h : n ≤ q.length) : past (fun i => q.getD i 0) n = (q.take n).reverse := by
    induction n with
    | zero => simp [past]
    | succ n ih =>
      have e : q[n]? = some q[n] := List.getElem?_eq_getElem (by omega)
      rw [past, ih (by omega), List.take_add_one, List.getD_eq_getElem?_getD, e]; simp only [Option.getD_some, Option.toList_some, List.reverse_append, List.reverse_singleton, List.singleton_append]
  rw [go l.reverse l.length (by simp), ← List.length_reverse, List.take_length, List.reverse_reverse]
theorem count (p : ℕ → ℤ) (n : ℕ) : Vox.count (past p n) = Answer.count p n := by
  induction n with
  | zero => simp [past, Vox.count, Answer.count]
  | succ n h => simp [past, Vox.count, Answer.count, h]
theorem total (p : ℕ → ℤ) (n : ℕ) : Vox.total (past p n) = Answer.total p n := by
  induction n with
  | zero => simp [past, Vox.total, Answer.total]
  | succ n h => simp [past, Vox.total, Answer.total, h]
theorem tops (p : ℕ → ℤ) (s : ℤ) (n : ℕ) : Vox.tops (past p n) s = Answer.tops p s n := by
  induction n with
  | zero => simp [past, Vox.tops, Answer.tops]
  | succ n h => simp [past, Vox.tops, Answer.tops, h]
theorem bottoms (p : ℕ → ℤ) (w : ℤ) (n : ℕ) : Vox.bottoms (past p n) w = Answer.bottoms p w n := by
  induction n with
  | zero => simp [past, Vox.bottoms, Answer.bottoms]
  | succ n h => simp [past, Vox.bottoms, Answer.bottoms, h]
theorem doubled (m : ℤ) (k : ℕ) : Vox.doubled m k = Answer.doubled m k := by
  induction k with
  | zero => rw [Vox.doubled]; simp [Answer.doubled]
  | succ n h => rw [Vox.doubled]; simp [Answer.doubled, h, show (0:ℤ) < n + 1 by omega]
/-- Fewer than no halvings are none, in both. -/
theorem doubled' (m k : ℤ) : Vox.doubled m k = Answer.doubled m k.toNat := by
  rcases le_or_gt 0 k with h | h
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h; simpa using doubled m n
  · rw [Vox.doubled, Int.toNat_of_nonpos h.le]; simp [Answer.doubled, not_lt.2 h.le]

theorem odd_ok (q : ℤ × ℤ) (c : Chain) (i : ℤ) : Vox.odd_ok q i c = oddOk q i c := by
  induction c generalizing i <;> simp_all [Vox.odd_ok, oddOk, one, least, most, Bool.and_assoc]
theorem log_ok (n m : ℤ) (c : Certificate) : Vox.log_ok n m c = logOk n m c := by
  simp [Vox.log_ok, logOk, one, least, most, odd_ok, doubled', Bool.and_assoc]
theorem shape_ok (w : ℤ) (l a : ℤ × ℤ) : Vox.shape_ok w l a = shapeOk w l a := by
  simp [Vox.shape_ok, shapeOk, one, Bool.and_assoc]
theorem rate_ok (w s x : ℤ) (a y : ℤ × ℤ) : Vox.rate_ok w s x a y = rateOk w s x a y := by
  simp [Vox.rate_ok, rateOk, Bool.and_assoc]
theorem below_ok (a y : ℤ × ℤ) (c : Chain) (i : ℤ) : Vox.below_ok a y i c = belowOk a y i c := by
  induction c generalizing i <;> simp_all [Vox.below_ok, belowOk, one, least, most, Bool.and_assoc]
theorem low_end (a y : ℤ × ℤ) (i : ℤ) (c : Chain) : Vox.low_end a y i c = lowEnd a y i c := by
  simp [Vox.low_end, lowEnd, one, least, most]
theorem high_end (a y : ℤ × ℤ) (i : ℤ) (c : Chain) : Vox.high_end a y i c = highEnd a y i c := by
  simp [Vox.high_end, highEnd, one, least, most]
theorem above_ok (a y : ℤ × ℤ) (c : Chain) (i : ℤ) : Vox.above_ok a y i c = aboveOk a y i c := by
  induction c generalizing i <;> simp_all [Vox.above_ok, aboveOk, one, low_end, high_end, Bool.and_assoc]
theorem end_ok (c : Certificate) (low high : ℤ) : Vox.end_ok c low high = endOk c low high := by
  simp [Vox.end_ok, endOk, one, least, most, low_end, high_end, Bool.and_assoc]
theorem window_ok (x v low high : ℤ) : Vox.window_ok x v low high = windowOk x v low high := by
  simp [Vox.window_ok, windowOk, Bool.or_assoc]
theorem valid (p : ℕ → ℤ) (n : ℕ) (x : ℤ) (c : Certificate) (low high : ℤ) :
    Vox.valid (past p n) x c low high = Answer.valid p n x c low high := by
  simp [Vox.valid, Answer.valid, count, total, tops, bottoms, log_ok, shape_ok, rate_ok, below_ok, above_ok, end_ok, window_ok, Bool.and_assoc]

/-- The two contracts are one. -/
theorem bounded (p : ℕ → ℤ) (n : ℕ) (x : ℤ) (c : Certificate) (low high : ℤ) :
    Vox.bounded (past p n) x c low high = Answer.bounded p n x c low high := by
  simp [Vox.bounded, Answer.bounded, valid, Bool.and_assoc]

/-- For any list of past years. -/
theorem is_right (l : List ℤ) (x : ℤ) (c : Certificate) (low high : ℤ) (h : Vox.bounded l x c low high) :
    (low:ℝ) / 10 ^ 9 ≤ Spi.G (years (fun i => l.reverse.getD i 0) l.length) x ∧
      Spi.G (years (fun i => l.reverse.getD i 0) l.length) x ≤ (high:ℝ) / 10 ^ 9 := by
  rw [every l, bounded] at h; exact bounded_is_right _ _ x c low high h

/-- The premises of `low_verdict` and `not_low_verdict` as handover.ml has them: `s` is the SPI of the window `x` after the years `l`. -/
def IsSpi (l : List ℤ) (x : ℤ) (s : ℝ) := Spi.IsSpi (years (fun i => l.reverse.getD i 0) l.length) x s
theorem low (l : List ℤ) (x : ℤ) (c : Certificate) (low high w : ℕ) (h : Vox.bounded l x c low high) (hx : 0 < x) (hl : 0 < l.length)
    (hw : (w:ℤ) = Vox.count l) (hn : w ≤ l.length) (s : ℝ) (hs : IsSpi l x s) (v : 10 ^ 9 * (l.length - w) + high * w < 66807201 * l.length) : s < -3 / 2 := by
  rw [every l, bounded] at h; rw [every l, count] at hw
  exact low_verdict _ l.length (l.length - w) w low high x c h hx hl hw (by omega) s hs v
theorem not_low (l : List ℤ) (x : ℤ) (c : Certificate) (low high w : ℕ) (h : Vox.bounded l x c low high) (hx : 0 < x) (hl : 0 < l.length)
    (hw : (w:ℤ) = Vox.count l) (hn : w ≤ l.length) (s : ℝ) (hs : IsSpi l x s) (v : 66807202 * l.length ≤ 10 ^ 9 * (l.length - w) + low * w) : -3 / 2 ≤ s := by
  rw [every l, bounded] at h; rw [every l, count] at hw
  exact not_low_verdict _ l.length (l.length - w) w low high x c h hx hl hw (by omega) s hs v
end Same
