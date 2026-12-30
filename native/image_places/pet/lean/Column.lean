import Cosine

/-! The row and the column of ../bounds_spec.ml: their bounds, the whole numbers below them, and where the column is a fraction. -/
namespace Pet
open Vox Real

structure Fine (p : Site) : Prop where
  up : 1 ≤ p.under
  pos : (0 : ℝ) < p.under
  lat : |(p.y : ℝ) / p.under| ≤ 60
  long : |(p.x : ℝ) / p.under| ≤ 180
theorem fine (p : Site) (g : Asked.good p) : Fine p := by
  obtain ⟨u, a, b, c, d⟩ := g
  exact ⟨u, by exact_mod_cast (by omega : 0 < p.under), abs_le.2 ⟨by simpa [Asked.latitude] using c, d⟩, abs_le.2 ⟨by simpa [Asked.longitude] using a, b⟩⟩
theorem whole_pos (p : Site) (f : Fine p) : 0 < column_whole p := by
  have := f.up; unfold column_whole unit_60; positivity
theorem whole_real (p : Site) : (column_whole p : ℝ) = 2 * p.under * 10 ^ 60 := by unfold column_whole; push_cast; rw [unit_real, W]
/-- The column for a cosine of `c` / 10^60. -/
theorem column_is (p : Site) (f : Fine p) (c : ℤ) : (column_with p c : ℝ) / column_whole p = 240 * (180 + (p.x : ℝ) / p.under * ((c : ℝ) / 10 ^ 60)) - 1 / 2 := by
  have := f.pos
  rw [whole_real]; unfold column_with; push_cast; rw [unit_real, W]; field_simp; ring
theorem between (p : Site) (f : Fine p) :
    (column_low p : ℝ) / column_whole p ≤ Asked.column p ∧ Asked.column p ≤ (column_high p : ℝ) / column_whole p ∧
      ((column_high p : ℝ) - column_low p) / column_whole p ≤ 1 / 10 ^ 30 ∧ (Asked.exact p → column_low p = column_high p) := by
  obtain ⟨c1, c2, c3, c4⟩ := cosine_is p.y p.under f.up f.lat
  have l := abs_le.1 f.long
  have e : Asked.column p = 240 * (180 + (p.x : ℝ) / p.under * cos (angle p.y p.under)) - 1 / 2 := rfl
  rw [sub_div, e]
  unfold column_low column_high
  rw [sub_div] at c3
  have x0 : Asked.longitude p = 0 → p.x = 0 := fun z => by
    rcases div_eq_zero_iff.1 z with z | z
    · exact_mod_cast z
    · exact absurd z f.pos.ne'
  set L : ℝ := (p.x : ℝ) / p.under with hL
  have n : (180 : ℝ) * (2 / 10 ^ 40) * 240 ≤ 1 / 10 ^ 30 := by norm_num
  by_cases s : 0 ≤ p.x
  · have s' : 0 ≤ L := div_nonneg (by exact_mod_cast s) f.pos.le
    rw [if_pos (by simpa using s), if_pos (by simpa using s), column_is p f, column_is p f]
    have a1 := mul_le_mul_of_nonneg_left c1 s'; have a2 := mul_le_mul_of_nonneg_left c2 s'
    have a3 := mul_le_mul l.2 c3 (by linarith) (by norm_num : (0 : ℝ) ≤ 180)
    refine ⟨by linarith, by linarith, by linarith, ?_⟩
    rintro (z | z)
    · unfold column_with; rw [x0 z]; ring
    · rw [c4 z]
  · have s' : L ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (not_le.1 s).le) f.pos.le
    rw [if_neg (by simpa using s), if_neg (by simpa using s), column_is p f, column_is p f]
    have a1 := mul_le_mul_of_nonpos_left c1 s'; have a2 := mul_le_mul_of_nonpos_left c2 s'
    have a3 := mul_le_mul (by linarith [l.1] : -L ≤ 180) c3 (by linarith) (by norm_num : (0 : ℝ) ≤ 180)
    refine ⟨by linarith, by linarith, by linarith, ?_⟩
    rintro (z | z)
    · unfold column_with; rw [x0 z]; ring
    · rw [c4 z]

/-! ### Whole numbers -/
/-- What a division gives, over the real numbers. -/
theorem floor_is (a b : ℤ) (h : 0 < b) : ((a / b : ℤ) : ℝ) ≤ (a : ℝ) / b ∧ (a : ℝ) / b < ((a / b : ℤ) : ℝ) + 1 := by
  have hb : (0 : ℝ) < b := by exact_mod_cast h
  rw [le_div_iff₀ hb, div_lt_iff₀ hb]
  exact ⟨by exact_mod_cast Int.ediv_mul_le a h.ne', by exact_mod_cast Int.lt_ediv_add_one_mul_self a h⟩
theorem tall_pos (p : Site) (f : Fine p) : 0 < row_whole p := by have := f.up; unfold row_whole; omega
theorem row_is (p : Site) (f : Fine p) : upper_row p = ⌊Asked.row p⌋ ∧ (down_part p : ℝ) / row_whole p = Int.fract (Asked.row p) := by
  have u := f.pos
  have w := tall_pos p f
  have wr : (row_whole p : ℝ) = 2 * p.under := by unfold row_whole; push_cast; ring
  have e : (row_part p : ℝ) / row_whole p = Asked.row p := by rw [wr]; unfold row_part Asked.row Asked.latitude; push_cast; field_simp; ring
  have fl := floor_is (row_part p) (row_whole p) w
  have k : upper_row p = ⌊Asked.row p⌋ := by rw [← e]; exact (Int.floor_eq_iff.2 fl).symm
  refine ⟨k, ?_⟩
  rw [Int.fract, ← k, ← e]; unfold down_part; push_cast; rw [sub_div, mul_div_assoc, div_self (by exact_mod_cast w.ne'), mul_one]
/-- The rests of the bounds. -/
theorem rests (p : Site) (f : Fine p) : (right_low p : ℝ) / column_whole p = (column_low p : ℝ) / column_whole p - left_column p ∧
    (right_high p : ℝ) / column_whole p = (column_high p : ℝ) / column_whole p - left_column p := by
  have w : (column_whole p : ℝ) ≠ 0 := by exact_mod_cast (whole_pos p f).ne'
  unfold right_low right_high; push_cast
  exact ⟨by rw [sub_div, mul_div_assoc, div_self w, mul_one], by rw [sub_div, mul_div_assoc, div_self w, mul_one]⟩
/-- A decided column: both bounds are in the cell of the real one, and inside of it when they are apart. -/
theorem decided (p : Site) (f : Fine p) (o : is_open p = false) : left_column p = ⌊Asked.column p⌋ ∧
    0 ≤ (right_low p : ℝ) / column_whole p ∧ (right_low p : ℝ) / column_whole p ≤ Int.fract (Asked.column p) ∧ Int.fract (Asked.column p) ≤ (right_high p : ℝ) / column_whole p ∧
    (right_high p : ℝ) / column_whole p < 1 ∧ (right_high p : ℝ) / column_whole p - (right_low p : ℝ) / column_whole p ≤ 1 / 10 ^ 30 ∧
    (column_low p = column_high p ∨ 0 < (right_low p : ℝ) / column_whole p) := by
  have w := whole_pos p f
  have wr : (0 : ℝ) < column_whole p := by exact_mod_cast w
  obtain ⟨b1, b2, b3, _⟩ := between p f
  obtain ⟨r1, r2⟩ := rests p f
  have fl : ((left_column p : ℤ) : ℝ) ≤ (column_low p : ℝ) / column_whole p ∧ (column_low p : ℝ) / column_whole p < (left_column p : ℝ) + 1 := floor_is _ _ w
  rw [sub_div] at b3
  have hi : (column_high p : ℝ) / column_whole p < (left_column p : ℝ) + 1 ∧ (column_low p = column_high p ∨ (left_column p : ℝ) < (column_low p : ℝ) / column_whole p) := by
    unfold is_open at o
    rcases lt_or_ge (column_low p) (column_high p) with a | a
    · rw [Bool.and_eq_false_iff, Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not, decide_eq_false_iff_not] at o
      rcases o with o | ⟨o1, o2⟩
      · exact absurd a o
      · refine ⟨by rw [div_lt_iff₀ wr]; exact_mod_cast not_le.1 o2, Or.inr (lt_of_le_of_ne fl.1 fun e => o1 ?_)⟩
        rw [eq_div_iff wr.ne'] at e; exact_mod_cast e
    · have : (column_high p : ℝ) / column_whole p ≤ (column_low p : ℝ) / column_whole p := div_le_div_of_nonneg_right (by exact_mod_cast a) wr.le
      have e : (column_low p : ℝ) / column_whole p = (column_high p : ℝ) / column_whole p := le_antisymm (b1.trans b2) this
      exact ⟨this.trans_lt fl.2, Or.inl (by rw [div_left_inj' wr.ne'] at e; exact_mod_cast e)⟩
  have k : left_column p = ⌊Asked.column p⌋ := (Int.floor_eq_iff.2 ⟨fl.1.trans b1, b2.trans_lt hi.1⟩).symm
  rw [r1, r2, Int.fract, ← k]
  exact ⟨rfl, by linarith [fl.1], by linarith, by linarith, by linarith [hi.1], by linarith, hi.2.imp id fun h => by linarith⟩
theorem open_near (p : Site) (f : Fine p) (o : is_open p = true) : ¬ Asked.exact p ∧ ∃ m : ℤ, |Asked.column p - m| ≤ 1 / 10 ^ 30 := by
  have w := whole_pos p f
  have wr : (0 : ℝ) < column_whole p := by exact_mod_cast w
  obtain ⟨b1, b2, b3, b4⟩ := between p f
  have fl : ((left_column p : ℤ) : ℝ) ≤ (column_low p : ℝ) / column_whole p ∧ (column_low p : ℝ) / column_whole p < (left_column p : ℝ) + 1 := floor_is _ _ w
  rw [sub_div] at b3
  unfold is_open at o
  rw [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff] at o
  refine ⟨fun e => absurd (b4 e) o.1.ne, ?_⟩
  rcases o.2 with h | h
  · refine ⟨left_column p, ?_⟩
    have : (left_column p : ℝ) = (column_low p : ℝ) / column_whole p := by rw [eq_div_iff wr.ne']; exact_mod_cast h
    rw [abs_le]; constructor <;> linarith
  · refine ⟨left_column p + 1, ?_⟩
    have : ((left_column p : ℝ) + 1) ≤ (column_high p : ℝ) / column_whole p := by rw [le_div_iff₀ wr]; exact_mod_cast h
    push_cast; rw [abs_le]; constructor <;> linarith

/-! ### No fraction, by the theorem of Niven -/
theorem cos_no_fraction (y u : ℤ) (h : |(y : ℝ) / u| ≤ 60) (z : (y : ℝ) / u ≠ 0) (s : (y : ℝ) / u ≠ 60) (s' : (y : ℝ) / u ≠ -60) (q : ℚ) : cos (angle y u) ≠ (q : ℝ) := by
  intro e
  have p0 := pi_pos
  have t : |angle y u| = |(y : ℝ) / u| / 180 * π := by unfold angle; rw [abs_mul, abs_of_pos (by positivity : 0 < π / 180)]; ring
  have m := niven_angle_eq (θ := |angle y u|) ⟨|(y : ℚ) / u| / 180, by rw [t]; push_cast; ring⟩ ⟨q, by rw [cos_abs]; exact e⟩
    ⟨abs_nonneg _, by rw [t]; nlinarith [abs_nonneg ((y : ℝ) / u)]⟩
  rw [t] at m
  have r (v : ℝ) (g : |(y : ℝ) / u| / 180 * π = v / 180 * π) : |(y : ℝ) / u| = v := by have := mul_right_cancel₀ p0.ne' g; linarith
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at m
  rcases m with m | m | m | m | m
  · exact z (abs_eq_zero.1 (r 0 (by rw [m]; ring)))
  · have := r 60 (by rw [m]; ring)
    rcases eq_or_eq_neg_of_abs_eq this with g | g
    · exact s g
    · exact s' g
  · have := r 90 (by rw [m]; ring); linarith
  · have := r 120 (by rw [m]; ring); linarith
  · have := r 180 (by rw [m]; ring); linarith
theorem column_no_fraction (p : Site) (f : Fine p) (n : ¬ Asked.exact p) (q : ℚ) : Asked.column p ≠ (q : ℝ) := by
  unfold Asked.exact at n; push Not at n
  obtain ⟨n0, n1, n2, n3⟩ := n
  have n0' : (p.x : ℝ) / p.under ≠ 0 := n0
  intro e
  refine cos_no_fraction p.y p.under f.lat n1 n2 n3 (((q + 1 / 2) / 240 - 180) / ((p.x : ℚ) / p.under)) ?_
  have e' : 240 * (180 + (p.x : ℝ) / p.under * cos (angle p.y p.under)) - 1 / 2 = (q : ℝ) := e
  push_cast; rw [eq_div_iff n0']; linarith
theorem rest_no_fraction (p : Site) (f : Fine p) (n : ¬ Asked.exact p) (q : ℚ) : Int.fract (Asked.column p) ≠ (q : ℝ) := fun e =>
  column_no_fraction p f n (⌊Asked.column p⌋ + q) (by have := Int.floor_add_fract (Asked.column p); push_cast; rw [← e]; exact this.symm)
theorem rest_inside (p : Site) (f : Fine p) (n : ¬ Asked.exact p) : 0 < Int.fract (Asked.column p) :=
  lt_of_le_of_ne (Int.fract_nonneg _) fun e => rest_no_fraction p f n 0 (by push_cast; exact e.symm)
theorem closer (p : Site) (f : Fine p) (n : ¬ Asked.exact p) : ∃ d : ℝ, 0 < d ∧
    ∀ low high : ℝ, low ≤ Asked.column p → Asked.column p ≤ high → high - low < d → (⌊Asked.column p⌋ : ℝ) < low ∧ high < (⌊Asked.column p⌋ : ℝ) + 1 := by
  have a := rest_inside p f n; have b := Int.fract_lt_one (Asked.column p); have c := Int.floor_add_fract (Asked.column p)
  refine ⟨min (Int.fract (Asked.column p)) (1 - Int.fract (Asked.column p)), lt_min a (by linarith), fun low high h1 h2 h3 => ?_⟩
  have := lt_min_iff.1 h3
  exact ⟨by linarith [this.1], by linarith [this.2]⟩
end Pet
