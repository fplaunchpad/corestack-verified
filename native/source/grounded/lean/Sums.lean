import Ground

/-! From the area of a pixel to the area of a class or a watershed: the error of a sum over any number of pixels. -/
open Real
noncomputable section
namespace Ground

/-- A grid in whole numbers of a unit of which a degree has `d`: the west and the north side, and the width and
height of a pixel. Row and column count from 0 at the corner, and can be negative. -/
structure Grid where
  (d left top wide high : ℤ)

/-- The latitude of the north side of a row, as `Row.north` in native/ground/ground_answer.ml. -/
def Grid.north (g : Grid) (r : ℤ) : ℤ := g.top - r * g.high

/-- The row has pixels, and the whole number for the area of each: `Row.fits` and `Row.area` there. -/
def Grid.fits (g : Grid) (r : ℤ) : Prop := Vox.fits g.d (g.north r) (g.north (r + 1)) g.wide
def Grid.area (g : Grid) (r : ℤ) : ℤ := Vox.area g.d (g.north r) (g.north (r + 1)) g.wide

/-- The area on the ellipsoid in square centimetres of the pixel in row `p.1` and column `p.2`: an integral over
the latitudes and longitudes that are its own. -/
def Grid.ground (g : Grid) (p : ℤ × ℤ) : ℝ :=
  pixel g.d (g.north p.1) (g.north (p.1 + 1)) g.wide (angle g.d (g.left + p.2 * g.wide))

/-- The error of the area of any set of pixels is at most 0.5002 cm² for each pixel. -/
theorem set_error (g : Grid) (s : Finset (ℤ × ℤ)) (h : ∀ p ∈ s, g.fits p.1) :
    |∑ p ∈ s, g.ground p - ((∑ p ∈ s, g.area p.1 : ℤ) : ℝ)| ≤ 0.5002 * s.card := by
  push_cast; rw [← Finset.sum_sub_distrib]
  calc _ ≤ ∑ p ∈ s, |g.ground p - (g.area p.1 : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ s, (0.5002 : ℝ) := Finset.sum_le_sum fun p hp => area_within (h p hp) _
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- The sum over the pixels of `n` rows from row `first` on is that of `Sum.area` in grounded_facts.ml: for each row
the number of its pixels times the area of one. The number of all pixels is that of `Sum.pixels`. -/
theorem by_rows (g : Grid) (s : Finset (ℤ × ℤ)) (first : ℤ) (n : ℕ) (h : ∀ p ∈ s, first ≤ p.1 ∧ p.1 < first + n) :
    ∑ p ∈ s, g.area p.1 = ∑ i ∈ Finset.range n, ((s.filter (·.1 = first + i)).card : ℤ) * g.area (first + i) ∧
      s.card = ∑ i ∈ Finset.range n, (s.filter (·.1 = first + i)).card := by
  have hm : ∀ p ∈ s, (p.1 - first).toNat ∈ Finset.range n := fun p hp => by
    have := h p hp; rw [Finset.mem_range]; omega
  have hf (i : ℕ) : s.filter (fun p => (p.1 - first).toNat = i) = s.filter (·.1 = first + i) :=
    Finset.filter_congr fun p hp => by have := h p hp; omega
  constructor
  · rw [← Finset.sum_fiberwise_of_maps_to hm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hf, Finset.sum_congr rfl (g := fun _ => g.area (first + i)) (fun p hp => by rw [(Finset.mem_filter.1 hp).2]),
      Finset.sum_const, nsmul_eq_mul]
  · rw [Finset.card_eq_sum_card_fiberwise hm]
    exact Finset.sum_congr rfl fun i _ => by rw [hf]

/-- The number of the `n` pixels of row `r` from column `col` on that count: `number` in grounded_facts.ml and plane_facts.ml. -/
def number (counts : ℤ → ℤ → Prop) [DecidableRel counts] (r col : ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => number counts r col n + if counts r (col + n) then 1 else 0

/-- For each of the `n` rows from row `row` on, that number times the area of a pixel: `Sum.area` there. -/
def Grid.sum (g : Grid) (counts : ℤ → ℤ → Prop) [DecidableRel counts] (row col : ℤ) (width : ℕ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => g.sum counts row col width n + number counts (row + n) col width * g.area (row + n)

/-- The pixels of the window that count. -/
def those (counts : ℤ → ℤ → Prop) [DecidableRel counts] (row col : ℤ) (height width : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Ico row (row + height) ×ˢ Finset.Ico col (col + width)).filter fun p => counts p.1 p.2

theorem Ico_succ (a : ℤ) (n : ℕ) : Finset.Ico a (a + (n + 1 : ℕ)) = insert (a + n) (Finset.Ico a (a + n)) := by
  ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; push_cast; omega

theorem number_eq (counts : ℤ → ℤ → Prop) [DecidableRel counts] (r col : ℤ) (n : ℕ) :
    number counts r col n = ∑ c ∈ Finset.Ico col (col + n), if counts r c then 1 else 0 := by
  induction n with
  | zero => simp [number]
  | succ n ih => rw [number, ih, Ico_succ, Finset.sum_insert (by simp), add_comm]

/-- The sum of the programs is that of the areas of the pixels that count, each once. -/
theorem sum_those (g : Grid) (counts : ℤ → ℤ → Prop) [DecidableRel counts] (row col : ℤ) (height width : ℕ) :
    g.sum counts row col width height = ∑ p ∈ those counts row col height width, g.area p.1 := by
  rw [those, Finset.sum_filter, Finset.sum_product]
  induction height with
  | zero => simp [Grid.sum]
  | succ n ih =>
    rw [Grid.sum, ih, Ico_succ, Finset.sum_insert (by simp), add_comm, number_eq, Finset.sum_mul]
    congr 1; exact Finset.sum_congr rfl fun c _ => by split <;> simp

/-- So the sum of the programs is within 0.5002 cm² for each pixel of the area on the ellipsoid of the pixels that count. -/
theorem sum_error (g : Grid) (counts : ℤ → ℤ → Prop) [DecidableRel counts] (row col : ℤ) (height width : ℕ)
    (h : ∀ p ∈ those counts row col height width, g.fits p.1) :
    |∑ p ∈ those counts row col height width, g.ground p - (g.sum counts row col width height : ℝ)| ≤
      0.5002 * (those counts row col height width).card := by
  rw [sum_those]; exact set_error g _ h

/-- As a share of the area that is given: when no pixel has less than `least` cm², at most 0.5002 / `least`. -/
theorem set_share (g : Grid) (s : Finset (ℤ × ℤ)) (h : ∀ p ∈ s, g.fits p.1) {least : ℤ} (h0 : 0 < least)
    (hl : ∀ p ∈ s, least ≤ g.area p.1) :
    |∑ p ∈ s, g.ground p - ((∑ p ∈ s, g.area p.1 : ℤ) : ℝ)| ≤ 0.5002 / least * ((∑ p ∈ s, g.area p.1 : ℤ) : ℝ) := by
  have hz : (0 : ℝ) < least := by exact_mod_cast h0
  have hs : (s.card : ℝ) * least ≤ ((∑ p ∈ s, g.area p.1 : ℤ) : ℝ) := by
    have := Finset.card_nsmul_le_sum s (fun p => g.area p.1) least hl
    rw [nsmul_eq_mul] at this; exact_mod_cast this
  calc _ ≤ 0.5002 * (s.card : ℝ) := set_error g s h
    _ = 0.5002 / least * (s.card * least) := by field_simp
    _ ≤ _ := by gcongr

/-- For the pixels of Chintamani, of 965,700 cm² and more, that is less than a millionth. -/
theorem millionth (g : Grid) (s : Finset (ℤ × ℤ)) (h : ∀ p ∈ s, g.fits p.1) (hl : ∀ p ∈ s, 965700 ≤ g.area p.1) :
    |∑ p ∈ s, g.ground p - ((∑ p ∈ s, g.area p.1 : ℤ) : ℝ)| ≤ 0.00000052 * ((∑ p ∈ s, g.area p.1 : ℤ) : ℝ) := by
  have hp : (0 : ℝ) ≤ ((∑ p ∈ s, g.area p.1 : ℤ) : ℝ) := by
    exact_mod_cast Finset.sum_nonneg fun p hp => by linarith [hl p hp]
  exact (set_share g s h (by norm_num) hl).trans (by gcongr; norm_num)
end Ground
