/-! What check.py asks for, word for word. A theorem of the same name that says less does not fit here. -/
open Ground
-- What the statements speak of.
example (g : Grid) (r : ℤ) : g.north r = g.top - r * g.high := rfl
example (g : Grid) (r : ℤ) : g.fits r = Vox.fits g.d (g.top - r * g.high) (g.top - (r + 1) * g.high) g.wide := rfl
example (g : Grid) (r : ℤ) : g.area r = Vox.area g.d (g.top - r * g.high) (g.top - (r + 1) * g.high) g.wide := rfl
example (g : Grid) (r c : ℤ) : g.ground (r, c) =
    pixel g.d (g.top - r * g.high) (g.top - (r + 1) * g.high) g.wide (angle g.d (g.left + c * g.wide)) := rfl
example (counts : ℤ → ℤ → Prop) [DecidableRel counts] (row col r c : ℤ) (height width : ℕ) :
    (r, c) ∈ those counts row col height width ↔
      ((row ≤ r ∧ r < row + height) ∧ col ≤ c ∧ c < col + width) ∧ counts r c := by simp [those]
example (counts : ℤ → ℤ → Prop) [DecidableRel counts] (r col : ℤ) (n : ℕ) : number counts r col 0 = 0 ∧
    number counts r col (n + 1) = number counts r col n + if counts r (col + n) then 1 else 0 := ⟨rfl, rfl⟩
example (g : Grid) (counts : ℤ → ℤ → Prop) [DecidableRel counts] (row col : ℤ) (width n : ℕ) :
    g.sum counts row col width 0 = 0 ∧ g.sum counts row col width (n + 1) =
      g.sum counts row col width n + number counts (row + n) col width * g.area (row + n) := ⟨rfl, rfl⟩
-- The statements.
example : ∀ (g : Grid) (s : Finset (ℤ × ℤ)), (∀ p ∈ s, g.fits p.1) →
    |∑ p ∈ s, g.ground p - ((∑ p ∈ s, g.area p.1 : ℤ) : ℝ)| ≤ 0.5002 * s.card := set_error
example : ∀ (g : Grid) (s : Finset (ℤ × ℤ)) (first : ℤ) (n : ℕ), (∀ p ∈ s, first ≤ p.1 ∧ p.1 < first + n) →
    ∑ p ∈ s, g.area p.1 = ∑ i ∈ Finset.range n, ((s.filter (·.1 = first + i)).card : ℤ) * g.area (first + i) ∧
      s.card = ∑ i ∈ Finset.range n, (s.filter (·.1 = first + i)).card := by_rows
example : ∀ (g : Grid) (counts : ℤ → ℤ → Prop) [DecidableRel counts] (row col : ℤ) (height width : ℕ),
    g.sum counts row col width height = ∑ p ∈ those counts row col height width, g.area p.1 := sum_those
example : ∀ (g : Grid) (counts : ℤ → ℤ → Prop) [DecidableRel counts] (row col : ℤ) (height width : ℕ),
    (∀ p ∈ those counts row col height width, g.fits p.1) →
    |∑ p ∈ those counts row col height width, g.ground p - (g.sum counts row col width height : ℝ)| ≤
      0.5002 * (those counts row col height width).card := sum_error
example : ∀ (g : Grid) (s : Finset (ℤ × ℤ)), (∀ p ∈ s, g.fits p.1) → ∀ {least : ℤ}, 0 < least → (∀ p ∈ s, least ≤ g.area p.1) →
    |∑ p ∈ s, g.ground p - ((∑ p ∈ s, g.area p.1 : ℤ) : ℝ)| ≤ 0.5002 / least * ((∑ p ∈ s, g.area p.1 : ℤ) : ℝ) := set_share
example : ∀ (g : Grid) (s : Finset (ℤ × ℤ)), (∀ p ∈ s, g.fits p.1) → (∀ p ∈ s, 965700 ≤ g.area p.1) →
    |∑ p ∈ s, g.ground p - ((∑ p ∈ s, g.area p.1 : ℤ) : ℝ)| ≤ 0.00000052 * ((∑ p ∈ s, g.area p.1 : ℤ) : ℝ) := millionth
