import WideDefs
import Strips
import Mathlib.Analysis.Convex.Hull

/-! What has to be proved of wide_spec.ml, in the words of section 4 of rule_3.md. `Vox.region_of`, `Vox.place_in`, `Vox.line_in` and `Vox.area_in` are the functions of
that file. The words of an outline, `Shapes.InShape`, `Shapes.shape`, `Shapes.pairs` and so on, are those of native/overlaps. A position is a pair of numbers of units. -/

/-! ## The words of the rule -/

/-- The largest whole number that is at most `x` + 1/2. -/
noncomputable def Asked.nearest (x : ℝ) : ℤ := ⌊x + 1 / 2⌋
/-- The corner with the number `j` on the circle with the radius `m`. -/
noncomputable def Asked.arc (m n j : ℤ) : Shapes.Pt := (Asked.nearest (m * ((n ^ 2 - j ^ 2) / (n ^ 2 + j ^ 2))), Asked.nearest (m * (2 * n * j / (n ^ 2 + j ^ 2))))
/-- A turn of 90 degrees. -/
noncomputable def Asked.turn (p : Shapes.Pt) : Shapes.Pt := (-p.2, p.1)
/-- D of the rule. -/
noncomputable def Asked.Margin (m n : ℤ) : Set Shapes.Pt := convexHull ℝ {p | ∃ j, 0 ≤ j ∧ j < n ∧ (p = Asked.arc m n j ∨ p = Asked.turn (Asked.arc m n j) ∨ p = Asked.turn (Asked.turn (Asked.arc m n j)) ∨ p = Asked.turn (Asked.turn (Asked.turn (Asked.arc m n j))))}
/-- `s` is an edge of the outline `o`: the edges of a ring go from each corner to the next one, and from the last to the first. -/
noncomputable def Asked.IsEdge (s : Vox.Corner × Vox.Corner) (o : List (List (List Vox.Corner))) : Prop := ∃ part ∈ o, ∃ ring ∈ part, s ∈ Shapes.pairs ring
/-- The wide outline. -/
noncomputable def Asked.Wide (m n : ℤ) (o : List (List (List Vox.Corner))) : Set Shapes.Pt :=
  {p | Shapes.InShape p (Shapes.shape o) ∨ 0 < m ∧ ∃ s, Asked.IsEdge s o ∧ ∃ q ∈ segment ℝ (Shapes.cast s.1) (Shapes.cast s.2), p - q ∈ Asked.Margin m n}

/-- The neighbours in a part of a ridge. -/
noncomputable def Asked.next (w : List Vox.Corner) : List (Vox.Corner × Vox.Corner) := w.zip w.tail
/-- The point that is `t` of the way from the one corner to the other. -/
noncomputable def Asked.onWay (s : Vox.Corner × Vox.Corner) (t : ℝ) : Shapes.Pt := (1 - t) • Shapes.cast s.1 + t • Shapes.cast s.2
/-- A piece of the edge `s` with a length above 0 is in `W`. -/
noncomputable def Asked.SomeIn (s : Vox.Corner × Vox.Corner) (W : Set Shapes.Pt) : Prop := s.1 ≠ s.2 ∧ ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ ∀ t, a ≤ t → t ≤ b → Asked.onWay s t ∈ W

/-! ## The statements -/

def Asked.place_right : Prop := ∀ (m n : ℤ) (o : List (List (List Vox.Corner))) (c : Vox.Corner), 0 < n → (Vox.place_in (Vox.region_of m n o) c = true ↔ Shapes.cast c ∈ Asked.Wide m n o)
def Asked.line_right : Prop := ∀ (m n : ℤ) (o : List (List (List Vox.Corner))) (l : List (List Vox.Corner)), 0 < n →
  (Vox.line_in (Vox.region_of m n o) l = true ↔ ∃ w ∈ l, ∃ s ∈ Asked.next w, Asked.SomeIn s (Asked.Wide m n o))
/-- A hundredth of a degree has `u` units. The sum over the strips of latitude is that of native/overlaps. -/
def Asked.area_right : Prop := ∀ (m n u : ℤ) (o w : List (List (List Vox.Corner))), 0 < n → 0 < u → (∀ part ∈ w, ∀ ring ∈ part, ∀ c ∈ ring, -6000 * u ≤ c.y ∧ c.y ≤ 6000 * u) →
  Shapes.Good (Vox.area_in (Vox.region_of m n o) u w) ∧ 0 ≤ Shapes.val (Vox.area_in (Vox.region_of m n o) u w) ∧
    Shapes.val (Vox.area_in (Vox.region_of m n o) u w) = Shapes.ground (fun j => Vox.cell .steps j) {p | Shapes.InShape p (Shapes.inDegrees u w) ∧ (100 * (u : ℝ)) • p ∈ Asked.Wide m n o}
/-- A larger margin takes no point away. -/
def Asked.larger_margin : Prop := ∀ (m k n : ℤ) (o : List (List (List Vox.Corner))), 0 < n → m ≤ k → Asked.Wide m n o ⊆ Asked.Wide k n o
/-- A point that is away from a point of the outline's edges by the whole margin, to the east, north, west or south, is in. -/
def Asked.whole_margin : Prop := ∀ (m n : ℤ) (o : List (List (List Vox.Corner))) (s : Vox.Corner × Vox.Corner) (q : Shapes.Pt), 0 < n → 0 < m → Asked.IsEdge s o → q ∈ segment ℝ (Shapes.cast s.1) (Shapes.cast s.2) →
  q + ((m : ℝ), (0 : ℝ)) ∈ Asked.Wide m n o ∧ q + ((0 : ℝ), (m : ℝ)) ∈ Asked.Wide m n o ∧ q - ((m : ℝ), (0 : ℝ)) ∈ Asked.Wide m n o ∧ q - ((0 : ℝ), (m : ℝ)) ∈ Asked.Wide m n o
/-- Without a margin a point is in when it is in the outline, whatever `n` is, and the area is the one that native/overlaps shares out. -/
def Asked.no_margin : Prop := ∀ (m n : ℤ) (o : List (List (List Vox.Corner))), m ≤ 0 → Asked.Wide m n o = {p | Shapes.InShape p (Shapes.shape o)}
def Asked.no_margin_area : Prop := ∀ (m n u : ℤ) (o w : List (List (List Vox.Corner))), m ≤ 0 → 0 < n → 0 < u → (∀ part ∈ w, ∀ ring ∈ part, ∀ c ∈ ring, -6000 * u ≤ c.y ∧ c.y ≤ 6000 * u) →
  Shapes.val (Vox.area_in (Vox.region_of m n o) u w) = Shapes.val (Vox.shared .steps u w o)
/-- A larger margin never makes an area smaller, and no area is larger than that of the whole polygon. -/
def Asked.larger_margin_area : Prop := ∀ (m k n u : ℤ) (o w : List (List (List Vox.Corner))), m ≤ k → 0 < n → 0 < u → (∀ part ∈ w, ∀ ring ∈ part, ∀ c ∈ ring, -6000 * u ≤ c.y ∧ c.y ≤ 6000 * u) →
  Shapes.val (Vox.area_in (Vox.region_of m n o) u w) ≤ Shapes.val (Vox.area_in (Vox.region_of k n o) u w) ∧ Shapes.val (Vox.area_in (Vox.region_of k n o) u w) ≤ Shapes.val (Vox.area .steps u w)
