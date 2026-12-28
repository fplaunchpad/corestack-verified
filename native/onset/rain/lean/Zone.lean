import Results
import ZoneDefs

/-! What `amount` and `more` of zone_area.ml are. `Vox.amount` and `Vox.more` are those functions, written in Lean by the translator of native/overlaps, and the
theorems lean on what is proved there of `Vox.shared`. -/
set_option linter.all false
namespace Zone
noncomputable section
open Classical MeasureTheory Set
open Vox Shapes

/-- The outline in degrees: a corner of the program has whole numbers of 1 / (40 u) of a degree. -/
def inDeg (u : ℤ) (o : List (List (List Corner))) : List (List (List Pt)) := o.map (List.map (List.map fun c => ((c.x : ℝ) / (40 * u), (c.y : ℝ) / (40 * u))))
/-- The points of the outline: those that are in at least one part, where a part has an odd number of rings with the point, and a ring has the point when the ray
to the east crosses an odd number of its sides. -/
def outline (u : ℤ) (o : List (List (List Corner))) : Set Pt := {p | InShape p (inDeg u o)}
/-- The points between the four sides of a box, with the sides. -/
def box (v west south east north : ℤ) : Set Pt := {p | ((west : ℝ) / v ≤ p.1 ∧ p.1 ≤ (east : ℝ) / v) ∧ ((south : ℝ) / v ≤ p.2 ∧ p.2 ≤ (north : ℝ) / v)}

theorem ring_map (k : ℤ) : ∀ r : List Corner, larger_ring k r = r.map fun c => ⟨k * c.x, k * c.y⟩
  | [] => rfl
  | c :: r => by simp [larger_ring, ring_map k r]
theorem part_map (k : ℤ) : ∀ r : List (List Corner), larger_part k r = r.map (List.map fun c => ⟨k * c.x, k * c.y⟩)
  | [] => rfl
  | c :: r => by simp [larger_part, part_map k r, ring_map]
theorem shape_map (k : ℤ) : ∀ r : List (List (List Corner)), larger_shape k r = r.map (List.map (List.map fun c => ⟨k * c.x, k * c.y⟩))
  | [] => rfl
  | c :: r => by simp [larger_shape, shape_map k r, part_map]

theorem outline_points {u v : ℤ} (hu : 0 < u) (hv : 0 < v) (o : List (List (List Corner))) : points (2 * (u * v)) (larger_shape (5 * v) o) = outline u o := by
  have hu' : (u : ℝ) ≠ 0 := by exact_mod_cast hu.ne'
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  have h : inDegrees (2 * (u * v)) (larger_shape (5 * v) o) = inDeg u o := by
    unfold inDegrees inDeg; rw [shape_map, List.map_map]
    congr 1; funext p; simp only [Function.comp, List.map_map]
    congr 1; funext r; simp only [Function.comp, List.map_map]
    congr 1; funext c; simp only [Function.comp, degrees]; push_cast
    ext <;> · simp only []; field_simp; ring
  unfold points outline; rw [h]

theorem box_points {u v west south east north : ℤ} (hu : 0 < u) (hv : 0 < v) (h1 : west ≤ east) (h2 : south ≤ north) :
    points (2 * (u * v)) (sides_at (200 * u * west) (200 * u * south) (200 * u * east) (200 * u * north)) =
      Ico ((west : ℝ) / v) (east / v) ×ˢ Ico ((south : ℝ) / v) (north / v) := by
  have hu' : (u : ℝ) ≠ 0 := by exact_mod_cast hu.ne'
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  have e : ∀ a : ℤ, ((200 * u * a : ℤ) : ℝ) / (100 * ((2 * (u * v) : ℤ) : ℝ)) = a / v := by intro a; push_cast; field_simp; ring
  have b : sides_at (200 * u * west) (200 * u * south) (200 * u * east) (200 * u * north) = box4 (200 * u * west) (200 * u * east) (200 * u * south) (200 * u * north) := rfl
  rw [b, points_box (by positivity) (by nlinarith) (by nlinarith), e, e, e, e]

/-- With `degrees` the strips add up to the area of the whole set. -/
theorem whole {S : Set Pt} (fin : volume S ≠ ⊤) (hS : MeasurableSet S) : ∑' j : ℤ, 100000 * (cell .degrees j : ℝ) * (volume (S ∩ band j)).toReal = 100000 * (volume S).toReal := by
  have mb : ∀ j, MeasurableSet (band j) := fun j => (measurableSet_le measurable_const measurable_snd).inter (measurableSet_lt measurable_snd measurable_const)
  have dis : Pairwise (Function.onFun Disjoint fun j : ℤ => S ∩ band j) := by
    intro i j hij; refine disjoint_left.2 fun p hp hq => hij ?_
    obtain ⟨-, a, b⟩ := hp; obtain ⟨-, c, d⟩ := hq
    have h1 : (i : ℝ) < j + 1 := by linarith
    have h2 : (j : ℝ) < i + 1 := by linarith
    have h3 : i < j + 1 := by exact_mod_cast h1
    have h4 : j < i + 1 := by exact_mod_cast h2
    omega
  have all : S = ⋃ j : ℤ, S ∩ band j := by
    ext p; simp only [mem_iUnion, mem_inter_iff]
    refine ⟨fun h => ⟨⌊p.2 * 100⌋, h, ?_, ?_⟩, fun ⟨_, h, _⟩ => h⟩
    · have := Int.floor_le (p.2 * 100); linarith
    · have := Int.lt_floor_add_one (p.2 * 100); linarith
  have sum : volume S = ∑' j : ℤ, volume (S ∩ band j) := by
    conv_lhs => rw [all]
    exact measure_iUnion dis fun j => hS.inter (mb j)
  simp only [cell_degrees, Int.cast_one, mul_one, tsum_mul_left]
  rw [sum, ENNReal.tsum_toReal_eq fun j => ne_top_of_le_ne_top fin (measure_mono inter_subset_left)]

/-- **The amount is the area.** For every outline and every box that is not turned round, `amount` is 100,000 times the area in square degrees, in the sense of
Lebesgue, of the points that are in the outline and in the box. Its denominator is above 0. -/
theorem amount_is_area {u v west south east north : ℤ} (hu : 0 < u) (hv : 0 < v) (h1 : west ≤ east) (h2 : south ≤ north) (o : List (List (List Corner))) :
    Good (amount u v o west south east north) ∧
      val (amount u v o west south east north) = 100000 * (volume (outline u o ∩ box v west south east north)).toReal := by
  have hw : (0 : ℤ) < 2 * (u * v) := by positivity
  obtain ⟨g, h⟩ := shared_is_area .degrees hw (larger_shape (5 * v) o) (sides_at (200 * u * west) (200 * u * south) (200 * u * east) (200 * u * north))
  refine ⟨g, h.trans ?_⟩
  change ∑' j : ℤ, 100000 * (cell .degrees j : ℝ) * (volume ((points _ _ ∩ points _ _) ∩ band j)).toReal = _
  rw [whole (ne_top_of_le_ne_top (points_finite hw _) (measure_mono inter_subset_left)) ((points_measurable hw _).inter (points_measurable hw _)),
    outline_points hu hv, box_points hu hv h1 h2]
  have e : box v west south east north = Icc ((west : ℝ) / v) (east / v) ×ˢ Icc ((south : ℝ) / v) (north / v) := by ext p; simp only [box, mem_setOf_eq, mem_prod, mem_Icc]
  have a : (Ico ((west : ℝ) / v) (east / v) ×ˢ Ico ((south : ℝ) / v) (north / v) : Set Pt) =ᵐ[volume] Icc ((west : ℝ) / v) (east / v) ×ˢ Icc ((south : ℝ) / v) (north / v) := by
    rw [Measure.volume_eq_prod]; exact Measure.set_prod_ae_eq Ico_ae_eq_Icc Ico_ae_eq_Icc
  rw [e, measure_congr (Filter.EventuallyEq.rfl.inter a)]

/-- `more` compares the values of two fractions. -/
theorem more_iff {a b : Fraction} (ha : Good a) (hb : Good b) : more a b = true ↔ val b < val a := by
  have ha' : (0 : ℝ) < a.d := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b.d := by exact_mod_cast hb
  unfold more val; rw [decide_eq_true_iff, div_lt_div_iff₀ hb' ha']; exact_mod_cast Iff.rfl

/-- **One box shares more than another** exactly when the area of the points in both is larger. -/
theorem more_is_larger {u v w s e n w' s' e' n' : ℤ} (hu : 0 < u) (hv : 0 < v) (h1 : w ≤ e) (h2 : s ≤ n) (h1' : w' ≤ e') (h2' : s' ≤ n') (o : List (List (List Corner))) :
    more (amount u v o w s e n) (amount u v o w' s' e' n') = true ↔ volume (outline u o ∩ box v w' s' e' n') < volume (outline u o ∩ box v w s e n) := by
  obtain ⟨g, h⟩ := amount_is_area hu hv h1 h2 o; obtain ⟨g', h'⟩ := amount_is_area hu hv h1' h2' o
  have fin : ∀ a b c d : ℤ, volume (outline u o ∩ box v a b c d) ≠ ⊤ := fun a b c d => by
    refine ne_top_of_le_ne_top ?_ (measure_mono inter_subset_left)
    rw [← outline_points hu hv o]; exact points_finite (by positivity) _
  rw [more_iff g g', h, h', ← ENNReal.toReal_lt_toReal (fin _ _ _ _) (fin _ _ _ _)]
  constructor <;> intro h <;> linarith

/-- **A box shares something** exactly when the points in both have an area above 0. A border alone has none. -/
theorem more_than_zero {u v w s e n : ℤ} (hu : 0 < u) (hv : 0 < v) (h1 : w ≤ e) (h2 : s ≤ n) (o : List (List (List Corner))) :
    more (amount u v o w s e n) zero = true ↔ 0 < volume (outline u o ∩ box v w s e n) := by
  obtain ⟨g, h⟩ := amount_is_area hu hv h1 h2 o
  have fin : volume (outline u o ∩ box v w s e n) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono inter_subset_left)
    rw [← outline_points hu hv o]; exact points_finite (by positivity) _
  rw [more_iff g zero_good, zero_val, h]
  constructor
  · intro h; exact (ENNReal.toReal_pos_iff.1 (by linarith)).1
  · intro h; have := ENNReal.toReal_pos h.ne' fin; linarith

end
end Zone

#print axioms Zone.amount_is_area
#print axioms Zone.more_iff
#print axioms Zone.more_is_larger
#print axioms Zone.more_than_zero
