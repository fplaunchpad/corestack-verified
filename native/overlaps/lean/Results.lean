import Cells
import Layer

/-! What the program rests on, each statement by itself. `Vox.area`, `Vox.shared`, `Vox.measure`, `Vox.pixels`, `Vox.sound`,
`Vox.sound_pixels` and `Vox.shape_in` are the functions of area_spec.ml. -/
set_option linter.all false
namespace Shapes
noncomputable section
open Classical MeasureTheory Set
open Vox

/-! ## The words -/

theorem all_near {α : Type} (P : α → Prop) (Q : ℝ → α → Prop) : ∀ l : List α, (∀ a ∈ l, ∃ d > 0, ∀ e, 0 < e → e < d → (P a ↔ Q e a)) →
    ∃ d > 0, ∀ e, 0 < e → e < d → l.countP (fun a => P a) = l.countP (fun a => Q e a)
  | [], _ => ⟨1, one_pos, fun _ _ _ => rfl⟩
  | a :: l, h => by
    obtain ⟨d1, p1, h1⟩ := h a (by simp); obtain ⟨d2, p2, h2⟩ := all_near P Q l (fun b hb => h b (by simp [hb]))
    refine ⟨min d1 d2, lt_min p1 p2, fun e e0 e1 => ?_⟩
    have a1 := h1 e e0 (e1.trans_le (min_le_left _ _)); have a2 := h2 e e0 (e1.trans_le (min_le_right _ _))
    simp only [List.countP_cons, a2, a1]

/-- A point on no side is in a ring when the ray to the east from slightly further north crosses an odd number of sides, none in a corner. -/
theorem in_ring_by_rays {p : Pt} {ring : List Pt} (h : ∀ s ∈ pairs ring, ¬ OnSide p s.1 s.2) :
    ∃ d > 0, ∀ e, 0 < e → e < d → (InRing p ring ↔ Odd ((pairs ring).countP fun s => CrossesInside (p.1, p.2 + e) s.1 s.2)) := by
  obtain ⟨d, d0, hd⟩ := all_near (fun s : Pt × Pt => Crosses p s.1 s.2) (fun e s => CrossesInside (p.1, p.2 + e) s.1 s.2) (pairs ring) fun s hs => crosses_north (h s hs)
  exact ⟨d, d0, fun e e0 e1 => by unfold InRing; rw [hd e e0 e1]⟩

/-- What the program checks of a shape is what the theorems ask for. -/
theorem in_range {u : ℤ} {w : List (List (List Corner))} (h : shape_in u 6000 w = true) : Between u w := by
  have rings : ∀ r, ring_in u 6000 r = true → ∀ c ∈ r, -6000 * u ≤ c.y ∧ c.y ≤ 6000 * u := by
    intro r; induction r with
    | nil => simp
    | cons a r ih =>
      intro h c hc; simp only [ring_in, corner_in, Bool.and_eq_true, decide_eq_true_iff] at h
      rcases List.mem_cons.1 hc with rfl | hc
      · obtain ⟨h, -⟩ := h; constructor <;> omega
      · exact ih h.2 c hc
  have parts : ∀ q, Vox.part_in u 6000 q = true → ∀ r ∈ q, ring_in u 6000 r = true := by
    intro q; induction q with
    | nil => simp
    | cons a q ih => intro h r hr; simp only [Vox.part_in, Bool.and_eq_true] at h; rcases List.mem_cons.1 hr with rfl | hr; exacts [h.1, ih h.2 r hr]
  have shapes : ∀ w, shape_in u 6000 w = true → ∀ q ∈ w, Vox.part_in u 6000 q = true := by
    intro w; induction w with
    | nil => simp
    | cons a w ih => intro h r hr; simp only [shape_in, Bool.and_eq_true] at h; rcases List.mem_cons.1 hr with rfl | hr; exacts [h.1, ih h.2 r hr]
  exact fun q hq r hr => rings r (parts q (shapes w h q hq) r hr)

/-! ## The areas -/

theorem area_is_area (s : Surface) {u : ℤ} (hu : 0 < u) (w : List (List (List Corner))) :
    Good (Vox.area s u w) ∧ val (Vox.area s u w) = ∑' j : ℤ, 100000 * (cell s j : ℝ) * (volume ({p | InShape p (inDegrees u w)} ∩ {p | (j : ℝ) / 100 ≤ p.2 ∧ p.2 < ((j : ℝ) + 1) / 100})).toReal :=
  area_ok s hu w

theorem shared_is_area (s : Surface) {u : ℤ} (hu : 0 < u) (w r : List (List (List Corner))) :
    Good (Vox.shared s u w r) ∧ val (Vox.shared s u w r) =
      ∑' j : ℤ, 100000 * (cell s j : ℝ) * (volume (({p | InShape p (inDegrees u w)} ∩ {p | InShape p (inDegrees u r)}) ∩ {p | (j : ℝ) / 100 ≤ p.2 ∧ p.2 < ((j : ℝ) + 1) / 100})).toReal :=
  shared_ok s hu w r

/-! ## What the program takes as given -/

theorem measures_are_sound (s : Surface) {u : ℤ} (hu : 0 < u) {w : List (List (List Corner))} (h : shape_in u 6000 w = true) (layer : List Polygon) :
    sound (measure s u w layer) = true := measure_sound s hu (in_range h) layer
theorem pixels_are_sound (s : Surface) {u : ℤ} (hu : 0 < u) {w : List (List (List Corner))} (h : shape_in u 6000 w = true) {g : Grid} (h1 : 0 < g.wide) (h2 : 0 < g.high) :
    sound_pixels (Vox.area s u w) (pixels s u w g) = true := pixels_sound s hu (in_range h) h1 h2

/-! ## Degrees, a cell of the table, and places in the list -/

/-- In degrees every strip counts the same, wherever it is. -/
theorem cell_degrees (j : ℤ) : cell .degrees j = 1 := by simp [cell]

/-- So with `degrees` the area is 100,000 times that in square degrees, and shares are shares of square degrees. -/
theorem area_in_degrees {u : ℤ} (hu : 0 < u) (w : List (List (List Corner))) :
    val (Vox.area .degrees u w) = 100000 * (volume {p | InShape p (inDegrees u w)}).toReal := by
  rw [area_is_area .degrees hu w |>.2]
  change ∑' j : ℤ, 100000 * (cell .degrees j : ℝ) * (volume (points u w ∩ band j)).toReal = 100000 * (volume (points u w)).toReal
  have fin := points_finite hu w
  have mb : ∀ j, MeasurableSet (band j) := fun j => (measurableSet_le measurable_const measurable_snd).inter (measurableSet_lt measurable_snd measurable_const)
  have dis : Pairwise (Function.onFun Disjoint fun j : ℤ => points u w ∩ band j) := by
    intro i j hij; refine disjoint_left.2 fun p hp hq => hij ?_
    obtain ⟨-, a, b⟩ := hp; obtain ⟨-, c, d⟩ := hq
    have h1 : (i : ℝ) < j + 1 := by linarith
    have h2 : (j : ℝ) < i + 1 := by linarith
    have h3 : i < j + 1 := by exact_mod_cast h1
    have h4 : j < i + 1 := by exact_mod_cast h2
    omega
  have all : points u w = ⋃ j : ℤ, points u w ∩ band j := by
    ext p; simp only [mem_iUnion, mem_inter_iff]
    refine ⟨fun h => ⟨⌊p.2 * 100⌋, h, ?_, ?_⟩, fun ⟨_, h, _⟩ => h⟩
    · have := Int.floor_le (p.2 * 100); linarith
    · have := Int.lt_floor_add_one (p.2 * 100); linarith
  have sum : volume (points u w) = ∑' j : ℤ, volume (points u w ∩ band j) := by
    conv_lhs => rw [all]
    exact measure_iUnion dis fun j => (points_measurable hu w).inter (mb j)
  simp only [cell_degrees, Int.cast_one, mul_one, tsum_mul_left]
  rw [sum, ENNReal.tsum_toReal_eq fun j => ne_top_of_le_ne_top fin (measure_mono inter_subset_left)]

/-- A box of 1/1000 by 1/100 degree that fills a strip from south to north has the area of that box on the ellipsoid in
square centimetres, to within a half. Here `u` is ten times `v`, and `x` is any western border. -/
theorem box_on_the_ellipsoid {v : ℤ} (hv : 0 < v) {j : ℤ} (h1 : -6000 ≤ j) (h2 : j < 6000) (x : ℤ) (l : ℝ) :
    |10000 * Ground.surface Ground.radius (Ground.ecc Ground.flattening) (Ground.angle 100 j) (Ground.angle 100 (j + 1)) l (l + Ground.angle 1000 1)
      - val (Vox.area .steps (10 * v) (box4 x (x + v) (j * (10 * v)) ((j + 1) * (10 * v))))| ≤ 1 / 2 := by
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  have e : val (Vox.area .steps (10 * v) (box4 x (x + v) (j * (10 * v)) ((j + 1) * (10 * v)))) = cell .steps j := by
    rw [rectangle_area .steps (by omega) (by omega) (by nlinarith) le_rfl le_rfl]; push_cast; field_simp; ring
  rw [e]; exact (cell_nearest h1 h2 l).1

/-- The ellipsoid is WGS 84: the equatorial radius in metres and one over the flattening. The definition has the same
numbers, the radius in centimetres and the other one in thousand millionths. -/
theorem constants_of_wgs84 : Ground.radius = 6378137 ∧ 1 / Ground.flattening = 298.257223563 ∧ Ground.Vox.radius = 6378137 * 100 ∧ Ground.Vox.flat = 298257223563 := by
  refine ⟨rfl, ?_, rfl, rfl⟩; norm_num [Ground.flattening]

/-- **Polygons one by one.** From the place `i` on, the region of the key `k` is the polygon at the place `k` of the list
when its number is at least `least`, and nothing otherwise. -/
theorem place_region (u least k : ℤ) (hk : 0 < k) : ∀ (l : List Polygon) (i : ℤ), 0 < i →
    regionOf u (by_position least i l) k = {p | i ≤ k ∧ ∃ q, l[(k - i).toNat]? = some q ∧ least ≤ q.key ∧ p ∈ points u q.parts}
  | [], i, _ => by ext p; simp [by_position, regionOf]
  | q :: l, i, hi => by
    have ih := place_region u least k hk l (i + 1) (by omega)
    ext p; have ih := Set.ext_iff.1 ih p
    simp only [regionOf, mem_setOf_eq] at ih ⊢
    rw [by_position]; simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left, ih, decide_eq_true_eq]
    rcases lt_trichotomy i k with h | h | h
    · have e : (k - i).toNat = (k - (i + 1)).toNat + 1 := by omega
      rw [e, List.getElem?_cons_succ]
      constructor
      · rintro (⟨a, -⟩ | ⟨-, b⟩)
        · split at a <;> omega
        · exact ⟨h.le, b⟩
      · rintro ⟨-, b⟩; exact Or.inr ⟨by omega, b⟩
    · subst h; simp only [sub_self, Int.toNat_zero, List.getElem?_cons_zero, Option.some.injEq, exists_eq_left', le_refl, true_and]
      constructor
      · rintro (⟨a, b⟩ | ⟨a, -⟩)
        · split at a
          · omega
          · exact ⟨by omega, b⟩
        · omega
      · rintro ⟨a, b⟩; exact Or.inl ⟨by rw [if_neg (by omega)], b⟩
    · constructor
      · rintro (⟨a, -⟩ | ⟨a, -⟩)
        · split at a <;> omega
        · omega
      · rintro ⟨a, -⟩; omega

end
end Shapes

#print axioms Shapes.in_ring_by_rays
#print axioms Shapes.in_range
#print axioms Shapes.area_is_area
#print axioms Shapes.shared_is_area
#print axioms Shapes.cell_nearest
#print axioms Shapes.measure_ok
#print axioms Shapes.double_iff
#print axioms Shapes.pixels_ok
#print axioms Shapes.measures_are_sound
#print axioms Shapes.pixels_are_sound
#print axioms Shapes.cell_degrees
#print axioms Shapes.area_in_degrees
#print axioms Shapes.box_on_the_ellipsoid
#print axioms Shapes.constants_of_wgs84
#print axioms Shapes.place_region
#print axioms Shapes.ground_union
#print axioms Shapes.rectangle_area
#print axioms Shapes.shared_comm
#print axioms Shapes.shared_self
#print axioms Shapes.shared_nonneg
#print axioms Shapes.shared_le
#print axioms Shapes.shared_and_rest
