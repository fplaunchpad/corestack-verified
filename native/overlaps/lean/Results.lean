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
#print axioms Shapes.ground_union
#print axioms Shapes.rectangle_area
#print axioms Shapes.shared_comm
#print axioms Shapes.shared_self
#print axioms Shapes.shared_nonneg
#print axioms Shapes.shared_le
#print axioms Shapes.shared_and_rest
