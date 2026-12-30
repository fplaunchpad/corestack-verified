import Asked
import Once
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Prod.Lex

/-! From the words of edge_plain.ml to the segments of the plane, and the two results. -/
set_option linter.all false
namespace Same
open Plane

/-- The point for which a location stands, the segment of an edge, and that of an edge of an outline. -/
def pt (w : Edge_plain.location) : Pt := ((w.x_ : ℚ) / w.n_, (w.y_ : ℚ) / w.n_)
def seg (a : Edge_spec.arrow) : Seg := (pt (Edge_plain.spot_of a.from_), pt (Edge_plain.spot_of a.to_))
def side (e : Shape_spec.edge) : Seg := (((e.a.x : ℚ), (e.a.y : ℚ)), ((e.b.x : ℚ), (e.b.y : ℚ)))

theorem whole (d : ℤ) : 0 < Edge_plain.whole_of d := by unfold Edge_plain.whole_of; split_ifs with h <;> simp_all
theorem spot_pos (p : Edge_spec.point) : 0 < (Edge_plain.spot_of p).n_ := whole _
theorem right_pos {w : Edge_plain.location} (h : w.right) : 0 < w.n_ := by simpa [Sort_laws.height_spot.right] using h

/-- The edge and the point (x, y) are `c` times the segment and the point `p`. -/
structure Times (c : ℚ) (e : Shape_spec.edge) (x y : ℤ) (s : Seg) (p : Pt) : Prop where
  pos : 0 < c
  ax : (e.a.x : ℚ) = c * s.1.1
  ay : (e.a.y : ℚ) = c * s.1.2
  bx : (e.b.x : ℚ) = c * s.2.1
  yb : (e.b.y : ℚ) = c * s.2.2
  px : (x : ℚ) = c * p.1
  py : (y : ℚ) = c * p.2
theorem laid_times (a : Edge_spec.arrow) {w : Edge_plain.location} (hw : 0 < w.n_) :
    ∃ c, Times c (Edge_plain.laid_out a w).edge_ (Edge_plain.laid_out a w).at_.x (Edge_plain.laid_out a w).at_.y (seg a) (pt w) := by
  have h1 := spot_pos a.from_; have h2 := spot_pos a.to_
  have i : (0 : ℚ) < (Edge_plain.spot_of a.from_).n_ := by exact_mod_cast h1
  have j : (0 : ℚ) < (Edge_plain.spot_of a.to_).n_ := by exact_mod_cast h2
  have n : (0 : ℚ) < w.n_ := by exact_mod_cast hw
  refine ⟨(Edge_plain.spot_of a.from_).n_ * (Edge_plain.spot_of a.to_).n_ * w.n_, by positivity, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Edge_plain.laid_out, seg, pt] <;> push_cast <;> field_simp

section
variable {c : ℚ} {e : Shape_spec.edge} {x y : ℤ} {s : Seg} {p : Pt} (h : Times c e x y s p)
include h
theorem Times.lt {a b : ℤ} {u v : ℚ} (ha : (a : ℚ) = c * u) (hb : (b : ℚ) = c * v) : a < b ↔ u < v := by
  rw [← Int.cast_lt (R := ℚ), ha, hb]; exact mul_lt_mul_iff_right₀ h.pos
theorem Times.le {a b : ℤ} {u v : ℚ} (ha : (a : ℚ) = c * u) (hb : (b : ℚ) = c * v) : a ≤ b ↔ u ≤ v := by rw [← not_lt, h.lt hb ha, not_lt]
theorem Times.eq {a b : ℤ} {u v : ℚ} (ha : (a : ℚ) = c * u) (hb : (b : ℚ) = c * v) : a = b ↔ u = v := by rw [le_antisymm_iff, h.le ha hb, h.le hb ha, le_antisymm_iff]
theorem Times.cross : ((Shape_spec.left e x y : ℤ) : ℚ) = c * c * left s p := by
  unfold Shape_spec.left Plane.left; push_cast; rw [h.ax, h.ay, h.bx, h.yb, h.px, h.py]; ring
theorem Times.left_pos : 0 < Shape_spec.left e x y ↔ 0 < left s p := by
  rw [← Int.cast_lt (R := ℚ), h.cross, Int.cast_zero]; exact mul_pos_iff_of_pos_left (mul_pos h.pos h.pos)
theorem Times.left_zero : Shape_spec.left e x y = 0 ↔ left s p = 0 := by
  rw [← Int.cast_inj (α := ℚ), h.cross, Int.cast_zero, mul_eq_zero]; exact or_iff_right (mul_pos h.pos h.pos).ne'
theorem Times.left_neg : Shape_spec.left e x y < 0 ↔ left s p < 0 := by rw [← not_le, le_iff_lt_or_eq, h.left_pos, eq_comm, h.left_zero, eq_comm, ← le_iff_lt_or_eq, not_le]
theorem Times.turn : (if Shape_spec.crosses e x y then Shape_spec.climb e else 0) = turn s p := by
  unfold Shape_spec.crosses Shape_spec.climb Plane.turn
  simp only [decide_eq_true_eq, h.left_neg, h.left_pos, h.lt h.py h.ay, h.lt h.py h.yb, h.lt h.ay h.yb, ← not_lt]
  by_cases a : p.2 < s.1.2 <;> by_cases b : p.2 < s.2.2 <;> simp only [a, b, if_true, if_false, not_true, not_false_iff, true_and, false_and, and_false, Bool.false_eq_true, decide_eq_true_eq]
  · have : ¬ s.1.2 < s.2.2 := fun x => b (a.trans x)
    simp only [this, if_false]
  · have : s.1.2 < s.2.2 := lt_of_le_of_lt (not_lt.1 a) b
    simp only [this, if_true]
theorem Times.on : Shape_spec.on_edge e x y = true ↔ On s p := by
  have box : ∀ a b z : ℤ, (Shape_spec.least a b ≤ z ∧ z ≤ Shape_spec.most a b) ↔ (a ≤ z ∧ z ≤ b) ∨ (b ≤ z ∧ z ≤ a) := fun a b z => by
    unfold Shape_spec.least Shape_spec.most; simp only [decide_eq_true_eq]; split_ifs <;> omega
  unfold Shape_spec.on_edge On; simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [← h.le h.ax h.px, ← h.le h.px h.bx, ← h.le h.bx h.px, ← h.le h.px h.ax, ← h.le h.ay h.py, ← h.le h.py h.yb, ← h.le h.yb h.py, ← h.le h.py h.ay, ← box, ← box, h.left_zero]; tauto
end

section
variable (a : Edge_spec.arrow) {w : Edge_plain.location} (hw : 0 < w.n_)
include hw
theorem turn_word : Edge_plain.turn_at a w = turn (seg a) (pt w) := by obtain ⟨c, h⟩ := laid_times a hw; exact h.turn
theorem on_word : Edge_plain.has_point a w = true ↔ On (seg a) (pt w) := by obtain ⟨c, h⟩ := laid_times a hw; exact h.on
theorem begin_word : Edge_plain.begins_at a w = true ↔ (seg a).1 = pt w := by
  obtain ⟨c, h⟩ := laid_times a hw; unfold Edge_plain.begins_at Edge_plain.same_point
  simp only [Bool.and_eq_true, decide_eq_true_eq, h.eq h.ax h.px, h.eq h.ay h.py, Prod.ext_iff]
theorem end_word : Edge_plain.ends_at a w = true ↔ (seg a).2 = pt w := by
  obtain ⟨c, h⟩ := laid_times a hw; unfold Edge_plain.ends_at Edge_plain.same_point
  simp only [Bool.and_eq_true, decide_eq_true_eq, h.eq h.bx h.px, h.eq h.yb h.py, Prod.ext_iff]
theorem turns_word : ∀ l, Edge_plain.turns_at l w = total (turn · (pt w)) (l.map seg)
  | [] => rfl
  | a :: l => by have := turns_word l; unfold Edge_plain.turns_at; simp only [total, List.map_cons, List.sum_cons] at this ⊢; rw [this, turn_word a hw]
theorem begins_word : ∀ l, Edge_plain.begin_at l w = (l.map seg).countP fun s => s.1 = pt w
  | [] => rfl
  | a :: l => by
    have := begins_word l; unfold Edge_plain.begin_at Edge_plain.counted_if; rw [this, List.map_cons, List.countP_cons]
    simp only [begin_word a hw, decide_eq_true_eq]; split_ifs <;> push_cast <;> ring
theorem ends_word : ∀ l, Edge_plain.end_at l w = (l.map seg).countP fun s => s.2 = pt w
  | [] => rfl
  | a :: l => by
    have := ends_word l; unfold Edge_plain.end_at Edge_plain.counted_if; rw [this, List.map_cons, List.countP_cons]
    simp only [end_word a hw, decide_eq_true_eq]; split_ifs <;> push_cast <;> ring
theorem none_on : ∀ l : List Edge_spec.arrow, (∀ s ∈ l.map seg, ¬ On s (pt w)) → Edge_plain.have_point l w = 0
  | [], _ => rfl
  | a :: l, h => by
    have := none_on l fun s hs => h s (by rw [List.map_cons]; exact List.mem_cons_of_mem _ hs)
    have n := h (seg a) (by simp); rw [← on_word a hw] at n
    unfold Edge_plain.have_point Edge_plain.counted_if; rw [this, if_neg n]; rfl
end
theorem ends_count (p : Pt) : ∀ l : List Seg, total (ends · p) l = l.countP (fun s => s.1 = p) - l.countP (fun s => s.2 = p)
  | [] => rfl
  | s :: l => by
    have := ends_count p l; simp only [total, List.map_cons, List.sum_cons, List.countP_cons, decide_eq_true_eq] at this ⊢; rw [this]; unfold ends; push_cast; ring

/-- Each point of the plane has a location. -/
theorem all_points (p : Pt) : ∃ w : Edge_plain.location, w.right ∧ pt w = p := by
  have a : (0 : ℚ) < p.1.den := by exact_mod_cast p.1.den_pos
  have b : (0 : ℚ) < p.2.den := by exact_mod_cast p.2.den_pos
  refine ⟨⟨p.1.num * p.2.den, p.2.num * p.1.den, p.1.den * p.2.den⟩, ?_, ?_⟩
  · simp [Sort_laws.height_spot.right, p.1.den_pos, p.2.den_pos]
  · unfold pt; refine Prod.ext ?_ ?_ <;> push_cast
    · rw [mul_div_mul_right _ _ b.ne']; exact Rat.num_div_den _
    · rw [mul_comm (p.1.den : ℚ), mul_div_mul_right _ _ a.ne']; exact Rat.num_div_den _

/-! ## Places in a list -/

theorem edge_at_get : ∀ (l : List Edge_spec.arrow) (i : ℕ), Edge_plain.edge_at l i = l[i]?
  | [], i => by simp [Edge_plain.edge_at]
  | a :: l, 0 => by simp [Edge_plain.edge_at]
  | a :: l, i + 1 => by
    have := edge_at_get l i; unfold Edge_plain.edge_at
    rw [if_neg (by simp; omega), show ((i + 1 : ℕ) : ℤ) - 1 = i by push_cast; ring, this, List.getElem?_cons_succ]
theorem edge_at_mem {l : List Edge_spec.arrow} {a : Edge_spec.arrow} (h : a ∈ l) : ∃ i : ℕ, Edge_plain.edge_at l i = some a := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 h; exact ⟨i, by rw [edge_at_get, hi]⟩

/-! ## The conditions -/

theorem direction_word (a b : Edge_spec.arrow) : Edge_plain.one_direction a b = true ↔
    ((seg a).2.1 - (seg a).1.1) * ((seg b).2.2 - (seg b).1.2) = ((seg a).2.2 - (seg a).1.2) * ((seg b).2.1 - (seg b).1.1) := by
  obtain ⟨c, h⟩ := laid_times a (spot_pos a.from_); obtain ⟨d, g⟩ := laid_times b (spot_pos b.from_)
  unfold Edge_plain.one_direction; simp only [decide_eq_true_eq]
  rw [← Int.cast_inj (α := ℚ)]; push_cast; rw [h.ax, h.ay, h.bx, h.yb, g.ax, g.ay, g.bx, g.yb]
  have z : c * d ≠ 0 := (mul_pos h.pos g.pos).ne'
  constructor
  · intro x; apply mul_left_cancel₀ z; linarith
  · intro x; have := congrArg (c * d * ·) x; beta_reduce at this; linarith
theorem neat {l : List Edge_spec.arrow} (h2 : Asked.begin_and_end l) (h3 : Asked.two_apart l) (h4 : Asked.has_length l) (h5 : Asked.bent l) : Neat (l.map seg) := by
  refine ⟨fun p => ?_, ?_, ?_, ?_⟩
  · obtain ⟨w, hw, rfl⟩ := all_points p; have := h2 w hw
    rw [begins_word (right_pos hw), ends_word (right_pos hw)] at this; rw [ends_count, this, sub_self]
  · rw [List.pairwise_map, List.pairwise_iff_getElem]; intro i j hi hj ij p a b
    obtain ⟨w, hw, rfl⟩ := all_points p; have n := right_pos hw
    have := h3 w hw i j l[i] l[j] (by omega) (by rw [edge_at_get, List.getElem?_eq_getElem hi]) (by rw [edge_at_get, List.getElem?_eq_getElem hj]) ((on_word _ n).2 a) ((on_word _ n).2 b)
    simpa only [Bool.and_eq_true, Bool.or_eq_true, begin_word _ n, end_word _ n, End] using this
  · intro s hs e; obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hs; obtain ⟨i, hi⟩ := edge_at_mem ha
    obtain ⟨w, hw, hp⟩ := all_points (seg a).1; have n := right_pos hw
    apply h4 w hw i a hi; rw [Bool.and_eq_true, begin_word _ n, end_word _ n, hp]; exact ⟨rfl, e.symm⟩
  · intro p s hs t ht es bt c1 c2
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hs; obtain ⟨i, hi⟩ := edge_at_mem ha; obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ht; obtain ⟨j, hj⟩ := edge_at_mem hb
    obtain ⟨w, hw, rfl⟩ := all_points p; have n := right_pos hw
    have := h5 w hw i j a b hi hj ((end_word _ n).2 es) ((begin_word _ n).2 bt) (by rw [begins_word n, c1]; rfl) (by rw [ends_word n, c2]; rfl)
    rwa [direction_word] at this

/-! ## The edges of the outline -/

def edge_times (n : ℤ) (e : Shape_spec.edge) : Shape_spec.edge := ⟨Shape_spec.corner_times n e.a, Shape_spec.corner_times n e.b⟩
theorem path_times (n : ℤ) (a : Shape_spec.corner) : ∀ (r : Shape_spec.ring) (b : Shape_spec.corner),
    Shape_spec.path (Shape_spec.corner_times n a) (Shape_spec.corner_times n b) (Shape_spec.ring_times n r) = (Shape_spec.path a b r).map (edge_times n)
  | [], b => by simp [Shape_spec.path, Shape_spec.ring_times, edge_times]
  | c :: r, b => by
    have := path_times n a r c; rw [Shape_spec.ring_times]; unfold Shape_spec.path; simp only [this, List.map_cons]; rfl
theorem ring_edges_times (n : ℤ) (r : Shape_spec.ring) : Shape_spec.ring_edges (Shape_spec.ring_times n r) = (Shape_spec.ring_edges r).map (edge_times n) := by
  cases r with
  | nil => rfl
  | cons c r => exact path_times n c r c
theorem and_times (n : ℤ) (l : List Shape_spec.edge) : ∀ k : List Shape_spec.edge, Shape_spec.edges_and (k.map (edge_times n)) (l.map (edge_times n)) = (Shape_spec.edges_and k l).map (edge_times n)
  | [] => rfl
  | e :: k => by have := and_times n l k; simp only [List.map_cons, Shape_spec.edges_and, this]
theorem part_edges_times (n : ℤ) : ∀ p : Shape_spec.part, Shape_spec.part_edges (Shape_spec.part_times n p) = (Shape_spec.part_edges p).map (edge_times n)
  | [] => rfl
  | r :: p => by
    rw [Shape_spec.part_times]; unfold Shape_spec.part_edges; simp only [part_edges_times n p, ring_edges_times, and_times]
theorem all_edges_times (n : ℤ) : ∀ o : Shape_spec.outline, Shape_spec.all_edges (Shape_spec.outline_times n o) = (Shape_spec.all_edges o).map (edge_times n)
  | [] => rfl
  | p :: o => by rw [Shape_spec.outline_times]; unfold Shape_spec.all_edges; simp only [all_edges_times n o, part_edges_times, and_times]
theorem times_side (f : Shape_spec.edge) {w : Edge_plain.location} (hw : 0 < w.n_) : Times w.n_ (edge_times w.n_ f) w.x_ w.y_ (side f) (pt w) := by
  have n : (0 : ℚ) < w.n_ := by exact_mod_cast hw
  refine ⟨n, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [edge_times, Shape_spec.corner_times, side, pt] <;> push_cast <;> field_simp
theorem off_one (x y : ℤ) : ∀ l : List Shape_spec.edge, (∀ e ∈ l, Shape_spec.on_edge e x y ≠ true) → Shape_spec.on_one l x y = false
  | [], _ => rfl
  | e :: l, h => by unfold Shape_spec.on_one; rw [off_one x y l fun e he => h e (by simp [he]), Bool.or_false]; exact Bool.eq_false_iff.2 (h e (by simp))
theorem off_outline (o : Shape_spec.outline) {w : Edge_plain.location} (hw : 0 < w.n_) (h : ∀ s ∈ (Shape_spec.all_edges o).map side, ¬ On s (pt w)) : Asked.on_outline o w = false := by
  refine off_one _ _ _ fun e he => ?_
  rw [all_edges_times] at he; obtain ⟨f, hf, rfl⟩ := List.mem_map.1 he
  rw [Ne, (times_side f hw).on]; exact h _ (List.mem_map_of_mem hf)

/-! ## The results -/

theorem same_segments {fill o k l} (hk : Asked.meets fill o k) (hl : Asked.meets fill o l) (s : Seg) : s ∈ k.map seg ↔ s ∈ l.map seg := by
  obtain ⟨k1, k2, k3, k4, k5⟩ := hk; obtain ⟨l1, l2, l3, l4, l5⟩ := hl
  refine Plane.one_set (g := (Shape_spec.all_edges o).map side) (neat k2 k3 k4 k5) (neat l2 l3 l4 l5) (fun p hg a b => ?_) s
  obtain ⟨w, hw, rfl⟩ := all_points p; have n := right_pos hw; have off := off_outline o n hg
  rw [← turns_word n, ← turns_word n, k1 w hw off (none_on n k a), l1 w hw off (none_on n l b)]
theorem same_edge_iff (a b : Edge_spec.arrow) : Asked.same_edge a b ↔ seg a = seg b := by
  unfold Asked.same_edge; rw [begin_word a (spot_pos _), end_word a (spot_pos _)]
  exact ⟨fun h => Prod.ext h.1 h.2, fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩
theorem one_set : Asked.one_set := by
  intro fill o k l hk hl; have h := same_segments hk hl
  constructor
  · intro a ha; obtain ⟨b, hb, e⟩ := List.mem_map.1 ((h _).1 (List.mem_map_of_mem ha)); exact ⟨b, hb, (same_edge_iff a b).2 e.symm⟩
  · intro b hb; obtain ⟨a, ha, e⟩ := List.mem_map.1 ((h _).2 (List.mem_map_of_mem hb)); exact ⟨a, ha, (same_edge_iff a b).2 e⟩

/-! ## One list -/

theorem divisor_gcd (a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Area_spec.divisor a b = Int.gcd a b := by
  unfold Area_spec.divisor
  split_ifs with h
  · have h := of_decide_eq_true h
    have := divisor_gcd b (a % b) hb (Int.emod_nonneg a h.ne')
    have e : Int.gcd b a = Int.gcd b (a % b) := by conv_lhs => rw [← Int.emod_add_mul_ediv a b, Int.gcd_add_mul_left_right]
    rw [this, ← e, Int.gcd_comm]
  · have : b = 0 := by simp only [decide_eq_true_eq] at h; omega
    subst this; simp [abs_of_nonneg ha]
termination_by b.toNat
decreasing_by have := Int.emod_lt_of_pos a h; have := Int.emod_nonneg a h.ne'; omega
def val (f : Area_spec.fraction) : ℚ := (f.n : ℚ) / f.d
theorem lowest {f : Area_spec.fraction} (h : Edge_plain.is_lowest f) : 0 < f.d ∧ Nat.Coprime f.n.natAbs f.d.natAbs := by
  unfold Edge_plain.is_lowest at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, ?_⟩; have g := h.2
  rw [divisor_gcd _ _ (by split_ifs <;> omega) h.1.le] at g
  have e : (if f.n < 0 then 0 - f.n else f.n).natAbs = f.n.natAbs := by split_ifs <;> omega
  unfold Nat.Coprime; rw [Int.gcd, e] at g; exact_mod_cast g
theorem val_inj {f g : Area_spec.fraction} (hf : Edge_plain.is_lowest f) (hg : Edge_plain.is_lowest g) (h : val f = val g) : f = g := by
  obtain ⟨a, b⟩ := lowest hf; obtain ⟨c, d⟩ := lowest hg; obtain ⟨x, y⟩ := Rat.div_int_inj a c b d h
  cases f; cases g; simp_all
def Low (a : Edge_spec.arrow) : Prop := (Edge_plain.is_lowest a.from_.px ∧ Edge_plain.is_lowest a.from_.py) ∧ Edge_plain.is_lowest a.to_.px ∧ Edge_plain.is_lowest a.to_.py
theorem all_low : ∀ {l : List Edge_spec.arrow}, Edge_plain.all_lowest l → ∀ a ∈ l, Low a
  | [], _, _, h => by simp at h
  | b :: l, h, a, ha => by
    unfold Edge_plain.all_lowest at h; simp only [Bool.and_eq_true] at h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨⟨h.1, h.2.1⟩, h.2.2.1, h.2.2.2.1⟩
    · exact all_low h.2.2.2.2 a ha
theorem pt_val {p : Edge_spec.point} (h1 : 0 < p.px.d) (h2 : 0 < p.py.d) : pt (Edge_plain.spot_of p) = (val p.px, val p.py) := by
  have a : (0 : ℚ) < p.px.d := by exact_mod_cast h1
  have b : (0 : ℚ) < p.py.d := by exact_mod_cast h2
  unfold pt Edge_plain.spot_of Edge_plain.whole_of val; simp only [mul_pos h1 h2, decide_true, if_true]; push_cast
  refine Prod.ext ?_ ?_ <;> field_simp
theorem seg_inj {a b : Edge_spec.arrow} (ha : Low a) (hb : Low b) (h : seg a = seg b) : a = b := by
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := ha; obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hb
  unfold seg at h; rw [pt_val (lowest a1).1 (lowest a2).1, pt_val (lowest a3).1 (lowest a4).1, pt_val (lowest b1).1 (lowest b2).1, pt_val (lowest b3).1 (lowest b4).1] at h
  simp only [Prod.mk.injEq] at h
  have e1 := val_inj a1 b1 h.1.1; have e2 := val_inj a2 b2 h.1.2; have e3 := val_inj a3 b3 h.2.1; have e4 := val_inj a4 b4 h.2.2
  obtain ⟨⟨_, _⟩, ⟨_, _⟩⟩ := a; obtain ⟨⟨_, _⟩, ⟨_, _⟩⟩ := b; simp_all
/-- By latitude and longitude of the first corner, and then of the second. -/
def key (a : Edge_spec.arrow) : ℚ ×ₗ ℚ ×ₗ ℚ ×ₗ ℚ := toLex (val a.from_.py, toLex (val a.from_.px, toLex (val a.to_.py, val a.to_.px)))
theorem less_word {f g : Area_spec.fraction} (hf : Edge_plain.is_lowest f) (hg : Edge_plain.is_lowest g) : Edge_spec.is_less f g = true ↔ val f < val g := by
  have a : (0 : ℚ) < f.d := by exact_mod_cast (lowest hf).1
  have b : (0 : ℚ) < g.d := by exact_mod_cast (lowest hg).1
  unfold Edge_spec.is_less val; rw [decide_eq_true_eq, div_lt_div_iff₀ a b]; exact_mod_cast Iff.rfl
theorem not_after_word {a b : Edge_spec.arrow} (ha : Low a) (hb : Low b) : Edge_spec.not_after a b = true ↔ key a ≤ key b := by
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := ha; obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hb
  unfold Edge_spec.not_after key; simp only [Prod.Lex.toLex_le_toLex, less_word a1 b1, less_word a2 b2, less_word a4 b4, less_word b1 a1, less_word b2 a2, less_word b4 a4]
  rcases lt_trichotomy (val a.from_.py) (val b.from_.py) with u | u | u
  · simp [u]
  · rcases lt_trichotomy (val a.from_.px) (val b.from_.px) with v | v | v
    · simp [u, v]
    · rcases lt_trichotomy (val a.to_.py) (val b.to_.py) with w | w | w
      · simp [u, v, w]
      · simp only [u, v, w, lt_irrefl, if_false, true_and, false_or, Bool.not_eq_true', ← not_lt, ← less_word b3 a3, Bool.not_eq_true]
      · simp [u, v, w, w.not_gt, w.ne']
    · simp [u, v, v.not_gt, v.ne']
  · simp [u, u.not_gt, u.ne']
theorem in_order : ∀ {l : List Edge_spec.arrow}, (∀ a ∈ l, Low a) → Edge_plain.all_in_order l → l.Pairwise fun a b => key a ≤ key b
  | [], _, _ => List.Pairwise.nil
  | [a], _, _ => List.pairwise_singleton _ _
  | a :: b :: l, h, o => by
    rw [Edge_plain.all_in_order] at o; simp only [Bool.and_eq_true] at o
    have ih := in_order (l := b :: l) (fun c hc => h c (List.mem_cons_of_mem _ hc)) o.2
    have ab := (not_after_word (h a (by simp)) (h b (by simp))).1 o.1
    refine List.pairwise_cons.2 ⟨fun c hc => ?_, ih⟩
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ab
    · exact ab.trans ((List.pairwise_cons.1 ih).1 c hc)
theorem key_inj {a b : Edge_spec.arrow} (ha : Low a) (hb : Low b) (h : key a = key b) : a = b := by
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := ha; obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hb
  unfold key at h; simp only [toLex_inj, Prod.mk.injEq] at h
  have e2 := val_inj a2 b2 h.1; have e1 := val_inj a1 b1 h.2.1; have e4 := val_inj a4 b4 h.2.2.1; have e3 := val_inj a3 b3 h.2.2.2
  obtain ⟨⟨_, _⟩, ⟨_, _⟩⟩ := a; obtain ⟨⟨_, _⟩, ⟨_, _⟩⟩ := b; simp_all
theorem one_list : Asked.one_list := by
  intro fill o k l hk hl ⟨wk, ok⟩ ⟨wl, ol⟩
  have lk := all_low wk; have ll := all_low wl; have h := same_segments hk hl
  have nk : k.Nodup := List.Nodup.of_map _ (neat hk.2.1 hk.2.2.1 hk.2.2.2.1 hk.2.2.2.2).nodup
  have nl : l.Nodup := List.Nodup.of_map _ (neat hl.2.1 hl.2.2.1 hl.2.2.2.1 hl.2.2.2.2).nodup
  refine List.Perm.eq_of_pairwise (fun a b ha hb x y => key_inj (lk a ha) (ll b hb) (le_antisymm x y)) (in_order lk ok) (in_order ll ol) ((List.perm_ext_iff_of_nodup nk nl).2 fun a => ⟨fun ha => ?_, fun ha => ?_⟩)
  · obtain ⟨b, hb, e⟩ := List.mem_map.1 ((h _).1 (List.mem_map_of_mem ha)); rw [← seg_inj (ll b hb) (lk a ha) e]; exact hb
  · obtain ⟨b, hb, e⟩ := List.mem_map.1 ((h _).2 (List.mem_map_of_mem ha)); rw [← seg_inj (lk b hb) (ll a ha) e]; exact hb

end Same
