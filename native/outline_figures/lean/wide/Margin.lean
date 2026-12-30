import Hull
import Mathlib.Analysis.Convex.Topology

/-! The shape of the margin and the piece of an edge: what `Vox.piece_of` gives holds the points that are away from the edge by a point of the margin. -/
noncomputable section
open Classical
open scoped Pointwise
namespace Shapes
open Vox

/-! ## Lists by their height -/

theorem put_corner_mem (c d : Corner) : ∀ l : List Corner, d ∈ put_corner c l ↔ d = c ∨ d ∈ l
  | [] => by simp [put_corner]
  | a :: l => by unfold put_corner; split <;> simp [put_corner_mem c d l]; tauto
theorem put_corner_sorted (c : Corner) : ∀ l : List Corner, Sorted l → Sorted (put_corner c l)
  | [], _ => by simp [put_corner, Sorted]
  | a :: l, h => by
    have h' := List.pairwise_cons.1 h
    unfold put_corner; simp only [decide_eq_true_iff]; split
    · rename_i hc; refine List.pairwise_cons.2 ⟨fun d hd => ?_, h⟩
      rcases List.mem_cons.1 hd with rfl | hd; exacts [hc, hc.trans (h'.1 d hd)]
    · rename_i hc; push Not at hc; refine List.pairwise_cons.2 ⟨fun d hd => ?_, put_corner_sorted c l h'.2⟩
      rcases (put_corner_mem c d l).1 hd with rfl | hd; exacts [hc.le, h'.1 d hd]
theorem by_height_mem (d : Corner) : ∀ l : List Corner, d ∈ by_height l ↔ d ∈ l
  | [] => by simp [by_height]
  | c :: l => by simp [by_height, put_corner_mem, by_height_mem d l]
theorem by_height_sorted : ∀ l : List Corner, Sorted (by_height l)
  | [] => by simp [by_height, Sorted]
  | c :: l => put_corner_sorted c _ (by_height_sorted l)
theorem corners_put_mem (d : Corner) (r : List Corner) : ∀ l : List Corner, d ∈ corners_put l r ↔ d ∈ l ∨ d ∈ r
  | [] => by simp [corners_put]
  | c :: l => by simp [corners_put, put_corner_mem, corners_put_mem d r l, or_assoc]
theorem corners_put_sorted {r : List Corner} (h : Sorted r) : ∀ l : List Corner, Sorted (corners_put l r)
  | [] => h
  | c :: l => put_corner_sorted c _ (corners_put_sorted h l)
theorem Up.inOrder {w : List Corner} (h : Up w) : Sorted w := h.imp fun h => h.le

def shift (b c : Corner) : Corner := { x := c.x + b.x, y := c.y + b.y }
theorem moved_eq (b : Corner) : ∀ l : List Corner, moved b l = l.map (shift b)
  | [] => rfl
  | c :: l => by simp only [moved, List.map_cons, moved_eq b l]; rfl
theorem moved_sorted {b : Corner} {l : List Corner} (h : Sorted l) : Sorted (moved b l) := by
  rw [moved_eq]; exact List.pairwise_map.2 (h.imp fun h => by simp only [shift]; omega)
theorem both_put_ok : ∀ (n : ℕ) (a b : List Corner), a.length + b.length ≤ n → (∀ d, d ∈ both_put a b ↔ d ∈ a ∨ d ∈ b) ∧ (Sorted a → Sorted b → Sorted (both_put a b)) := by
  intro n; induction n with
  | zero => intro a b h; have : a = [] := by rcases a with _ | ⟨c, a⟩; exacts [rfl, by simp at h]
            subst this; unfold both_put; simp
  | succ n ih =>
    intro a b h
    rcases a with _ | ⟨c, a⟩
    · unfold both_put; simp
    rcases b with _ | ⟨d, b⟩
    · unfold both_put; simp only [List.not_mem_nil, or_false, implies_true, true_and]; exact fun h _ => h
    simp only [List.length_cons] at h
    unfold both_put; simp only [decide_eq_true_iff]; split
    · rename_i hc; obtain ⟨m, s⟩ := ih a (d :: b) (by simp; omega)
      refine ⟨fun e => by simp only [List.mem_cons, m]; tauto, fun ha hb => List.pairwise_cons.2 ⟨fun e he => ?_, s (List.pairwise_cons.1 ha).2 hb⟩⟩
      rcases (m e).1 he with he | he
      · exact (List.pairwise_cons.1 ha).1 e he
      · rcases List.mem_cons.1 he with rfl | he; exacts [hc, hc.trans ((List.pairwise_cons.1 hb).1 e he)]
    · rename_i hc; push Not at hc; obtain ⟨m, s⟩ := ih (c :: a) b (by simp; omega)
      refine ⟨fun e => by simp only [List.mem_cons, m]; tauto, fun ha hb => List.pairwise_cons.2 ⟨fun e he => ?_, s ha (List.pairwise_cons.1 hb).2⟩⟩
      rcases (m e).1 he with he | he
      · rcases List.mem_cons.1 he with rfl | he; exacts [hc.le, hc.le.trans ((List.pairwise_cons.1 ha).1 e he)]
      · exact (List.pairwise_cons.1 hb).1 e he

theorem first_height_ok : ∀ {l : List Corner}, Sorted l → l ≠ [] → (∃ c ∈ l, c.y = first_height l) ∧ ∀ c ∈ l, first_height l ≤ c.y
  | [], _, h => absurd rfl h
  | c :: l, h, _ => ⟨⟨c, by simp, rfl⟩, fun d hd => by rcases List.mem_cons.1 hd with rfl | hd; exacts [le_rfl, (List.pairwise_cons.1 h).1 d hd]⟩
theorem last_height_ok : ∀ {l : List Corner}, Sorted l → l ≠ [] → (∃ c ∈ l, c.y = last_height l) ∧ ∀ c ∈ l, c.y ≤ last_height l
  | [], _, h => absurd rfl h
  | [c], _, _ => by simp [last_height]
  | c :: d :: l, h, _ => by
    have h' := List.pairwise_cons.1 h
    obtain ⟨⟨e, he, e1⟩, e2⟩ := last_height_ok h'.2 (by simp)
    have eq : last_height (c :: d :: l) = last_height (d :: l) := by rw [last_height]
    rw [eq]; refine ⟨⟨e, List.mem_cons_of_mem _ he, e1⟩, fun f hf => ?_⟩
    rcases List.mem_cons.1 hf with rfl | hf; exacts [(h'.1 d (by simp)).trans (e2 d (by simp)), e2 f hf]

/-! ## The margin -/

/-- The corners of the margin are those that count, by their height, and its shape is that of all of them. -/
theorem around_ok {l : List Corner} (h : Sorted l) {c d : Corner} (hc : c ∈ l) (hd : d ∈ l) (cd : c.y < d.y) :
    let r := corners_put (east_way l) (west_way l)
    Sorted r ∧ (∀ c ∈ r, c ∈ l) ∧ hull r = hull l ∧ (∃ c' ∈ r, c'.y ≤ c.y) ∧ ∃ d' ∈ r, d.y ≤ d'.y := by
  intro r
  have E := east_ok l h; have W := west_ok l h
  have mem : ∀ e, e ∈ r ↔ e ∈ east_way l ∨ e ∈ west_way l := fun e => corners_put_mem e _ _
  have sub : ∀ c ∈ r, c ∈ l := fun c hc => by rcases (mem c).1 hc with h | h; exacts [E.sub c h, W.sub c h]
  have ne : l ≠ [] := List.ne_nil_of_mem hc
  have hw := E.some ne
  obtain ⟨a, b, v, e⟩ := two_of E.sub (fun a ha c hc => (E.low a ha c hc).1) E.high hw hc hd cd
  refine ⟨corners_put_sorted W.up.inOrder _, sub, ?_, ⟨a, (mem a).2 (Or.inl (by simp [e])), (E.low a (by simp [e]) c hc).1⟩, ?_⟩
  · have f := first_height_ok h ne; have g := last_height_ok h ne
    have lh : first_height l < last_height l := (f.2 c hc).trans_lt (cd.trans_le (g.2 d hd))
    refine Set.Subset.antisymm (hull_mono fun c hc => hull_mem (sub c hc)) (hull_mono fun c hc => ?_)
    have both := hull_both h f g lh (cast c)
    exact both.2 r (fun c hc => (mem c).2 (Or.inl hc)) (fun c hc => (mem c).2 (Or.inr hc)) (both.1 (hull_mem hc))
  · obtain ⟨z, hz⟩ : ∃ z, (east_way l).getLast? = some z := by rw [e]; exact ⟨_, List.getLast?_eq_getLast_of_ne_nil (by simp)⟩
    exact ⟨z, (mem z).2 (Or.inl (List.mem_of_getLast? hz)), E.high z hz d hd⟩

/-! ## The piece of an edge -/

/-- How far the point is to the west of the line of an edge, times its rise. -/
def off (e : Edge) (p : Pt) : ℝ := e.cut + p.2 * e.lean - p.1 * e.rise
theorem off_upward (a b : Corner) (p : Pt) : off (upward 0 a b) p = westR a b p := by unfold off upward westR; push_cast; ring
theorem way_edges_eq : ∀ w : List Corner, way_edges w = (steps w).map fun s => upward 0 s.1 s.2
  | [] => rfl
  | [_] => rfl
  | a :: b :: w => by rw [way_edges, steps, List.map_cons, way_edges_eq (b :: w)]

/-- The points of a piece, with its border. -/
def Within (g : Piece) (p : Pt) : Prop := (g.bottom : ℝ) ≤ p.2 ∧ p.2 ≤ g.top ∧ (∀ e ∈ g.east_side, 0 ≤ off e p) ∧ ∀ e ∈ g.west_side, off e p ≤ 0

theorem moved_hull (a b : Corner) (r : List Corner) {l : List Corner} (h : ∀ d, d ∈ l ↔ d ∈ moved a r ∨ d ∈ moved b r) (p : Pt) :
    p ∈ hull l ↔ ∃ q ∈ segment ℝ (cast a) (cast b), p - q ∈ hull r := by
  have e : {p | ∃ c ∈ l, p = cast c} = ({cast a, cast b} : Set Pt) + {p | ∃ c ∈ r, p = cast c} := by
    ext p; simp only [Set.mem_add, Set.mem_setOf_eq, h, moved_eq, List.mem_map]
    have shifted : ∀ a c : Corner, cast (shift a c) = cast a + cast c := fun a c => by ext <;> simp [cast, shift, add_comm]
    constructor
    · rintro ⟨_, ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩, rfl⟩
      · exact ⟨cast a, by simp, cast c, ⟨c, hc, rfl⟩, (shifted a c).symm⟩
      · exact ⟨cast b, by simp, cast c, ⟨c, hc, rfl⟩, (shifted b c).symm⟩
    · rintro ⟨x, hx, _, ⟨c, hc, rfl⟩, rfl⟩
      rcases hx with rfl | hx
      · exact ⟨_, Or.inl ⟨c, hc, rfl⟩, (shifted a c).symm⟩
      · rw [Set.mem_singleton_iff] at hx; subst hx; exact ⟨_, Or.inr ⟨c, hc, rfl⟩, (shifted b c).symm⟩
  unfold hull; rw [e, convexHull_add, convexHull_pair, Set.mem_add]
  constructor
  · rintro ⟨q, hq, d, hd, rfl⟩; exact ⟨q, hq, by simpa using hd⟩
  · rintro ⟨q, hq, hd⟩; exact ⟨q, hq, _, hd, by abel⟩

/-- **The piece of an edge** holds the points for which some point of the edge is away from them by a point of the margin. -/
theorem piece_ok {r : List Corner} (h : Sorted r) {c d : Corner} (hc : c ∈ r) (hd : d ∈ r) (cd : c.y < d.y) (a b : Corner) (p : Pt) :
    let g := piece_of r a b
    (Within g p ↔ ∃ q ∈ segment ℝ (cast a) (cast b), p - q ∈ hull r) ∧ g.bottom < g.top := by
  intro g
  obtain ⟨m, s⟩ := both_put_ok _ (moved a r) (moved b r) le_rfl
  have hs := s (moved_sorted h) (moved_sorted h)
  set l := both_put (moved a r) (moved b r) with hl
  have ma : ∀ e ∈ r, shift a e ∈ l := fun e he => (m _).2 (Or.inl (by rw [moved_eq]; exact List.mem_map_of_mem he))
  have ne : l ≠ [] := List.ne_nil_of_mem (ma c hc)
  have f := first_height_ok hs ne; have t := last_height_ok hs ne
  have lh : first_height l < last_height l := (f.2 _ (ma c hc)).trans_lt (lt_of_lt_of_le (by simp only [shift]; omega) (t.2 _ (ma d hd)))
  refine ⟨?_, lh⟩
  rw [← moved_hull a b r m, hull_iff hs f t lh]
  have e : g = ⟨first_height l, last_height l, way_edges (east_way l), way_edges (west_way l)⟩ := rfl
  rw [e]; unfold Within Lies; simp only [way_edges_eq, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, off_upward]

end Shapes
