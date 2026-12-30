import Lines
import Open

/-! A sheet is the edges of one part of the outline or of one piece. What `Vox.sheets_left` leaves out or cuts off changes no point between the west and the east end, in a band. -/
noncomputable section
open Classical
namespace Shapes
open Vox

/-! ## A piece as a sheet -/

theorem steps_single {w : List Corner} {y : ℝ} : ∀ (a b : Corner), Up (a :: b :: w) → (∀ z ∈ (a :: b :: w).getLast?, y < z.y) → (a.y : ℝ) ≤ y →
    ∃ s ∈ steps (a :: b :: w), Act y (upward 0 s.1 s.2) ∧ ∀ P : Edge → Prop, (way_edges (a :: b :: w)).countP (fun e => Act y e ∧ P e) = if P (upward 0 s.1 s.2) then 1 else 0 := by
  have none_ : ∀ (w : List Corner) (a : Corner), Up (a :: w) → y < a.y → ∀ P : Edge → Prop, (way_edges (a :: w)).countP (fun e => Act y e ∧ P e) = 0 := by
    intro w; induction w with
    | nil => intro a _ _ P; simp [way_edges]
    | cons b w ih =>
      intro a up h P
      have ab : (a.y : ℝ) < b.y := by exact_mod_cast (List.pairwise_cons.1 up).1 b (by simp)
      rw [way_edges, List.countP_cons, ih b (List.pairwise_cons.1 up).2 (h.trans ab) P]
      have : ¬ Act y (upward 0 a b) := by unfold Act upward; simp only; rintro ⟨k, -⟩; linarith
      simp [this]
  induction w with
  | nil =>
    intro a b up hi lo
    have act : Act y (upward 0 a b) := ⟨lo, hi b (by simp)⟩
    exact ⟨(a, b), by simp [steps], act, fun P => by simp [way_edges, List.countP_cons, act]⟩
  | cons c w ih =>
    intro a b up hi lo
    rcases lt_or_ge y b.y with h | h
    · have act : Act y (upward 0 a b) := ⟨lo, h⟩
      refine ⟨(a, b), by simp [steps], act, fun P => ?_⟩
      rw [way_edges, List.countP_cons, none_ _ b (List.pairwise_cons.1 up).2 h P]; simp [act]
    · obtain ⟨s, hs, k1, k2⟩ := ih b c (List.pairwise_cons.1 up).2 (fun z hz => hi z (by simpa using hz)) h
      refine ⟨s, by rw [steps]; exact List.mem_cons_of_mem _ hs, k1, fun P => ?_⟩
      have : ¬ Act y (upward 0 a b) := by unfold Act upward; simp only; rintro ⟨-, k⟩; linarith
      rw [way_edges, List.countP_cons, k2 P]; simp [this]
theorem steps_outside {y : ℝ} : ∀ (w : List Corner), Up w → ((∀ a ∈ w.head?, y < a.y) ∨ ∀ z ∈ w.getLast?, (z.y : ℝ) ≤ y) → ∀ e ∈ way_edges w, ¬ Act y e := by
  intro w; induction w with
  | nil => intro _ _ e he; simp [way_edges] at he
  | cons a w ih =>
    intro up h e he
    rcases w with _ | ⟨b, w⟩
    · simp [way_edges] at he
    · have ab : (a.y : ℝ) < b.y := by exact_mod_cast (List.pairwise_cons.1 up).1 b (by simp)
      have up' := (List.pairwise_cons.1 up).2
      rw [way_edges, List.mem_cons] at he
      rcases he with rfl | he
      · rintro ⟨k1, k2⟩; simp only [upward] at k1 k2
        rcases h with h | h
        · have := h a (by simp); linarith
        · obtain ⟨z, hz⟩ : ∃ z, (b :: w).getLast? = some z := ⟨_, List.getLast?_eq_getLast_of_ne_nil (by simp)⟩
          have hz' : (z.y : ℝ) ≤ y := h z (by simpa using hz)
          have : (b.y : ℝ) ≤ z.y := by
            rcases List.mem_cons.1 (List.mem_of_getLast? hz) with rfl | m
            · exact le_rfl
            · exact_mod_cast ((List.pairwise_cons.1 up').1 z m).le
          linarith
      · refine ih up' (h.imp (fun h => ?_) (fun h z hz => h z (by simpa using hz))) e he
        intro c hc; simp only [List.head?_cons, Option.mem_some_iff] at hc; subst hc; exact (h a (by simp)).trans ab

theorem ex_upward_mem {l : List Corner} {a b : Corner} (ha : a ∈ l) (hb : b ∈ l) (ab : a.y < b.y) {y : ℝ} (h : Act y (upward 0 a b)) : (ex (upward 0 a b) y, y) ∈ hull l := by
  have ab' : (a.y : ℝ) < b.y := by exact_mod_cast ab
  have hr : (0 : ℝ) < b.y - a.y := by linarith
  obtain ⟨h1, h2⟩ := h; simp only [upward] at h1 h2
  set t : ℝ := (y - a.y) / (b.y - a.y) with ht
  have te : t * (b.y - a.y) = y - a.y := div_mul_cancel₀ _ hr.ne'
  have := hull_convex l (hull_mem ha) (hull_mem hb) (sub_nonneg.2 ((div_le_one hr).2 (by linarith) : t ≤ 1)) (div_nonneg (by linarith) hr.le : 0 ≤ t) (by ring)
  convert this using 1
  ext
  · simp only [ex, upward, cast, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; push_cast; field_simp; ring
  · simp only [cast, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; linarith

/-- The edges of both ways: a point with an odd number of them to its east is in the hull, and so is one farther to the east. Of the hull only points on the way along the east side
and at the very top are not such points. -/
theorem ways_odd {l : List Corner} (h : Sorted l) {lo hi : ℤ} (hlo : (∃ c ∈ l, c.y = lo) ∧ ∀ c ∈ l, lo ≤ c.y) (hhi : (∃ c ∈ l, c.y = hi) ∧ ∀ c ∈ l, c.y ≤ hi) (lh : lo < hi) (p : Pt) :
    let T := way_edges (east_way l) ++ way_edges (west_way l)
    (Odds T p → p ∈ hull l ∧ (∃ x, p.1 < x ∧ (x, p.2) ∈ hull l) ∧ ∃ q ∈ hull l, p.2 < q.2) ∧ (p ∈ hull l → Odds T p ∨ p.2 = hi ∨ ∃ e ∈ way_edges (east_way l), p.1 = ex e p.2) := by
  intro T
  have E := east_ok l h; have W := west_ok l h
  obtain ⟨⟨c, hc, ec⟩, lo2⟩ := hlo; obtain ⟨⟨d, hd, ed⟩, hi2⟩ := hhi
  have ne : l ≠ [] := List.ne_nil_of_mem hc
  have head : ∀ w : List Corner, (∀ c ∈ w, c ∈ l) → (∀ a ∈ w.head?, ∀ c ∈ l, a.y ≤ c.y) → ∀ a ∈ w.head?, a.y = lo := fun w s low a ha =>
    le_antisymm (ec ▸ low a ha c hc) (lo2 a (s a (List.mem_of_head? ha)))
  have last : ∀ w : List Corner, (∀ c ∈ w, c ∈ l) → (∀ a ∈ w.getLast?, ∀ c ∈ l, c.y ≤ a.y) → ∀ a ∈ w.getLast?, a.y = hi := fun w s high a ha =>
    le_antisymm (hi2 a (s a (List.mem_of_getLast? ha))) (ed ▸ high a ha d hd)
  have Eh := head _ E.sub (fun a ha c hc => (E.low a ha c hc).1); have Wh := head _ W.sub W.low
  have El := last _ E.sub E.high; have Wl := last _ W.sub W.high
  by_cases hy : (lo : ℝ) ≤ p.2 ∧ p.2 < hi
  · -- one edge of each way is there
    have one : ∀ w : List Corner, Up w → (∀ c ∈ w, c ∈ l) → (∀ a ∈ w.head?, a.y = lo) → (∀ a ∈ w.getLast?, a.y = hi) → (∀ a ∈ w.head?, ∀ c ∈ l, a.y ≤ c.y) → (∀ a ∈ w.getLast?, ∀ c ∈ l, c.y ≤ a.y) → w ≠ [] →
        ∃ e ∈ way_edges w, (ex e p.2, p.2) ∈ hull l ∧ 0 < e.rise ∧ (way_edges w).countP (fun e => Hit p e) = if p.1 < ex e p.2 then 1 else 0 := by
      intro w up sub h1 h2 low high hw
      obtain ⟨a, b, v, rfl⟩ := two_of sub low high hw hc hd (by omega)
      obtain ⟨s, hs, k1, k2⟩ := steps_single a b up (y := p.2) (fun z hz => by rw [h2 z hz]; exact hy.2) (by rw [h1 a (by simp)]; exact hy.1)
      have hs' := steps_mem s hs
      have ss : s.1.y < s.2.y := by have := k1.1.trans_lt k1.2; simp only [upward] at this; exact_mod_cast this
      exact ⟨upward 0 s.1 s.2, by rw [way_edges_eq]; exact List.mem_map_of_mem hs, ex_upward_mem (sub _ hs'.1) (sub _ hs'.2) ss k1, by simp only [upward]; omega, (List.countP_congr fun e _ => by rw [decide_eq_true_iff, decide_eq_true_iff]; rfl).trans (k2 fun e => p.1 < ex e p.2)⟩
    obtain ⟨e, he, e1, e0, e2⟩ := one _ E.up E.sub Eh El (fun a ha c hc => (E.low a ha c hc).1) E.high (E.some ne)
    obtain ⟨f, hf, f1, f0, f2⟩ := one _ W.up W.sub Wh Wl W.low W.high (W.some ne)
    have odd : Odds T p ↔ Odd ((if p.1 < ex e p.2 then 1 else 0) + if p.1 < ex f p.2 then 1 else 0) := by unfold Odds; rw [List.countP_append, e2, f2]
    have both := fun q => hull_iff h ⟨⟨c, hc, ec⟩, lo2⟩ ⟨⟨d, hd, ed⟩, hi2⟩ lh q
    have off_ex : ∀ (e : Edge), 0 < e.rise → ∀ q : Pt, off e q = (ex e q.2 - q.1) * e.rise := by
      intro e he q; have : (0 : ℝ) < e.rise := by exact_mod_cast he
      unfold off ex; field_simp
    have side : ∀ q ∈ hull l, q.2 = p.2 → ex f p.2 ≤ q.1 ∧ q.1 ≤ ex e p.2 := by
      intro q hq hy; obtain ⟨-, -, k1, k2⟩ := (both q).1 hq
      rw [way_edges_eq] at he hf; obtain ⟨s, hs, rfl⟩ := List.mem_map.1 he; obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hf
      have g1 := k1 s hs; have g2 := k2 t ht
      rw [← off_upward, off_ex _ e0, hy] at g1; rw [← off_upward, off_ex _ f0, hy] at g2
      have e0' : (0 : ℝ) < (upward 0 s.1 s.2).rise := by exact_mod_cast e0
      have f0' : (0 : ℝ) < (upward 0 t.1 t.2).rise := by exact_mod_cast f0
      exact ⟨by nlinarith, by nlinarith⟩
    have fe := (side _ f1 rfl).2; simp only at fe
    constructor
    · intro o; rw [odd] at o
      have k1 : p.1 < ex e p.2 := by by_contra k; have : ¬ p.1 < ex f p.2 := fun h => k (h.trans_le fe); simp [k, this] at o
      have k2 : ¬ p.1 < ex f p.2 := by intro k; rw [if_pos k1, if_pos k] at o; exact absurd o (by decide)
      push Not at k2
      refine ⟨?_, ⟨ex e p.2, k1, e1⟩, cast d, hull_mem hd, by simp only [cast, ed]; exact hy.2⟩
      refine (hull_convex l).segment_subset f1 e1 ?_
      have hr : 0 < ex e p.2 - ex f p.2 := by linarith
      refine ⟨(ex e p.2 - p.1) / (ex e p.2 - ex f p.2), (p.1 - ex f p.2) / (ex e p.2 - ex f p.2), div_nonneg (by linarith) hr.le, div_nonneg (by linarith) hr.le, by field_simp; ring, ?_⟩
      ext <;> simp <;> field_simp <;> ring
    · intro hp; obtain ⟨k1, k2⟩ := side p hp rfl
      rcases k2.eq_or_lt with k2 | k2
      · exact Or.inr (Or.inr ⟨e, he, k2⟩)
      · left; rw [odd]; simp [k2, not_lt.2 k1]
  · constructor
    · intro o; exfalso
      have zero : T.countP (fun e => Hit p e) = 0 := by
        rw [List.countP_eq_zero]; intro e he; simp only [decide_eq_true_iff]; rintro ⟨k, -⟩
        have side : ∀ w : List Corner, (∀ a ∈ w.head?, a.y = lo) → (∀ a ∈ w.getLast?, a.y = hi) → ((∀ a ∈ w.head?, p.2 < a.y) ∨ ∀ z ∈ w.getLast?, (z.y : ℝ) ≤ p.2) := by
          intro w h1 h2; by_cases h : (lo : ℝ) ≤ p.2
          · right; intro z hz; rw [h2 z hz]; by_contra k; exact hy ⟨h, not_le.1 k⟩
          · left; intro z hz; rw [h1 z hz]; exact not_le.1 h
        rcases List.mem_append.1 he with he | he
        · exact steps_outside _ E.up (side _ Eh El) e he k
        · exact steps_outside _ W.up (side _ Wh Wl) e he k
      unfold Odds at o; rw [zero] at o; simp at o
    · intro hp; obtain ⟨k1, k2, -⟩ := (hull_iff h ⟨⟨c, hc, ec⟩, lo2⟩ ⟨⟨d, hd, ed⟩, hi2⟩ lh p).1 hp
      exact Or.inr (Or.inl (le_antisymm k2 (not_lt.1 fun k => hy ⟨k1, k⟩)))

/-- The edges of a piece as a sheet. -/
theorem piece_sheet {m n : ℤ} (hm : 0 < m) (hn : 0 < n) (s : Corner × Corner) (p : Pt) : let g := piece_of (rim m n) s.1 s.2
    (Odds (edges_put g.east_side g.west_side) p → Around m n s p ∧ (∃ x, p.1 < x ∧ Around m n s (x, p.2)) ∧ ∃ q, Around m n s q ∧ p.2 < q.2) ∧
      (Around m n s p → Odds (edges_put g.east_side g.west_side) p ∨ p.2 = g.top ∨ ∃ e ∈ g.east_side, p.1 = ex e p.2) := by
  intro g
  obtain ⟨hs, h2, -, c, hc, d, hd, cd⟩ := rim_ok hm hn
  obtain ⟨mem, srt⟩ := both_put_ok _ (moved s.1 (rim m n)) (moved s.2 (rim m n)) le_rfl
  have srt := srt (moved_sorted hs) (moved_sorted hs)
  have eq := moved_hull s.1 s.2 (rim m n) mem; rw [h2] at eq
  set l := both_put (moved s.1 (rim m n)) (moved s.2 (rim m n)) with hl
  have ma : ∀ e ∈ rim m n, shift s.1 e ∈ l := fun e he => (mem _).2 (Or.inl (by rw [moved_eq]; exact List.mem_map_of_mem he))
  have ne : l ≠ [] := List.ne_nil_of_mem (ma c hc)
  have f := first_height_ok srt ne; have t := last_height_ok srt ne
  have lh : first_height l < last_height l := (f.2 _ (ma c hc)).trans_lt (lt_of_lt_of_le (by simp only [shift]; omega) (t.2 _ (ma d hd)))
  have put : ∀ a b : List Edge, edges_put a b = a ++ b := by intro a b; induction a with
    | nil => rfl
    | cons e a ih => simp only [edges_put, List.cons_append, ih]
  have := ways_odd srt f t lh p
  simp only [eq] at this; rw [put]; exact this

/-! ## Edges in a band -/

/-- An edge goes up. -/
def Rises (l : List Edge) : Prop := ∀ e ∈ l, 0 < e.rise ∧ e.low < e.high
theorem rises_part (r : List (List Corner)) : Rises (part_edges 0 r []) := part_edges_all (fun e => 0 < e.rise ∧ e.low < e.high) (fun a b h => by simp only [upward]; omega) r [] (by simp)
theorem rises_way {w : List Corner} (h : Up w) : Rises (way_edges w) := by
  induction w with
  | nil => simp [Rises, way_edges]
  | cons a w ih =>
    rcases w with _ | ⟨b, w⟩
    · simp [Rises, way_edges]
    · intro e he; rw [way_edges, List.mem_cons] at he
      rcases he with rfl | he
      · have := (List.pairwise_cons.1 h).1 b (by simp); simp only [upward]; omega
      · exact ih (List.pairwise_cons.1 h).2 e he

section
variable {low high : ℤ} {y : ℝ} (y1 : (low : ℝ) ≤ y) (y2 : y < high)
include y1 y2

theorem within_count (P : Edge → Prop) (hP : ∀ e, P e → Act y e) (l : List Edge) : (within low high l).countP (fun e => P e) = l.countP fun e => P e := by
  rw [within_eq, List.countP_filter]
  refine List.countP_congr fun e _ => ?_
  simp only [Bool.and_eq_true, decide_eq_true_iff, and_iff_left_iff_imp]
  intro h; obtain ⟨a, b⟩ := hP e h
  constructor
  · exact_mod_cast a.trans_lt y2
  · exact_mod_cast y1.trans_lt b
theorem between_line {e : Edge} (he : 0 < e.rise ∧ e.low < e.high) (act : Act y e) (c : ℤ) :
    (is_west e c low high = true → ex e y ≤ c) ∧ (is_east e c low high = true → (c : ℝ) ≤ ex e y) := by
  have hr : (0 : ℝ) < e.rise := by exact_mod_cast he.1
  unfold is_west is_east line_at; simp only [Bool.and_eq_true, decide_eq_true_iff]
  set a := most low e.low with ha; set b := least high e.high with hb
  have h1 : (a : ℝ) ≤ y := by rw [ha, most_eq]; push_cast; exact max_le y1 act.1
  have h2 : y ≤ b := by rw [hb, least_eq]; push_cast; exact le_min y2.le act.2.le
  unfold ex
  constructor
  · rintro ⟨k1, k2⟩
    have k1' : (e.cut : ℝ) + a * e.lean ≤ c * e.rise := by exact_mod_cast k1
    have k2' : (e.cut : ℝ) + b * e.lean ≤ c * e.rise := by exact_mod_cast k2
    rw [div_le_iff₀ hr]; rcases le_total (0 : ℝ) e.lean with h | h <;> nlinarith
  · rintro ⟨k1, k2⟩
    have k1' : (c : ℝ) * e.rise ≤ e.cut + a * e.lean := by exact_mod_cast k1
    have k2' : (c : ℝ) * e.rise ≤ e.cut + b * e.lean := by exact_mod_cast k2
    rw [le_div_iff₀ hr]; rcases le_total (0 : ℝ) e.lean with h | h <;> nlinarith

theorem toggled_parity (P : ℤ → Prop) (p : ℤ) : ∀ l : List ℤ, Odd ((toggled p l).countP fun k => P k) ↔ Odd ((l.countP fun k => P k) + if P p then 1 else 0)
  | [] => by simp [toggled, List.countP_cons]
  | q :: l => by
    unfold toggled; simp only [decide_eq_true_iff]; split
    · rename_i h; subst h; rw [List.countP_cons]; by_cases h : P q <;> simp [h, Nat.odd_add]
    · have := toggled_parity P p l
      rw [List.countP_cons, List.countP_cons, add_right_comm]
      by_cases h : P q
      · simp only [h, decide_true, if_true, Nat.odd_add_one, this]
      · simpa [h] using this

/-- Between the west end and the east end nothing changes when a sheet is cut. -/
theorem cropped_odds {l : List Edge} (hl : Rises l) {west east : ℤ} {x : ℝ} (x1 : (west : ℝ) ≤ x) (x2 : x < east) :
    Odds (cropped l west east low high) (x, y) ↔ Odds l (x, y) := by
  have start : Odds (within low high l) (x, y) ↔ Odds l (x, y) := by unfold Odds; rw [within_count y1 y2 _ (fun e h => h.1) l]
  rw [← start]
  have hl' : Rises (within low high l) := fun e he => hl e (by rw [within_eq] at he; exact (List.mem_filter.1 he).1)
  unfold cropped; simp only
  generalize within low high l = k at hl'
  have ends_ : ∀ k : List Edge, Rises k → (Odd ((ends_east k west east low high).countP fun h : ℤ => (h : ℝ) ≤ y) ↔
      Odd (k.countP fun e => is_west e west low high = false ∧ is_east e east low high = true ∧ Act y e)) := by
    intro k; induction k with
    | nil => intro _; simp [ends_east]
    | cons e k ih =>
      intro hk; have ih := ih (fun f hf => hk f (List.mem_cons_of_mem _ hf)); have he := hk e (by simp)
      have he' : (e.low : ℝ) < e.high := by exact_mod_cast he.2
      have a : ((most low e.low : ℤ) : ℝ) ≤ y ↔ (e.low : ℝ) ≤ y := by rw [most_eq]; push_cast; exact ⟨fun h => (le_max_right _ _).trans h, fun h => max_le y1 h⟩
      have b : ((least high e.high : ℤ) : ℝ) ≤ y ↔ (e.high : ℝ) ≤ y := by
        rw [least_eq]; push_cast; constructor
        · intro h; rcases min_le_iff.1 h with h | h; exacts [absurd y2 (not_lt.2 h), h]
        · exact fun h => (min_le_right _ _).trans h
      unfold ends_east; simp only [Bool.and_eq_true]
      rw [List.countP_cons]
      by_cases c : no (is_west e west low high) = true ∧ is_east e east low high = true
      · have c1 : is_west e west low high = false := by have := c.1; unfold no at this; cases h : is_west e west low high <;> simp [h] at this ⊢
        rw [if_pos c, toggled_parity y1 y2 (fun h : ℤ => (h : ℝ) ≤ y), Nat.odd_add, toggled_parity y1 y2 (fun h : ℤ => (h : ℝ) ≤ y), Nat.odd_add, ih, Nat.odd_add (m := k.countP _)]
        simp only [a, b, c1, c.2, true_and, Act]
        by_cases h1 : (e.low : ℝ) ≤ y <;> by_cases h2 : (e.high : ℝ) ≤ y
        · simp [h1, h2, not_lt.2 h2]
        · simp [h1, h2, not_le.1 h2]
        · exact absurd (he'.le.trans h2) h1
        · simp [h1, h2]
      · rw [if_neg c, ih]
        have : ¬ (is_west e west low high = false ∧ is_east e east low high = true ∧ Act y e) := fun ⟨h1, h2, _⟩ => c ⟨by simp [no, h1], h2⟩
        simp [this]
  have up : ∀ L : List ℤ, (uprights L east high).countP (fun e => Hit (x, y) e) = L.countP fun h : ℤ => (h : ℝ) ≤ y := by
    intro L; induction L with
    | nil => simp [uprights]
    | cons h L ih =>
      unfold uprights; simp only [decide_eq_true_iff]; split
      · rename_i hh; rw [List.countP_cons, List.countP_cons, ih]; congr 1
        have hh' : (0 : ℝ) < high - h := by have : (h : ℝ) < high := by exact_mod_cast hh
                                            linarith
        have : Hit (x, y) { part := 0, low := h, high := high, cut := east * (high - h), lean := 0, rise := high - h } ↔ (h : ℝ) ≤ y := by
          unfold Hit Act ex; simp only; push_cast
          rw [mul_zero, add_zero, mul_div_cancel_right₀ _ hh'.ne']; exact ⟨fun h => h.1.1, fun h => ⟨⟨h, y2⟩, x2⟩⟩
        simp only [this]
      · rename_i hh; rw [List.countP_cons, ih]
        have : ¬ (h : ℝ) ≤ y := by have : (high : ℝ) ≤ h := by exact_mod_cast not_lt.1 hh
                                   intro k; linarith
        simp [this]
  have put : ∀ (k R : List Edge), Rises k → (Odd ((between k west east low high R).countP fun e => Hit (x, y) e) ↔
      Odd ((k.countP fun e => ¬ (is_west e west low high = false ∧ is_east e east low high = true ∧ Act y e) ∧ Hit (x, y) e) + R.countP fun e => Hit (x, y) e)) := by
    intro k R; induction k with
    | nil => intro _; simp [between]
    | cons e k ih =>
      intro hk; have ih := ih (fun f hf => hk f (List.mem_cons_of_mem _ hf)); have he := hk e (by simp)
      unfold between; simp only [Bool.or_eq_true]; rw [List.countP_cons]; split
      · rename_i c; rw [ih]
        have : ¬ (¬ (is_west e west low high = false ∧ is_east e east low high = true ∧ Act y e) ∧ Hit (x, y) e) := by
          rintro ⟨h1, h2⟩
          have bl := between_line y1 y2 he h2.1
          have nw : is_west e west low high = false := by
            rw [Bool.eq_false_iff]; intro h; have := (bl west).1 h; have := h2.2; simp only at this; linarith
          rcases c with c | c
          · rw [nw] at c; exact absurd c (by simp)
          · exact h1 ⟨nw, c, h2.1⟩
        simp only [this, decide_false, Bool.false_eq_true, if_false, add_zero]
      · rename_i c; push Not at c; rw [List.countP_cons]
        have : (¬ (is_west e west low high = false ∧ is_east e east low high = true ∧ Act y e) ∧ Hit (x, y) e) ↔ Hit (x, y) e := and_iff_right fun h => c.2 h.2.1
        simp only [this]
        by_cases h : Hit (x, y) e
        · simp only [h, decide_true, if_true]; rw [Nat.odd_add_one, add_right_comm, Nat.odd_add_one, ih]
        · simpa [h] using ih
  unfold Odds; rw [put _ _ hl', up, Nat.odd_add, ← Nat.not_odd_iff_even, ends_ _ hl', Nat.not_odd_iff_even, ← Nat.odd_add]
  have : ∀ k : List Edge, Rises k → ((k.countP fun e => ¬ (is_west e west low high = false ∧ is_east e east low high = true ∧ Act y e) ∧ Hit (x, y) e) +
      k.countP fun e => is_west e west low high = false ∧ is_east e east low high = true ∧ Act y e) = k.countP fun e => Hit (x, y) e := by
    intro k; induction k with
    | nil => intro _; simp
    | cons e k ih =>
      intro hk; have ih := ih (fun f hf => hk f (List.mem_cons_of_mem _ hf)); have he := hk e (by simp)
      simp only [List.countP_cons]; rw [← ih]
      by_cases h : is_west e west low high = false ∧ is_east e east low high = true ∧ Act y e
      · have hit : Hit (x, y) e := ⟨h.2.2, x2.trans_le ((between_line y1 y2 he h.2.2 east).2 h.2.1)⟩
        simp only [h, hit, not_true, false_and, decide_false, decide_true, Bool.false_eq_true, if_false, and_self, if_true]; ring
      · simp only [h, not_false_iff, true_and, decide_false, Bool.false_eq_true, if_false]; ring
  rw [this k hl']
end

theorem cropped_rises {l : List Edge} (hl : Rises l) (west east low high : ℤ) : Rises (cropped l west east low high) := by
  have a : ∀ (k R : List Edge), Rises k → Rises R → Rises (between k west east low high R) := by
    intro k R; induction k with
    | nil => intro _ h; exact h
    | cons e k ih =>
      intro hk hR; have ih := ih (fun f hf => hk f (List.mem_cons_of_mem _ hf)) hR
      unfold between; split
      · exact ih
      · intro f hf; rcases List.mem_cons.1 hf with rfl | hf; exacts [hk _ (by simp), ih f hf]
  have b : ∀ L : List ℤ, Rises (uprights L east high) := by
    intro L; induction L with
    | nil => simp [Rises, uprights]
    | cons h L ih =>
      unfold uprights; simp only [decide_eq_true_iff]; split
      · rename_i hh; intro f hf; rcases List.mem_cons.1 hf with rfl | hf; exacts [⟨by simp only; omega, hh⟩, ih f hf]
      · exact ih
  exact a _ _ (fun e he => hl e (by rw [within_eq] at he; exact (List.mem_filter.1 he).1)) (b _)

/-! ## Sheets that hold others -/

section
variable {low high : ℤ} {y : ℝ} (y1 : (low : ℝ) ≤ y) (y2 : y < high)
include y1 y2

theorem spans_act {e : Edge} (h : spans e low high = true) : Act y e := by
  unfold spans at h; simp only [Bool.and_eq_true, decide_eq_true_iff] at h
  have h1 : (e.low : ℝ) ≤ low := by exact_mod_cast h.1
  have h2 : (high : ℝ) ≤ e.high := by exact_mod_cast h.2
  exact ⟨h1.trans y1, y2.trans_le h2⟩
theorem not_east {e f : Edge} (he : 0 < e.rise) (hf : 0 < f.rise) (h1 : not_east_of e f low = true) (h2 : not_east_of e f high = true) : ex e y ≤ ex f y := by
  have he' : (0 : ℝ) < e.rise := by exact_mod_cast he
  have hf' : (0 : ℝ) < f.rise := by exact_mod_cast hf
  unfold not_east_of line_at at h1 h2; rw [decide_eq_true_iff] at h1 h2
  have h1' : ((e.cut : ℝ) + low * e.lean) * f.rise ≤ (f.cut + low * f.lean) * e.rise := by exact_mod_cast h1
  have h2' : ((e.cut : ℝ) + high * e.lean) * f.rise ≤ (f.cut + high * f.lean) * e.rise := by exact_mod_cast h2
  unfold ex; rw [div_le_div_iff₀ he' hf']
  set c : ℝ := e.lean * f.rise - f.lean * e.rise with hc
  rcases le_total 0 c with h | h
  · have := mul_nonneg h (sub_nonneg.2 y2.le); rw [hc] at this; nlinarith
  · have := mul_nonneg (neg_nonneg.2 h) (sub_nonneg.2 y1); rw [hc] at this; nlinarith

/-- What `strait_of` says of a sheet. -/
theorem strait_ok {l : List Edge} (hl : Rises l) : strait_of l low high = [] ∨ (∃ a, strait_of l low high = [a] ∧ (0 < a.rise ∧ a.low < a.high ∧ Act y a) ∧ ∀ x, Odds l (x, y) ↔ x < ex a y) ∨
    ∃ a b, strait_of l low high = [a, b] ∧ 0 < a.rise ∧ 0 < b.rise ∧ ∀ x, Odds l (x, y) ↔ x < ex a y ∧ ¬ x < ex b y := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
  · left; simp [strait_of]
  · by_cases h : spans a low high = true
    · have act := spans_act y1 y2 h
      right; left; exact ⟨a, by simp [strait_of, h, no], ⟨(hl a (by simp)).1, (hl a (by simp)).2, act⟩, fun x => by by_cases k : x < ex a y <;> simp [Odds, List.countP_cons, Hit, act, k]⟩
    · left; simp [strait_of, h, no]
  · have ha := (hl a (by simp)).1; have hb := (hl b (by simp)).1
    by_cases h : spans a low high = true
    · by_cases h' : spans b low high = true
      · have act := spans_act y1 y2 h; have act' := spans_act y1 y2 h'
        have odd : ∀ x, Odds [a, b] (x, y) ↔ ¬ (x < ex a y ↔ x < ex b y) := by
          intro x; unfold Odds; simp only [List.countP_cons, List.countP_nil, Hit, act, act', true_and, decide_eq_true_iff]
          by_cases k1 : x < ex a y <;> by_cases k2 : x < ex b y <;> simp [k1, k2]
        by_cases c1 : (not_east_of a b low && not_east_of a b high) = true
        · rw [Bool.and_eq_true] at c1; have le := not_east y1 y2 ha hb c1.1 c1.2
          right; right; refine ⟨b, a, by simp [strait_of, h, h', no, c1.1, c1.2], hb, ha, fun x => ?_⟩
          rw [odd]; constructor
          · intro k; by_cases k1 : x < ex a y
            · exact absurd (iff_of_true k1 (k1.trans_le le)) k
            · by_cases k2 : x < ex b y; exacts [⟨k2, k1⟩, absurd (iff_of_false k1 k2) k]
          · rintro ⟨k2, k1⟩ k; exact k1 (k.2 k2)
        · by_cases c2 : (not_east_of b a low && not_east_of b a high) = true
          · have c1' : (not_east_of a b low && not_east_of a b high) = false := by simpa using c1
            rw [Bool.and_eq_true] at c2; have le := not_east y1 y2 hb ha c2.1 c2.2
            right; right; refine ⟨a, b, by simp only [strait_of, h, h', no, c1', c2.1, c2.2]; simp, ha, hb, fun x => ?_⟩
            rw [odd]; constructor
            · intro k; by_cases k1 : x < ex b y
              · exact absurd (iff_of_true (k1.trans_le le) k1) k
              · by_cases k2 : x < ex a y; exacts [⟨k2, k1⟩, absurd (iff_of_false k2 k1) k]
            · rintro ⟨k2, k1⟩ k; exact k1 (k.1 k2)
          · left; simp only [strait_of, h, h', no]; simp only [Bool.not_eq_true] at c1 c2; simp [c1, c2]
      · left; simp [strait_of, h, h', no]
    · left; simp [strait_of, h, no]
  · left; by_cases h : spans a low high = true <;> simp [strait_of, h, no]

theorem held_ok {l k : List Edge} (hl : Rises l) (hk : Rises k) (h : is_held (strait_of l low high) (strait_of k low high) low high = true) (x : ℝ) (o : Odds l (x, y)) : Odds k (x, y) := by
  rcases strait_ok y1 y2 hl with e | ⟨a, e, a0, ha⟩ | ⟨a, b, e, a0, b0, ha⟩ <;> rcases strait_ok y1 y2 hk with e' | ⟨c, e', c0, hc⟩ | ⟨c, d, e', c0, d0, hc⟩ <;>
    simp only [e, e', is_held, Bool.and_eq_true, Bool.false_eq_true, and_false, and_true] at h
  · rw [ha] at o; rw [hc]; exact o.trans_le (not_east y1 y2 a0.1 c0.1 h.1 h.2)
  · rw [ha] at o; rw [hc]; exact o.1.trans_le (not_east y1 y2 a0 c0.1 h.1 h.2)
  · rw [ha] at o; rw [hc]; exact ⟨o.1.trans_le (not_east y1 y2 a0 c0 h.1 h.2.1), fun k => o.2 (k.trans_le (not_east y1 y2 d0 b0 h.2.2.1 h.2.2.2))⟩

/-- The point is in one of the sheets. -/
def Any (l : List (List Edge)) (p : Pt) : Prop := ∃ s ∈ l, Odds s p

theorem some_holds_ok (x : ℝ) {l : List Edge} (hl : Rises l) : ∀ others : List (List Edge), (∀ s ∈ others, Rises s) → some_holds others (strait_of l low high) low high = true → Odds l (x, y) → Any others (x, y)
  | [], _, h, _ => by simp [some_holds] at h
  | k :: others, hs, h, o => by
    unfold some_holds at h; rw [Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨k, by simp, held_ok y1 y2 hl (hs k (by simp)) h x o⟩
    · obtain ⟨s, m, t⟩ := some_holds_ok x hl others (fun s m => hs s (List.mem_cons_of_mem _ m)) h o; exact ⟨s, List.mem_cons_of_mem _ m, t⟩
theorem not_held_ok (x : ℝ) {l : List Edge} (hl : Rises l) : ∀ others : List (List Edge), (∀ s ∈ others, Rises s) → (∀ s ∈ not_held others (strait_of l low high) low high, s ∈ others) ∧
    (Any others (x, y) → Odds l (x, y) ∨ Any (not_held others (strait_of l low high) low high) (x, y))
  | [], _ => ⟨by simp [not_held], fun h => Or.inr h⟩
  | k :: others, hs => by
    obtain ⟨a, b⟩ := not_held_ok x hl others (fun s m => hs s (List.mem_cons_of_mem _ m))
    unfold not_held; split
    · rename_i c; refine ⟨fun s m => List.mem_cons_of_mem _ (a s m), ?_⟩
      rintro ⟨s, m, o⟩; rcases List.mem_cons.1 m with rfl | m
      · exact Or.inl (held_ok y1 y2 (hs _ (by simp)) hl c x o)
      · exact b ⟨s, m, o⟩
    · refine ⟨fun s m => ?_, ?_⟩
      · rcases List.mem_cons.1 m with rfl | m; exacts [by simp, List.mem_cons_of_mem _ (a s m)]
      · rintro ⟨s, m, o⟩; rcases List.mem_cons.1 m with rfl | m
        · exact Or.inr ⟨s, by simp, o⟩
        · rcases b ⟨s, m, o⟩ with h | ⟨t, m, o⟩; exacts [Or.inl h, Or.inr ⟨t, List.mem_cons_of_mem _ m, o⟩]
theorem with_sheet_ok (x : ℝ) {l : List Edge} (hl : Rises l) {others : List (List Edge)} (hs : ∀ s ∈ others, Rises s) :
    (Any (with_sheet l others low high) (x, y) ↔ Odds l (x, y) ∨ Any others (x, y)) := by
  rcases l with _ | ⟨e, l⟩
  · simp [with_sheet, Odds]
  set k := e :: l with hk
  have un : with_sheet k others low high = if some_holds others (strait_of k low high) low high then others else k :: not_held others (strait_of k low high) low high := by rw [hk]; rfl
  rw [un]; split
  · rename_i c; exact ⟨Or.inr, fun h => h.elim (some_holds_ok y1 y2 x hl others hs c) id⟩
  · obtain ⟨a, b⟩ := not_held_ok y1 y2 x hl others hs
    constructor
    · rintro ⟨s, m, o⟩; rcases List.mem_cons.1 m with rfl | m; exacts [Or.inl o, Or.inr ⟨s, a s m, o⟩]
    · rintro (o | h)
      · exact ⟨k, by simp, o⟩
      · rcases b h with o | ⟨s, m, o⟩; exacts [⟨k, by simp, o⟩, ⟨s, List.mem_cons_of_mem _ m, o⟩]
end

theorem with_sheet_sub {l : List Edge} {others : List (List Edge)} {low high : ℤ} : ∀ s ∈ with_sheet l others low high, s = l ∨ s ∈ others := by
  have a : ∀ (g : List Edge) (others : List (List Edge)), ∀ s ∈ not_held others g low high, s ∈ others := by
    intro g others; induction others with
    | nil => simp [not_held]
    | cons k o ih => intro s m; unfold not_held at m; split at m
                     · exact List.mem_cons_of_mem _ (ih s m)
                     · rcases List.mem_cons.1 m with rfl | m; exacts [by simp, List.mem_cons_of_mem _ (ih s m)]
  intro s m; unfold with_sheet at m; rcases l with _ | ⟨e, l⟩
  · exact Or.inr m
  · simp only at m; split at m
    · exact Or.inr m
    · rcases List.mem_cons.1 m with rfl | m; exacts [Or.inl rfl, Or.inr (a _ _ s m)]
theorem sheets_left_rises (west east low high : ℤ) : ∀ l : List (List Edge), (∀ s ∈ l, Rises s) → ∀ s ∈ sheets_left l west east low high, Rises s
  | [], _, s, m => by simp [sheets_left] at m
  | g :: l, h, s, m => by
    rcases with_sheet_sub s m with rfl | m
    · exact cropped_rises (h g (by simp)) _ _ _ _
    · exact sheets_left_rises west east low high l (fun s m => h s (List.mem_cons_of_mem _ m)) s m
theorem sheets_left_ok {west east low high : ℤ} {x y : ℝ} (y1 : (low : ℝ) ≤ y) (y2 : y < high) (x1 : (west : ℝ) ≤ x) (x2 : x < east) : ∀ l : List (List Edge), (∀ s ∈ l, Rises s) →
    (Any (sheets_left l west east low high) (x, y) ↔ Any l (x, y))
  | [], _ => by simp [sheets_left]
  | g :: l, h => by
    have h' : ∀ s ∈ l, Rises s := fun s m => h s (List.mem_cons_of_mem _ m)
    unfold sheets_left; rw [with_sheet_ok y1 y2 x (cropped_rises (h g (by simp)) _ _ _ _) (sheets_left_rises west east low high l h'), sheets_left_ok y1 y2 x1 x2 l h', cropped_odds y1 y2 (h g (by simp)) x1 x2]
    unfold Any; rw [List.exists_mem_cons_iff]
theorem some_full_ok {east low high : ℤ} {x y : ℝ} (y1 : (low : ℝ) ≤ y) (y2 : y < high) (x2 : x < east) : ∀ l : List (List Edge), (∀ s ∈ l, Rises s) → some_full l east low high = true → Any l (x, y)
  | [], _, h => by simp [some_full] at h
  | g :: l, hs, h => by
    unfold some_full at h; rw [Bool.or_eq_true] at h
    rcases h with h | h
    · refine ⟨g, by simp, ?_⟩
      rcases strait_ok y1 y2 (hs g (by simp)) with e | ⟨a, e, a0, ha⟩ | ⟨a, b, e, a0, b0, ha⟩ <;> simp only [e, Bool.false_eq_true] at h
      rw [ha]; exact x2.trans_le ((between_line y1 y2 ⟨a0.1, a0.2.1⟩ a0.2.2 east).2 h)
    · obtain ⟨s, m, o⟩ := some_full_ok y1 y2 x2 l (fun s m => hs s (List.mem_cons_of_mem _ m)) h; exact ⟨s, List.mem_cons_of_mem _ m, o⟩

end Shapes
