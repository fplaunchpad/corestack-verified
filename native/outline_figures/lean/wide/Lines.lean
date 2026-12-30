import Wings
import Order

/-! A line is inside when a piece of one of its edges with a length above 0 is in the wide outline. `Vox.line_in` looks at one part or piece at a time. -/
noncomputable section
open Classical
namespace Shapes
open Vox

/-! ## Pieces of the way from 0 to 1 -/

/-- Some piece with a length above 0 is in the set. -/
def Fat (T : ℝ → Prop) : Prop := ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ ∀ t, a ≤ t → t ≤ b → T t
/-- Each piece has a smaller one that is in the set or outside of it. -/
def Plain (T : ℝ → Prop) : Prop := ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ c d, a ≤ c ∧ c < d ∧ d ≤ b ∧ ((∀ t, c ≤ t → t ≤ d → T t) ∨ ∀ t, c ≤ t → t ≤ d → ¬ T t)

theorem fat_mono {T V : ℝ → Prop} (h : ∀ t, 0 ≤ t → t ≤ 1 → T t → V t) (f : Fat T) : Fat V := by
  obtain ⟨a, b, a0, ab, b1, k⟩ := f; exact ⟨a, b, a0, ab, b1, fun t h1 h2 => h t (a0.trans h1) (h2.trans b1) (k t h1 h2)⟩
/-- A piece that is in finitely many plain sets together has a smaller one that is in one of them. -/
theorem fat_union {α : Type} (T : α → ℝ → Prop) : ∀ l : List α, (∀ x ∈ l, Plain (T x)) → ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → (∀ t, a ≤ t → t ≤ b → ∃ x ∈ l, T x t) → ∃ x ∈ l, Fat (T x)
  | [], _, a, b, _, ab, _, h => by obtain ⟨x, hx, -⟩ := h a le_rfl ab.le; simp at hx
  | x :: l, H, a, b, a0, ab, b1, h => by
    obtain ⟨c, d, ac, cd, db, k | k⟩ := H x (by simp) a b a0 ab b1
    · exact ⟨x, by simp, c, d, a0.trans ac, cd, db.trans b1, k⟩
    · obtain ⟨y, hy, f⟩ := fat_union T l (fun y hy => H y (List.mem_cons_of_mem _ hy)) c d (a0.trans ac) cd (db.trans b1) fun t h1 h2 => by
        obtain ⟨y, hy, ht⟩ := h t (ac.trans h1) (h2.trans db)
        rcases List.mem_cons.1 hy with rfl | hy; exacts [absurd ht (k t h1 h2), ⟨y, hy, ht⟩]
      exact ⟨y, List.mem_cons_of_mem _ hy, f⟩

theorem plain_convex {T : ℝ → Prop} (h : ∀ x y t, T x → T y → x ≤ t → t ≤ y → T t) : Plain T := by
  intro a b a0 ab b1
  by_cases two : ∃ x y, a ≤ x ∧ x < y ∧ y ≤ b ∧ T x ∧ T y
  · obtain ⟨x, y, h1, h2, h3, h4, h5⟩ := two; exact ⟨x, y, h1, h2, h3, Or.inl fun t k1 k2 => h x y t h4 h5 k1 k2⟩
  · push Not at two
    by_cases low : ∃ x, a ≤ x ∧ x ≤ (a + b) / 2 ∧ T x
    · obtain ⟨x, h1, h2, h3⟩ := low
      exact ⟨(a + 3 * b) / 4, b, by linarith, by linarith, le_rfl, Or.inr fun t k1 k2 => two x t h1 (by linarith) k2 h3⟩
    · push Not at low; exact ⟨a, (a + b) / 2, le_rfl, by linarith, by linarith, Or.inr fun t k1 k2 => low t k1 k2⟩

/-- Between two neighbours in a finite set the property does not change. -/
def Steady (T : ℝ → Prop) (F : List ℝ) : Prop := ∀ a b : ℝ, 0 ≤ a → b ≤ 1 → (∀ v ∈ F, v ≤ a ∨ b ≤ v) → ∀ t s, a < t → t < b → a < s → s < b → (T t ↔ T s)
theorem free_piece : ∀ (F : List ℝ) (a b : ℝ), a < b → ∃ c d, a ≤ c ∧ c < d ∧ d ≤ b ∧ ∀ v ∈ F, v ≤ c ∨ d ≤ v
  | [], a, b, h => ⟨a, b, le_rfl, h, le_rfl, by simp⟩
  | v :: F, a, b, h => by
    obtain ⟨c, d, h1, h2, h3, h4⟩ := free_piece F a b h
    rcases le_or_gt v c with h5 | h5
    · exact ⟨c, d, h1, h2, h3, by simpa using ⟨Or.inl h5, h4⟩⟩
    · refine ⟨c, min v d, h1, lt_min h5 h2, (min_le_right _ _).trans h3, ?_⟩
      intro w hw; rcases List.mem_cons.1 hw with rfl | hw
      · exact Or.inr (min_le_left _ _)
      · exact (h4 w hw).imp id (fun h => (min_le_right _ _).trans h)
theorem plain_steady {T : ℝ → Prop} {F : List ℝ} (h : Steady T F) : Plain T := by
  intro a b a0 ab b1
  obtain ⟨c, d, h1, h2, h3, h4⟩ := free_piece F a b ab
  have st := h c d (a0.trans h1) (h3.trans b1) h4
  refine ⟨(3 * c + d) / 4, (c + 3 * d) / 4, by linarith, by linarith, by linarith, ?_⟩
  by_cases k : T ((c + d) / 2)
  · exact Or.inl fun t k1 k2 => (st _ _ (by linarith) (by linarith) (by linarith) (by linarith)).1 k
  · exact Or.inr fun t k1 k2 => fun ht => k ((st _ _ (by linarith) (by linarith) (by linarith) (by linarith)).1 ht)

/-! ## What changes evenly on the way -/

def height (w : Wish) (t : ℝ) : ℝ := w.start + t * w.change
/-- `F` has the place where the sign changes, when it is between the ends. -/
def Marks (w : Wish) (F : List ℝ) : Prop := ∀ r : ℝ, 0 < r → r < 1 → (w.change : ℝ) ≠ 0 → height w r = 0 → r ∈ F
theorem sign_steady {w : Wish} {F : List ℝ} (h : Marks w F) {a b : ℝ} (a0 : 0 ≤ a) (b1 : b ≤ 1) (hf : ∀ v ∈ F, v ≤ a ∨ b ≤ v) {t s : ℝ} (t1 : a < t) (t2 : t < b) (s1 : a < s) (s2 : s < b) :
    (0 < height w t ↔ 0 < height w s) ∧ (0 ≤ height w t ↔ 0 ≤ height w s) := by
  by_cases hc : (w.change : ℝ) = 0
  · simp [height, hc]
  set r : ℝ := -w.start / w.change with hr
  have e : ∀ t, height w t = (t - r) * w.change := by intro t; unfold height; rw [hr]; field_simp; ring
  have out : r ≤ a ∨ b ≤ r := by
    by_cases h1 : 0 < r
    · by_cases h2 : r < 1
      · exact hf r (h r h1 h2 hc (by rw [e]; ring))
      · right; linarith
    · left; linarith
  rw [e, e]
  rcases lt_or_gt_of_ne hc with c | c <;> rcases out with o | o
  · have h1 : (t - r) * w.change < 0 := mul_neg_of_pos_of_neg (by linarith) c
    have h2 : (s - r) * w.change < 0 := mul_neg_of_pos_of_neg (by linarith) c
    constructor <;> constructor <;> intro h <;> linarith
  · have h1 : 0 < (t - r) * w.change := mul_pos_of_neg_of_neg (by linarith) c
    have h2 : 0 < (s - r) * w.change := mul_pos_of_neg_of_neg (by linarith) c
    constructor <;> constructor <;> intro h <;> linarith
  · have h1 : 0 < (t - r) * w.change := mul_pos (by linarith) c
    have h2 : 0 < (s - r) * w.change := mul_pos (by linarith) c
    constructor <;> constructor <;> intro h <;> linarith
  · have h1 : (t - r) * w.change < 0 := mul_neg_of_neg_of_pos (by linarith) c
    have h2 : (s - r) * w.change < 0 := mul_neg_of_neg_of_pos (by linarith) c
    constructor <;> constructor <;> intro h <;> linarith

abbrev pt (p q : Corner) (t : ℝ) : Pt := Asked.onWay (p, q) t
theorem pt_x (p q : Corner) (t : ℝ) : (pt p q t).1 = p.x + t * (q.x - p.x) := by simp [pt, Asked.onWay, cast]; ring
theorem pt_y (p q : Corner) (t : ℝ) : (pt p q t).2 = p.y + t * (q.y - p.y) := by simp [pt, Asked.onWay, cast]; ring
theorem west_height (e : Edge) (p q : Corner) (t : ℝ) : height (west_of e p q) t = off e (pt p q t) := by
  unfold height off; rw [pt_x, pt_y]; simp only [west_of]; push_cast; ring
theorem hit_off {e : Edge} (he : 0 < e.rise) (p : Pt) : Hit p e ↔ (0 : ℝ) ≤ p.2 - e.low ∧ ¬ (0 : ℝ) ≤ p.2 - e.high ∧ 0 < off e p := by
  have he' : (0 : ℝ) < e.rise := by exact_mod_cast he
  unfold Hit Act ex off; rw [lt_div_iff₀ he', and_assoc, sub_nonneg, sub_nonneg, not_le]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor <;> intro h <;> linarith

/-! ## A part of the outline -/

theorem turn_of_eq (w : Wish) (rest : List Place) : turn_of w rest = rest ∨ ∃ v : Place, turn_of w rest = v :: rest ∧ 0 < v.below ∧ 0 < pos v ∧ pos v < 1 := by
  have made : ∀ a b : ℤ, 0 < b → 0 < a ∧ a < b → 0 < pos ⟨a, b, 0⟩ ∧ pos ⟨a, b, 0⟩ < 1 := by
    intro a b hb h; have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    exact ⟨div_pos (by exact_mod_cast h.1) hb', (div_lt_one hb').2 (by exact_mod_cast h.2)⟩
  unfold turn_of; simp only [decide_eq_true_iff, Bool.and_eq_true]
  by_cases c0 : w.change = 0
  · left; simp only [c0, if_true]
  by_cases c : 0 < w.change
  · simp only [c0, c, if_true, if_false]; split
    · rename_i k; exact Or.inr ⟨_, rfl, c, made _ _ c k⟩
    · exact Or.inl rfl
  · have c1 : 0 < 0 - w.change := by omega
    simp only [c0, c, if_false]; split
    · rename_i k; exact Or.inr ⟨_, rfl, c1, made _ _ c1 k⟩
    · exact Or.inl rfl
theorem turn_of_mem {w : Wish} {rest : List Place} {p : Place} (h : p ∈ turn_of w rest) : p ∈ rest ∨ 0 < p.below ∧ 0 < pos p ∧ pos p < 1 := by
  rcases turn_of_eq w rest with e | ⟨v, e, k⟩ <;> rw [e] at h
  · exact Or.inl h
  · rcases List.mem_cons.1 h with rfl | h; exacts [Or.inr k, Or.inl h]
theorem turn_of_rest {w : Wish} {rest : List Place} {p : Place} (h : p ∈ rest) : p ∈ turn_of w rest := by
  rcases turn_of_eq w rest with e | ⟨v, e, -⟩ <;> rw [e]; exacts [h, List.mem_cons_of_mem _ h]
theorem turn_of_marks (w : Wish) (rest : List Place) : Marks w ((turn_of w rest).map pos) := by
  intro r r0 r1 hc hr
  have hc' : w.change ≠ 0 := by exact_mod_cast hc
  have e : r * w.change = -w.start := by unfold height at hr; linarith
  unfold turn_of; simp only [decide_eq_true_iff, hc', if_false, Bool.and_eq_true]
  rcases lt_or_gt_of_ne hc' with c | c
  · have c' : (w.change : ℝ) < 0 := by exact_mod_cast c
    have n : ¬ 0 < w.change := by omega
    have a : 0 < w.start := by have : (0 : ℝ) < w.start := by nlinarith
                               exact_mod_cast this
    have b : w.start < 0 - w.change := by have : (w.start : ℝ) < 0 - w.change := by nlinarith
                                          exact_mod_cast this
    simp only [n, if_false, a, b, and_self, if_true, List.map_cons, List.mem_cons]; left; simp only [pos]; push_cast
    rw [eq_div_iff (by linarith)]; linarith
  · have c' : (0 : ℝ) < w.change := by exact_mod_cast c
    have a : 0 < 0 - w.start := by have : (0 : ℝ) < 0 - w.start := by nlinarith
                                   exact_mod_cast this
    have b : 0 - w.start < w.change := by have : (0 : ℝ) - w.start < w.change := by nlinarith
                                          exact_mod_cast this
    simp only [c, if_true, a, b, and_self, List.map_cons, List.mem_cons]; left; simp only [pos]; push_cast
    rw [eq_div_iff c'.ne']; linarith
theorem turns_rest {p q : Corner} {rest : List Place} {v : Place} (h : v ∈ rest) : ∀ l : List Edge, v ∈ turns l p q rest
  | [] => h
  | e :: l => turn_of_rest (turn_of_rest (turn_of_rest (turns_rest h l)))
theorem turns_mem {p q : Corner} {rest : List Place} {v : Place} : ∀ l : List Edge, v ∈ turns l p q rest → v ∈ rest ∨ 0 < v.below ∧ 0 < pos v ∧ pos v < 1
  | [], h => Or.inl h
  | e :: l, h => by
    rcases turn_of_mem h with h | h
    · rcases turn_of_mem h with h | h
      · rcases turn_of_mem h with h | h; exacts [turns_mem l h, Or.inr h]
      · exact Or.inr h
    · exact Or.inr h
theorem Marks.mono {w : Wish} {F G : List ℝ} (h : Marks w F) (s : ∀ v ∈ F, v ∈ G) : Marks w G := fun r a b c d => s r (h r a b c d)
theorem turns_marks {p q : Corner} (rest : List Place) : ∀ l : List Edge, ∀ e ∈ l, let F := (turns l p q rest).map pos
    Marks { start := p.y - e.low, change := q.y - p.y } F ∧ Marks { start := p.y - e.high, change := q.y - p.y } F ∧ Marks (west_of e p q) F
  | [], _, h => by simp at h
  | f :: l, e, h => by
    have sub : ∀ (w : Wish) (r : List Place), ∀ v ∈ r.map pos, v ∈ (turn_of w r).map pos := fun w r v hv => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv; exact List.mem_map_of_mem (turn_of_rest hx)
    intro F; rcases List.mem_cons.1 h with rfl | h
    · exact ⟨turn_of_marks _ _, (turn_of_marks _ _).mono (sub _ _), ((turn_of_marks _ _).mono (sub _ _)).mono (sub _ _)⟩
    · obtain ⟨a, b, c⟩ := turns_marks rest l e h
      have all : ∀ v ∈ (turns l p q rest).map pos, v ∈ F := fun v hv => sub _ _ v (sub _ _ v (sub _ _ v hv))
      exact ⟨a.mono all, b.mono all, c.mono all⟩

theorem odds_steady {l : List Edge} (hr : ∀ e ∈ l, 0 < e.rise) (p q : Corner) {F : List ℝ}
    (hF : ∀ e ∈ l, Marks { start := p.y - e.low, change := q.y - p.y } F ∧ Marks { start := p.y - e.high, change := q.y - p.y } F ∧ Marks (west_of e p q) F) : Steady (fun t => Odds l (pt p q t)) F := by
  intro a b a0 b1 hf t s t1 t2 s1 s2
  have : (l.countP fun e => Hit (pt p q t) e) = l.countP fun e => Hit (pt p q s) e := by
    refine List.countP_congr fun e he => ?_
    obtain ⟨h1, h2, h3⟩ := hF e he
    have g1 := (sign_steady h1 a0 b1 hf t1 t2 s1 s2).2; have g2 := (sign_steady h2 a0 b1 hf t1 t2 s1 s2).2; have g3 := (sign_steady h3 a0 b1 hf t1 t2 s1 s2).1
    have low : ∀ (z : ℤ) (t : ℝ), height { start := p.y - z, change := q.y - p.y } t = (pt p q t).2 - z := by intro z t; unfold height; rw [pt_y]; push_cast; ring
    rw [low, low] at g1 g2; rw [west_height, west_height] at g3
    simp only [decide_eq_true_iff, hit_off (hr e he), g1, g2, g3]
  simp only [Odds, this]

theorem level_eq (lo hi : ℤ) : ∀ l : List Edge, level_with l lo hi = l.filter fun e => e.low ≤ hi ∧ lo ≤ e.high
  | [] => rfl
  | e :: l => by unfold level_with; rw [level_eq lo hi l]; by_cases h : e.low ≤ hi <;> by_cases h2 : lo ≤ e.high <;> simp [h, h2]
theorem level_odds (l : List Edge) {lo hi : ℤ} {p : Pt} (h1 : (lo : ℝ) ≤ p.2) (h2 : p.2 ≤ hi) : Odds (level_with l lo hi) p ↔ Odds l p := by
  unfold Odds; rw [level_eq, List.countP_filter]
  have : (l.countP fun e => decide (Hit p e) && decide (e.low ≤ hi ∧ lo ≤ e.high)) = l.countP fun e => decide (Hit p e) := by
    refine List.countP_congr fun e _ => ?_
    simp only [Bool.and_eq_true, decide_eq_true_iff, and_iff_left_iff_imp]
    rintro ⟨⟨a, b⟩, -⟩
    constructor
    · exact_mod_cast a.trans h2
    · exact_mod_cast h1.trans b.le
  rw [this]
theorem pt_box (p q : Corner) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) : Near (box_of p q) (pt p q t) := by
  have mid : ∀ a b : ℤ, ((least a b : ℤ) : ℝ) ≤ a + t * (b - a) ∧ (a : ℝ) + t * (b - a) ≤ ((most a b : ℤ) : ℝ) := by
    intro a b; rw [least_eq, most_eq]; push_cast
    rcases le_total (a : ℝ) b with h | h
    · rw [min_eq_left h, max_eq_right h]; constructor <;> nlinarith [mul_nonneg t0 (sub_nonneg.2 h), mul_nonneg (sub_nonneg.2 t1) (sub_nonneg.2 h)]
    · rw [min_eq_right h, max_eq_left h]; constructor <;> nlinarith [mul_nonneg t0 (sub_nonneg.2 h), mul_nonneg (sub_nonneg.2 t1) (sub_nonneg.2 h)]
  unfold box_of Near; simp only [pt_x, pt_y]; exact ⟨(mid _ _).1, (mid _ _).2, (mid _ _).1, (mid _ _).2⟩

theorem middle_iff {l : List Edge} (hr : ∀ e ∈ l, 0 < e.rise) (p q : Corner) : ∀ (behind : List Place) (a : Place), 0 < a.below → Fine behind →
    (middle_in l p q a behind = true ↔ ∃ s ∈ (a :: behind).zip behind, pos s.1 < pos s.2 ∧ Odds l (pt p q ((pos s.1 + pos s.2) / 2)))
  | [], a, _, _ => by simp [middle_in]
  | b :: later, a, ha, hf => by
    have hb := hf b (by simp)
    have ih := middle_iff hr p q later b hb (fun x hx => hf x (List.mem_cons_of_mem _ hx))
    have ha' : (0 : ℝ) < a.below := by exact_mod_cast ha
    have hb' : (0 : ℝ) < b.below := by exact_mod_cast hb
    unfold middle_in; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff, List.zip_cons_cons, List.exists_mem_cons_iff, ih]
    refine or_congr_left (and_congr ?_ ?_)
    · simp only [pos]; rw [div_lt_div_iff₀ ha' hb']; exact_mod_cast Iff.rfl
    · rw [odd_hits_ok _ _ (by positivity) l hr]
      have e : (((p.x * (2 * a.below * b.below) + (a.above * b.below + b.above * a.below) * (q.x - p.x) : ℤ) : ℝ) / ((2 * a.below * b.below : ℤ) : ℝ),
          ((p.y * (2 * a.below * b.below) + (a.above * b.below + b.above * a.below) * (q.y - p.y) : ℤ) : ℝ) / ((2 * a.below * b.below : ℤ) : ℝ)) = pt p q ((pos a + pos b) / 2) := by
        ext
        · rw [pt_x]; simp only [pos]; push_cast; field_simp
        · rw [pt_y]; simp only [pos]; push_cast; field_simp
      rw [e]
theorem next_free : ∀ L : List Place, InOrder L → ∀ s ∈ L.zip L.tail, ∀ v ∈ L, pos v ≤ pos s.1 ∨ pos s.2 ≤ pos v
  | [], _, _, h, _, _ => by simp at h
  | [a], _, _, h, _, _ => by simp at h
  | a :: b :: L, h, s, hs, v, hv => by
    have h1 := List.pairwise_cons.1 h
    simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hs
    rcases hs with rfl | hs
    · rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inl le_rfl
      · rcases List.mem_cons.1 hv with rfl | hv; exacts [Or.inr le_rfl, Or.inr ((List.pairwise_cons.1 h1.2).1 v hv)]
    · rcases List.mem_cons.1 hv with rfl | hv
      · left; exact h1.1 _ (List.of_mem_zip hs).1
      · exact next_free (b :: L) h1.2 s hs v hv
theorem next_over (a : ℝ) : ∀ L : List Place, (∀ x ∈ L.head?, pos x ≤ a) → (∃ z ∈ L, a < pos z) → ∃ s ∈ L.zip L.tail, pos s.1 ≤ a ∧ a < pos s.2
  | [], _, h => by simp at h
  | [x], h, ⟨z, hz, h2⟩ => by have := h x (by simp); simp at hz; subst hz; linarith
  | x :: y :: L, h, ⟨z, hz, h2⟩ => by
    have hx := h x (by simp)
    by_cases hy : a < pos y
    · exact ⟨(x, y), by simp, hx, hy⟩
    · push Not at hy
      have hz' : z ∈ y :: L := by rcases List.mem_cons.1 hz with rfl | hz; exacts [by linarith, hz]
      obtain ⟨s, hs, h3⟩ := next_over a (y :: L) (by simpa using hy) ⟨z, hz', h2⟩
      exact ⟨s, by simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons]; exact Or.inr hs, h3⟩

theorem through_wing_ok (r : List (List Corner)) (p q : Corner) :
    (through_wing { wing_box := part_box r .nothing, wing_edges := part_edges 0 r [] } p q = true ↔ Fat fun t => InPart (pt p q t) (part r)) ∧ Plain fun t => InPart (pt p q t) (part r) := by
  set l := level_with (part_edges 0 r []) (least p.y q.y) (most p.y q.y) with hl
  have rise : ∀ e ∈ l, 0 < e.rise := fun e he => part_rise r e (by rw [hl, level_eq] at he; exact (List.mem_filter.1 he).1)
  set one : Place := { above := 1, below := 1, of_part := 0 } with h1
  set zero_ : Place := { above := 0, below := 1, of_part := 0 } with h0
  have p1 : pos one = 1 := by simp [pos, h1]
  have p0 : pos zero_ = 0 := by simp [pos, h0]
  set T := turns l p q [one] with hT
  have mem : ∀ v ∈ T, 0 < v.below ∧ 0 < pos v ∧ pos v ≤ 1 := by
    intro v hv; rcases turns_mem l hv with h | h
    · simp only [List.mem_singleton] at h; subst h; exact ⟨by simp [h1], by rw [p1]; norm_num, p1.le⟩
    · exact ⟨h.1, h.2.1, h.2.2.le⟩
  have fine : Fine T := fun v hv => (mem v hv).1
  obtain ⟨o1, o2⟩ := sorted_ok fine
  have mem' : ∀ v ∈ sorted T, 0 < v.below ∧ 0 < pos v ∧ pos v ≤ 1 := fun v hv => mem v (o2.mem_iff.1 hv)
  have same : ∀ t, 0 ≤ t → t ≤ 1 → (Odds l (pt p q t) ↔ InPart (pt p q t) (part r)) := by
    intro t t0 t1; have b := pt_box p q t0 t1; rw [← part_odds, hl]; exact level_odds _ b.2.2.1 b.2.2.2
  have st : Steady (fun t => Odds l (pt p q t)) (T.map pos) := odds_steady rise p q fun e he => turns_marks [one] l e he
  constructor
  · unfold through_wing; simp only [Bool.and_eq_true]; rw [← hl, ← h1, ← hT, ← h0, middle_iff rise p q _ _ (by simp [h0]) (fun v hv => (mem' v hv).1)]
    have order : InOrder (zero_ :: sorted T) := List.pairwise_cons.2 ⟨fun v hv => by rw [p0]; exact (mem' v hv).2.1.le, o1⟩
    have bounds : ∀ v ∈ zero_ :: sorted T, 0 ≤ pos v ∧ pos v ≤ 1 := by
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv; exacts [by rw [p0]; norm_num, ⟨(mem' v hv).2.1.le, (mem' v hv).2.2⟩]
    have free : ∀ s ∈ (zero_ :: sorted T).zip (sorted T), ∀ v ∈ T.map pos, v ≤ pos s.1 ∨ pos s.2 ≤ v := by
      intro s hs v hv; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
      exact next_free _ order s hs x (List.mem_cons_of_mem _ (o2.mem_iff.2 hx))
    constructor
    · rintro ⟨-, s, hs, h2, h3⟩
      have b1 := bounds s.1 (List.of_mem_zip hs).1; have b2 := bounds s.2 (List.mem_cons_of_mem _ (List.of_mem_zip hs).2)
      have k := st (pos s.1) (pos s.2) b1.1 b2.2 (free s hs)
      exact ⟨(3 * pos s.1 + pos s.2) / 4, (pos s.1 + 3 * pos s.2) / 4, by linarith, by linarith, by linarith, fun t t1 t2 =>
        (same t (by linarith) (by linarith)).1 ((k _ _ (by linarith) (by linarith) (by linarith) (by linarith)).1 h3)⟩
    · rintro ⟨a, b, a0, ab, b1, h⟩
      refine ⟨touches_ok (part_box_has (h a le_rfl ab.le)).close (pt_box p q a0 (ab.le.trans b1)), ?_⟩
      obtain ⟨s, hs, s1, s2⟩ := next_over a (zero_ :: sorted T) (by simp [p0, a0]) ⟨one, List.mem_cons_of_mem _ (o2.mem_iff.2 (turns_rest (by simp) l)), by rw [p1]; linarith⟩
      have hs' : s ∈ (zero_ :: sorted T).zip (sorted T) := by simpa using hs
      have b1' := bounds s.1 (List.of_mem_zip hs').1; have b2 := bounds s.2 (List.mem_cons_of_mem _ (List.of_mem_zip hs').2)
      have k := st (pos s.1) (pos s.2) b1'.1 b2.2 (free s hs')
      refine ⟨s, hs', s1.trans_lt s2, ?_⟩
      have m1 : a < min b (pos s.2) := lt_min ab s2
      have m2 := min_le_left b (pos s.2); have m3 := min_le_right b (pos s.2)
      set c := (a + min b (pos s.2)) / 2 with hc
      exact (k c _ (by linarith) (by linarith) (by linarith) (by linarith)).1 ((same c (by linarith) (by linarith)).2 (h c (by linarith) (by linarith)))
  · intro a b a0 ab b1
    obtain ⟨c, d, h1, h2, h3, h4⟩ := plain_steady st a b a0 ab b1
    refine ⟨c, d, h1, h2, h3, h4.imp (fun h t t1 t2 => (same t (by linarith) (by linarith)).1 (h t t1 t2)) (fun h t t1 t2 k => h t t1 t2 ((same t (by linarith) (by linarith)).2 k))⟩

/-! ## A piece -/

theorem some_left_ok : ∀ (l : List Wish) (lo hi : Fraction), Good lo → Good hi →
    (some_left l lo hi = true ↔ ∃ a b : ℝ, val lo ≤ a ∧ a < b ∧ b ≤ val hi ∧ ∀ w ∈ l, ∀ t, a ≤ t → t ≤ b → 0 ≤ height w t)
  | [], lo, hi, h1, h2 => by
    have h1' : (0 : ℝ) < lo.d := by exact_mod_cast h1
    have h2' : (0 : ℝ) < hi.d := by exact_mod_cast h2
    unfold some_left; simp only [decide_eq_true_iff, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    have : lo.n * hi.d < hi.n * lo.d ↔ val lo < val hi := by unfold val; rw [div_lt_div_iff₀ h1' h2']; exact_mod_cast Iff.rfl
    rw [this]; exact ⟨fun h => ⟨_, _, le_rfl, h, le_rfl⟩, fun ⟨a, b, x, y, z⟩ => by linarith⟩
  | w :: l, lo, hi, h1, h2 => by
    have h1' : (0 : ℝ) < lo.d := by exact_mod_cast h1
    have h2' : (0 : ℝ) < hi.d := by exact_mod_cast h2
    unfold some_left; simp only [decide_eq_true_iff, List.mem_cons, forall_eq_or_imp]
    split
    · rename_i c; rw [Bool.and_eq_true, decide_eq_true_iff, some_left_ok l lo hi h1 h2]
      have e : ∀ t, height w t = w.start := by intro t; simp [height, c]
      constructor
      · rintro ⟨h, a, b, x, y, z, k⟩; exact ⟨a, b, x, y, z, fun t _ _ => by rw [e]; exact_mod_cast h, k⟩
      · rintro ⟨a, b, x, y, z, h, k⟩; exact ⟨by have := h a le_rfl y.le; rw [e] at this; exact_mod_cast this, a, b, x, y, z, k⟩
    · rename_i c0; split
      · rename_i c
        have c' : (0 : ℝ) < w.change := by exact_mod_cast c
        set r : Fraction := { n := 0 - w.start, d := w.change } with hr
        have gr : Good r := c
        have key : ∀ t, 0 ≤ height w t ↔ val r ≤ t := by intro t; unfold height val; rw [hr]; simp only; push_cast; rw [div_le_iff₀ c']; constructor <;> intro h <;> linarith
        have cmp : lo.n * w.change < (0 - w.start) * lo.d ↔ val lo < val r := by unfold val; rw [hr]; simp only; rw [div_lt_div_iff₀ h1' c']; exact_mod_cast Iff.rfl
        split
        · rename_i k; rw [cmp] at k; rw [some_left_ok l r hi gr h2]
          constructor
          · rintro ⟨a, b, x, y, z, h⟩; exact ⟨a, b, k.le.trans x, y, z, fun t t1 _ => (key t).2 (x.trans t1), h⟩
          · rintro ⟨a, b, x, y, z, h, h'⟩; exact ⟨a, b, (key a).1 (h a le_rfl y.le), y, z, h'⟩
        · rename_i k; rw [cmp] at k; push Not at k; rw [some_left_ok l lo hi h1 h2]
          constructor
          · rintro ⟨a, b, x, y, z, h⟩; exact ⟨a, b, x, y, z, fun t t1 _ => (key t).2 (k.trans (x.trans t1)), h⟩
          · rintro ⟨a, b, x, y, z, h, h'⟩; exact ⟨a, b, x, y, z, h'⟩
      · rename_i c
        have c1 : 0 < 0 - w.change := by omega
        have c' : (0 : ℝ) < ((0 - w.change : ℤ) : ℝ) := by exact_mod_cast c1
        set r : Fraction := { n := w.start, d := 0 - w.change } with hr
        have gr : Good r := c1
        have key : ∀ t, 0 ≤ height w t ↔ t ≤ val r := by intro t; unfold height val; rw [hr]; simp only; rw [le_div_iff₀ c']; push_cast; constructor <;> intro h <;> linarith
        have cmp : w.start * hi.d < hi.n * (0 - w.change) ↔ val r < val hi := by unfold val; rw [hr]; simp only; rw [div_lt_div_iff₀ c' h2']; exact_mod_cast Iff.rfl
        split
        · rename_i k; rw [cmp] at k; rw [some_left_ok l lo r h1 gr]
          constructor
          · rintro ⟨a, b, x, y, z, h⟩; exact ⟨a, b, x, y, z.trans k.le, fun t _ t2 => (key t).2 (t2.trans z), h⟩
          · rintro ⟨a, b, x, y, z, h, h'⟩; exact ⟨a, b, x, y, (key b).1 (h b y.le le_rfl), h'⟩
        · rename_i k; rw [cmp] at k; push Not at k; rw [some_left_ok l lo hi h1 h2]
          constructor
          · rintro ⟨a, b, x, y, z, h⟩; exact ⟨a, b, x, y, z, fun t _ t2 => (key t).2 (t2.trans (z.trans k)), h⟩
          · rintro ⟨a, b, x, y, z, h, h'⟩; exact ⟨a, b, x, y, z, h'⟩

theorem wishes_iff (g : Piece) (p q : Corner) (t : ℝ) : (∀ w ∈ wishes g p q, 0 ≤ height w t) ↔ Within g (pt p q t) := by
  unfold wishes Within
  simp only [east_wishes_eq, west_wishes_eq, List.append_nil, List.mem_cons, List.mem_append, List.mem_map, forall_eq_or_imp, or_imp, forall_and, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, forall_eq]
  have a : height { start := p.y - g.bottom, change := q.y - p.y } t = (pt p q t).2 - g.bottom := by unfold height; rw [pt_y]; push_cast; ring
  have b : height { start := g.top - p.y, change := p.y - q.y } t = g.top - (pt p q t).2 := by unfold height; rw [pt_y]; push_cast; ring
  have c : ∀ e, height (east_of e p q) t = -off e (pt p q t) := by intro e; rw [← west_height]; unfold height east_of; push_cast; ring
  simp only [a, b, c, west_height, sub_nonneg, Left.nonneg_neg_iff]
theorem through_piece_ok (g : Piece) (p q : Corner) : (through_piece g p q = true ↔ Fat fun t => Within g (pt p q t)) ∧ Plain fun t => Within g (pt p q t) := by
  constructor
  · unfold through_piece; rw [some_left_ok _ _ _ (by norm_num [Good]) (by norm_num [Good])]; unfold Fat
    have a : val { n := 0, d := 1 } = 0 := by simp [val]
    have b : val { n := 1, d := 1 } = 1 := by simp [val]
    rw [a, b]; simp only [← wishes_iff]
    exact exists_congr fun a => exists_congr fun b => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ⟨fun h t t1 t2 w hw => h w hw t t1 t2, fun h w hw t t1 t2 => h t t1 t2 w hw⟩
  · refine plain_convex fun x y t hx hy xt ty => ?_
    simp only [← wishes_iff] at hx hy ⊢
    intro w hw; have h1 := hx w hw; have h2 := hy w hw; unfold height at *
    rcases le_total (0 : ℝ) w.change with h | h <;> nlinarith

/-! ## A line -/

theorem through_wings_ok (p q : Corner) : ∀ o : List (List (List Corner)), through_wings (wings_of o) p q = true ↔ ∃ r ∈ o, Fat fun t => InPart (pt p q t) (part r)
  | [] => by simp [wings_of, through_wings]
  | r :: o => by unfold wings_of through_wings; simp only [Bool.or_eq_true, through_wings_ok p q o, (through_wing_ok r p q).1, List.exists_mem_cons_iff]
theorem through_hem_ok {m n : ℤ} (hm : 0 < m) (hn : 0 < n) (p q : Corner) : ∀ l : List Hem, (∀ h ∈ l, ∃ s : Corner × Corner, h = hem_of m s.1 s.2) →
    (through_hem (rim m n) l p q = true ↔ ∃ h ∈ l, Fat fun t => Around m n (h.near_end, h.far_end) (pt p q t))
  | [], _ => by simp [through_hem]
  | h :: l, H => by
    have ih := through_hem_ok hm hn p q l (fun h' hh => H h' (List.mem_cons_of_mem _ hh)); obtain ⟨s, rfl⟩ := H h (by simp)
    unfold through_hem; simp only [Bool.or_eq_true, Bool.and_eq_true, ih, List.exists_mem_cons_iff, (through_piece_ok _ p q).1]
    refine or_congr_left ?_
    have a := fun t => (around_iff hm hn s (pt p q t)).1
    simp only [hem_of] at a ⊢; simp only [a]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    obtain ⟨x, y, x0, xy, y1, k⟩ := h
    exact touches_ok (around_box hm hn (k x le_rfl xy.le)) (pt_box p q x0 (xy.le.trans y1))

theorem edge_ok (m n : ℤ) (o : List (List (List Corner))) (hn : 0 < n) (p q : Corner) : edge_in (region_of m n o) p q = true ↔ Asked.SomeIn (p, q) (Asked.Wide m n o) := by
  have ne : no (decide (p.x = q.x) && decide (p.y = q.y)) = true ↔ p ≠ q := by
    unfold no; obtain ⟨a, b⟩ := p; obtain ⟨c, d⟩ := q; simp only [ne_eq, Corner.mk.injEq]; by_cases h1 : a = c <;> by_cases h2 : b = d <;> simp [h1, h2]
  unfold edge_in; rw [Bool.and_eq_true, ne]; unfold Asked.SomeIn
  refine and_congr_right fun _ => ?_
  change _ ↔ Fat fun t => pt p q t ∈ Asked.Wide m n o
  rw [Bool.or_eq_true]; unfold region_of; simp only [through_wings_ok, decide_eq_true_iff]
  by_cases hm : 0 < m
  · simp only [hm, if_true]
    rw [through_hem_ok hm hn p q _ (fun h hh => by obtain ⟨s, -, e⟩ := (all_hems_mem m h o).1 hh; exact ⟨s, e⟩)]
    constructor
    · rintro (⟨r, hr, f⟩ | ⟨h, hh, f⟩)
      · exact fat_mono (fun t _ _ k => Or.inl ((inShape_map _ _).2 ⟨r, hr, k⟩)) f
      · obtain ⟨s, hs, rfl⟩ := (all_hems_mem m h o).1 hh; exact fat_mono (fun t _ _ k => Or.inr ⟨hm, s, hs, k⟩) f
    · rintro ⟨a, b, a0, ab, b1, k⟩
      let T : List (List Corner) ⊕ Hem → ℝ → Prop := fun x t => match x with | .inl r => InPart (pt p q t) (part r) | .inr h => Around m n (h.near_end, h.far_end) (pt p q t)
      obtain ⟨x, hx, f⟩ := fat_union T (o.map .inl ++ (all_hems m o).map .inr) (by
          intro x hx; simp only [List.mem_append, List.mem_map] at hx
          rcases hx with ⟨r, -, rfl⟩ | ⟨h, hh, rfl⟩
          · exact (through_wing_ok r p q).2
          · have := (through_piece_ok (piece_of (rim m n) h.near_end h.far_end) p q).2
            simp only [fun t => (around_iff hm hn (h.near_end, h.far_end) (pt p q t)).1] at this; exact this) a b a0 ab b1 (by
          intro t t1 t2; rcases k t t1 t2 with h | ⟨-, s, hs, h⟩
          · obtain ⟨r, hr, h⟩ := (inShape_map _ _).1 h; exact ⟨.inl r, by simp [hr], h⟩
          · exact ⟨.inr (hem_of m s.1 s.2), by simp only [List.mem_append, List.mem_map]; exact Or.inr ⟨_, (all_hems_mem m _ o).2 ⟨s, hs, rfl⟩, rfl⟩, h⟩)
      simp only [List.mem_append, List.mem_map] at hx
      rcases hx with ⟨r, hr, rfl⟩ | ⟨h, hh, rfl⟩
      · exact Or.inl ⟨r, hr, f⟩
      · exact Or.inr ⟨h, hh, f⟩
  · simp only [hm, if_false, through_hem, Bool.false_eq_true, or_false]
    constructor
    · rintro ⟨r, hr, f⟩; exact fat_mono (fun t _ _ k => Or.inl ((inShape_map _ _).2 ⟨r, hr, k⟩)) f
    · rintro ⟨a, b, a0, ab, b1, k⟩
      refine fat_union (fun r t => InPart (pt p q t) (part r)) o (fun r _ => (through_wing_ok r p q).2) a b a0 ab b1 fun t t1 t2 => ?_
      rcases k t t1 t2 with h | ⟨h, -⟩; exacts [(inShape_map _ _).1 h, absurd h hm]

/-- **A line.** -/
theorem line_ok (m n : ℤ) (o : List (List (List Corner))) (l : List (List Corner)) (hn : 0 < n) :
    line_in (region_of m n o) l = true ↔ ∃ w ∈ l, ∃ s ∈ Asked.next w, Asked.SomeIn s (Asked.Wide m n o) := by
  have way : ∀ w : List Corner, way_in (region_of m n o) w = true ↔ ∃ s ∈ Asked.next w, Asked.SomeIn s (Asked.Wide m n o) := by
    intro w; induction w with
    | nil => simp [way_in, Asked.next]
    | cons a w ih =>
      rcases w with _ | ⟨b, w⟩
      · simp [way_in, Asked.next]
      · unfold way_in; simp only [Bool.or_eq_true, ih, edge_ok m n o hn]; simp only [Asked.next, List.tail_cons, List.zip_cons_cons, List.exists_mem_cons_iff]
  induction l with
  | nil => simp [line_in]
  | cons w l ih => unfold line_in; simp only [Bool.or_eq_true, way, ih, List.exists_mem_cons_iff]

end Shapes
