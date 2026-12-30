import Level
import Mathlib.Data.List.Nodup

/-! Segments that meet only in their ends and bend where one follows another are given by what leaves each point in each direction. -/
set_option linter.all false
namespace Plane

def End (s : Seg) (p : Pt) : Prop := s.1 = p ∨ s.2 = p
/-- Conditions 2 to 4 for a list of segments. -/
structure Neat (l : List Seg) : Prop where
  ends : ∀ p, total (ends · p) l = 0
  apart : l.Pairwise fun s t => ∀ p, On s p → On t p → End s p ∧ End t p
  long : ∀ s ∈ l, s.1 ≠ s.2
  bent : ∀ p, ∀ s ∈ l, ∀ t ∈ l, s.2 = p → t.1 = p → l.countP (fun u => u.1 = p) = 1 → l.countP (fun u => u.2 = p) = 1 → (s.2.1 - s.1.1) * (t.2.2 - t.1.2) ≠ (s.2.2 - s.1.2) * (t.2.1 - t.1.1)

/-- The point that is `a` times `d` from `p`. -/
def go (p d : Pt) (a : ℚ) : Pt := (p.1 + a * d.1, p.2 + a * d.2)
theorem on_go {s : Seg} {p : Pt} (h : On s p) : ∃ a, 0 ≤ a ∧ a ≤ 1 ∧ p = go s.1 (s.2.1 - s.1.1, s.2.2 - s.1.2) a := by
  obtain ⟨o, x, y⟩ := h; unfold left at o
  by_cases h1 : s.2.1 - s.1.1 = 0
  · by_cases h2 : s.2.2 - s.1.2 = 0
    · refine ⟨0, le_rfl, zero_le_one, Prod.ext ?_ ?_⟩ <;> try simp only [go]
      · rcases x with x | x <;> linarith [x.1, x.2]
      · rcases y with y | y <;> linarith [y.1, y.2]
    · refine ⟨(p.2 - s.1.2) / (s.2.2 - s.1.2), ?_, ?_, Prod.ext ?_ ?_⟩ <;> try simp only [go]
      · rcases y with y | y
        · exact div_nonneg (by linarith [y.1]) (by linarith [y.1, y.2])
        · exact div_nonneg_of_nonpos (by linarith [y.2]) (by linarith [y.1, y.2])
      · rcases lt_or_gt_of_ne h2 with u | u
        · rw [div_le_one_of_neg u]; rcases y with y | y <;> linarith [y.1, y.2]
        · rw [div_le_one u]; rcases y with y | y <;> linarith [y.1, y.2]
      · rcases x with x | x <;> rw [h1, mul_zero, add_zero] <;> linarith [x.1, x.2]
      · field_simp <;> ring
  · refine ⟨(p.1 - s.1.1) / (s.2.1 - s.1.1), ?_, ?_, Prod.ext ?_ ?_⟩ <;> try simp only [go]
    · rcases x with x | x
      · exact div_nonneg (by linarith [x.1]) (by linarith [x.1, x.2])
      · exact div_nonneg_of_nonpos (by linarith [x.2]) (by linarith [x.1, x.2])
    · rcases lt_or_gt_of_ne h1 with u | u
      · rw [div_le_one_of_neg u]; rcases x with x | x <;> linarith [x.1, x.2]
      · rw [div_le_one u]; rcases x with x | x <;> linarith [x.1, x.2]
    · field_simp <;> ring
    · field_simp <;> linarith
theorem go_on {s : Seg} {a : ℚ} (h0 : 0 ≤ a) (h1 : a ≤ 1) : On s (go s.1 (s.2.1 - s.1.1, s.2.2 - s.1.2) a) := by
  have k : ∀ x y : ℚ, (x ≤ x + a * (y - x) ∧ x + a * (y - x) ≤ y) ∨ (y ≤ x + a * (y - x) ∧ x + a * (y - x) ≤ x) := fun x y => by
    rcases le_total x y with u | u
    · left; constructor <;> nlinarith
    · right; constructor <;> nlinarith
  exact ⟨by simp only [left, go]; ring, k _ _, k _ _⟩

/-! ## Leaving in a direction -/

/-- The segment goes on from `p` in the direction `d`, `Q = P + n d` and `p = P + m d`. -/
def Goes (s : Seg) (p d : Pt) : Prop := ∃ n m : ℚ, 0 ≤ m ∧ m < n ∧ s.2 = go s.1 d n ∧ p = go s.1 d m
/-- It has come to `p` from there. -/
def Came (s : Seg) (p d : Pt) : Prop := Goes (s.2, s.1) p d
theorem far_go (d p : Pt) (a : ℚ) : far d (go p d a) = far d p + a * (if d.2 = 0 then d.1 * d.1 else d.2 * d.2) := by unfold far go; split_ifs <;> ring
theorem size_pos {d : Pt} (h : d ≠ 0) : 0 < (if d.2 = 0 then d.1 * d.1 else d.2 * d.2) := by
  split_ifs with v
  · exact mul_self_pos.2 fun u => h (Prod.ext u v)
  · exact mul_self_pos.2 v
theorem goes_iff {s : Seg} {p d : Pt} (h : d ≠ 0) : Goes s p d ↔ (left s p = 0 ∧ (s.2.1 - s.1.1) * d.2 = (s.2.2 - s.1.2) * d.1) ∧ far d s.1 ≤ far d p ∧ far d p < far d s.2 := by
  have z := size_pos h
  constructor
  · rintro ⟨n, m, m0, mn, e, rfl⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · unfold left; rw [e]; simp only [go]; ring
    · rw [e]; simp only [go]; ring
    · rw [far_go]; nlinarith
    · rw [e, far_go, far_go]; nlinarith
  · rintro ⟨⟨o, c⟩, f1, f2⟩
    -- A point on the line through the first end in the direction `d`.
    have line : ∀ q : Pt, (q.1 - s.1.1) * d.2 = (q.2 - s.1.2) * d.1 → ∃ a, q = go s.1 d a := by
      intro q hq
      by_cases v : d.2 = 0
      · have u : d.1 ≠ 0 := fun u => h (Prod.ext u v)
        rw [v, mul_zero] at hq
        have y : q.2 = s.1.2 := by rcases mul_eq_zero.1 hq.symm with w | w; exacts [by linarith, absurd w u]
        refine ⟨(q.1 - s.1.1) / d.1, Prod.ext ?_ ?_⟩ <;> try simp only [go]
        · field_simp <;> ring
        · rw [v, y]; ring
      · refine ⟨(q.2 - s.1.2) / d.2, Prod.ext ?_ ?_⟩ <;> try simp only [go]
        · field_simp <;> linarith
        · field_simp <;> ring
    obtain ⟨n, hn⟩ := line s.2 c
    have long : s.2.1 - s.1.1 ≠ 0 ∨ s.2.2 - s.1.2 ≠ 0 := by
      by_contra x; push Not at x
      have : s.2 = s.1 := Prod.ext (by linarith [x.1]) (by linarith [x.2])
      rw [this] at f2; linarith
    have : (p.1 - s.1.1) * d.2 = (p.2 - s.1.2) * d.1 := by
      unfold left at o
      rcases long with x | x
      · apply mul_left_cancel₀ x
        have a : (s.2.1 - s.1.1) * ((p.1 - s.1.1) * d.2) = (p.1 - s.1.1) * ((s.2.2 - s.1.2) * d.1) := by rw [← c]; ring
        have b : (s.2.1 - s.1.1) * ((p.2 - s.1.2) * d.1) = ((s.2.2 - s.1.2) * (p.1 - s.1.1)) * d.1 := by rw [← sub_eq_zero.1 o]; ring
        rw [a, b]; ring
      · apply mul_left_cancel₀ x
        have a : (s.2.2 - s.1.2) * ((p.1 - s.1.1) * d.2) = ((s.2.1 - s.1.1) * (p.2 - s.1.2)) * d.2 := by rw [sub_eq_zero.1 o]; ring
        have b : (s.2.2 - s.1.2) * ((p.2 - s.1.2) * d.1) = (p.2 - s.1.2) * ((s.2.1 - s.1.1) * d.2) := by rw [c]; ring
        rw [a, b]; ring
    obtain ⟨m, hm⟩ := line p this
    rw [hm, far_go] at f1 f2; rw [hn, far_go] at f2
    exact ⟨n, m, by nlinarith, by nlinarith, hn, hm⟩
theorem came_iff {s : Seg} {p d : Pt} (h : d ≠ 0) : Came s p d ↔ (left s p = 0 ∧ (s.2.1 - s.1.1) * d.2 = (s.2.2 - s.1.2) * d.1) ∧ far d s.2 ≤ far d p ∧ far d p < far d s.1 := by
  unfold Came; rw [goes_iff h]
  have a : left (s.2, s.1) p = 0 ↔ left s p = 0 := by unfold left; constructor <;> intro x <;> linarith
  have b : (s.1.1 - s.2.1) * d.2 = (s.1.2 - s.2.2) * d.1 ↔ (s.2.1 - s.1.1) * d.2 = (s.2.2 - s.1.2) * d.1 := by constructor <;> intro x <;> linarith
  rw [a]; simp only [b]
theorem goes_leaves {s : Seg} {p d : Pt} (h : d ≠ 0) : leaves s p d = 1 ↔ Goes s p d := by
  rw [goes_iff h]; unfold leaves; split_ifs with a b c
  · simp [a, b]
  · simp only [b, and_false, iff_false]
  · simp only [b, and_false, iff_false]; norm_num
  · simp only [a, false_and, iff_false]; norm_num
theorem came_leaves {s : Seg} {p d : Pt} (h : d ≠ 0) : leaves s p d = -1 ↔ Came s p d := by
  rw [came_iff h]; unfold leaves; split_ifs with a b c
  · have : ¬ (far d s.2 ≤ far d p ∧ far d p < far d s.1) := by rintro ⟨x, y⟩; linarith [b.1, b.2]
    simp only [this, and_false, iff_false]
  · simp [a, c]
  · simp only [c, and_false, iff_false]
  · simp only [a, false_and, iff_false]
theorem leaves_other {s : Seg} {p d : Pt} : leaves s p d = 0 ∨ leaves s p d = 1 ∨ leaves s p d = -1 := by unfold leaves; split_ifs <;> simp

theorem go_inj {p d : Pt} (h : d ≠ 0) {a b : ℚ} (e : go p d a = go p d b) : a = b := by
  have := congrArg (far d) e; rw [far_go, far_go] at this; have z := size_pos h
  exact mul_right_cancel₀ z.ne' (by linarith)
theorem go_go (p d : Pt) (a b : ℚ) : go (go p d a) d b = go p d (a + b) := by unfold go; simp only [Prod.mk.injEq]; constructor <;> ring

/-- A little further it is inside the segment. -/
theorem goes_inside {s : Seg} {p d : Pt} (h : d ≠ 0) (g : Goes s p d) : Soon fun e => On s (go p d e) ∧ ¬ End s (go p d e) := by
  obtain ⟨n, m, m0, mn, e, rfl⟩ := g
  refine ⟨n - m, by linarith, fun c c0 c1 => ?_⟩
  have n0 : 0 < n := by linarith
  simp only [go_go]; refine ⟨?_, ?_⟩
  · have := go_on (s := s) (a := (m + c) / n) (by positivity) (by rw [div_le_one n0]; linarith)
    have q : go s.1 (s.2.1 - s.1.1, s.2.2 - s.1.2) ((m + c) / n) = go s.1 d (m + c) := by
      rw [e]; simp only [go, Prod.mk.injEq]; constructor <;> field_simp <;> ring
    rwa [q] at this
  · rintro (x | x)
    · have : go s.1 d 0 = go s.1 d (m + c) := by rw [← x]; simp [go]
      linarith [go_inj h this]
    · rw [e] at x; linarith [go_inj h x]
theorem on_back {s : Seg} {p : Pt} : On (s.2, s.1) p ↔ On s p := by
  unfold On left; constructor
  · rintro ⟨a, b, c⟩; exact ⟨by linarith, b.symm, c.symm⟩
  · rintro ⟨a, b, c⟩; exact ⟨by linarith, b.symm, c.symm⟩
theorem leaves_inside {s : Seg} {p d : Pt} (h : d ≠ 0) (g : leaves s p d ≠ 0) : Soon fun e => On s (go p d e) ∧ ¬ End s (go p d e) := by
  rcases leaves_other (s := s) (p := p) (d := d) with x | x | x
  · exact absurd x g
  · exact goes_inside h ((goes_leaves h).1 x)
  · refine (goes_inside h ((came_leaves h).1 x)).mono fun e _ y => ⟨on_back.1 y.1, fun z => y.2 (Or.symm z)⟩

/-- In a neat list at most one segment leaves a point in a direction or comes from there. -/
theorem one_leaves {l : List Seg} (n : Neat l) {p d : Pt} (h : d ≠ 0) : l.Pairwise fun s t => ¬ (leaves s p d ≠ 0 ∧ leaves t p d ≠ 0) :=
  n.apart.imp fun {s t} a ⟨x, y⟩ => by
    obtain ⟨e, _, u, v⟩ := ((leaves_inside h x).and (leaves_inside h y)).one; exact u.2 (a _ u.1 v.1).1
theorem total_one {f : Seg → ℤ} : ∀ {l : List Seg}, (l.Pairwise fun s t => ¬ (f s ≠ 0 ∧ f t ≠ 0)) → ∀ s ∈ l, f s ≠ 0 → total f l = f s
  | [], _, s, h, _ => by simp at h
  | a :: l, w, s, h, g => by
    rw [List.pairwise_cons] at w; simp only [total, List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · have : total f l = 0 := by
        rw [total_same (g := fun _ => 0) fun t ht => by by_contra x; exact w.1 t ht ⟨g, x⟩]; simp [total]
      unfold total at this; rw [this, add_zero]
    · have : f a = 0 := by by_contra x; exact w.1 s h ⟨x, g⟩
      have i := total_one w.2 s h g; unfold total at i; rw [this, i, zero_add]
theorem total_some {f : Seg → ℤ} {l : List Seg} (h : total f l ≠ 0) : ∃ s ∈ l, f s ≠ 0 := by
  by_contra x; push Not at x; apply h; rw [total_same (g := fun _ => 0) x]; simp [total]

/-- The same segments leave each point in each direction. -/
def Alike (k l : List Seg) : Prop := ∀ p d : Pt, d ≠ 0 → total (leaves · p d) k = total (leaves · p d) l
theorem Alike.symm {k l : List Seg} (h : Alike k l) : Alike l k := fun p d d0 => (h p d d0).symm
theorem move {k l : List Seg} (nk : Neat k) (nl : Neat l) (h : Alike k l) {p d : Pt} (d0 : d ≠ 0) {s : Seg} (hs : s ∈ k) (g : leaves s p d ≠ 0) :
    ∃ t ∈ l, leaves t p d = leaves s p d := by
  have a := total_one (one_leaves nk (p := p) d0) s hs g
  have b : total (leaves · p d) l ≠ 0 := by rw [← h p d d0, a]; exact g
  obtain ⟨t, ht, u⟩ := total_some b
  exact ⟨t, ht, by rw [← total_one (one_leaves nl (p := p) d0) t ht u, ← h p d d0, a]⟩
theorem pair_of {r : Seg → Seg → Prop} : ∀ {l : List Seg}, l.Pairwise r → (∀ s t, r s t → r t s) → ∀ {s t : Seg}, s ∈ l → t ∈ l → s ≠ t → r s t
  | [], _, _, s, _, h, _, _ => by simp at h
  | a :: l, w, y, s, t, hs, ht, ne => by
    rw [List.pairwise_cons] at w
    rcases List.mem_cons.1 hs with e | hs' <;> rcases List.mem_cons.1 ht with f | ht'
    exacts [absurd (e.trans f.symm) ne, e ▸ w.1 t ht', f ▸ y _ _ (w.1 s hs'), pair_of w.2 y hs' ht' ne]
theorem Neat.meet {l : List Seg} (n : Neat l) {s t : Seg} (hs : s ∈ l) (ht : t ∈ l) (ne : s ≠ t) {p : Pt} (a : On s p) (b : On t p) : End s p ∧ End t p :=
  pair_of n.apart (fun _ _ x p a b => (x p b a).symm) hs ht ne p a b
theorem Neat.same {l : List Seg} (n : Neat l) {s t : Seg} (hs : s ∈ l) (ht : t ∈ l) {p d : Pt} (h : d ≠ 0) (a : leaves s p d ≠ 0) (b : leaves t p d ≠ 0) : s = t := by
  by_contra ne; obtain ⟨e, _, u, v⟩ := ((leaves_inside h a).and (leaves_inside h b)).one; exact u.2 (n.meet hs ht ne u.1 v.1).1
theorem mid {s : Seg} (h : s.1 ≠ s.2) : On s (go s.1 (s.2.1 - s.1.1, s.2.2 - s.1.2) (1 / 2)) ∧ ¬ End s (go s.1 (s.2.1 - s.1.1, s.2.2 - s.1.2) (1 / 2)) := by
  refine ⟨go_on (by norm_num) (by norm_num), ?_⟩
  rintro (x | x) <;> have a := congrArg Prod.fst x <;> have b := congrArg Prod.snd x <;> simp only [go] at a b <;> exact h (Prod.ext (by linarith) (by linarith))
theorem Neat.nodup {l : List Seg} (n : Neat l) : l.Nodup :=
  (n.apart.imp_of_mem fun {s t} hs _ x (e : s = t) => by subst e; have m := mid (n.long s hs); exact m.2 (x _ m.1 m.1).1)
theorem goes_on {s : Seg} {p d : Pt} (h : Goes s p d) : On s p := by
  obtain ⟨n, m, m0, mn, e, rfl⟩ := h; have n0 : 0 < n := by linarith
  have := go_on (s := s) (a := m / n) (by positivity) (by rw [div_le_one n0]; exact mn.le)
  have q : go s.1 (s.2.1 - s.1.1, s.2.2 - s.1.2) (m / n) = go s.1 d m := by rw [e]; simp only [go, Prod.mk.injEq]; constructor <;> field_simp <;> ring
  rwa [q] at this
theorem came_on {s : Seg} {p d : Pt} (h : Came s p d) : On s p := on_back.1 (goes_on h)
/-- The way from one point to another. -/
def way (p q : Pt) : Pt := (q.1 - p.1, q.2 - p.2)
theorem way_ne {p q : Pt} (h : p ≠ q) : way p q ≠ 0 := fun x => h (Prod.ext (by have := congrArg Prod.fst x; simp only [way, Prod.fst_zero] at this; linarith) (by have := congrArg Prod.snd x; simp only [way, Prod.snd_zero] at this; linarith))
theorem go_way (p q : Pt) : go p (way p q) 1 = q := Prod.ext (by simp only [go, way]; ring) (by simp only [go, way]; ring)
theorem goes_first (s : Seg) : Goes s s.1 (way s.1 s.2) := ⟨1, 0, le_rfl, one_pos, (go_way _ _).symm, by simp [go]⟩
theorem came_last (s : Seg) : Came s s.2 (way s.2 s.1) := goes_first (s.2, s.1)
theorem count_one {l : List Seg} (n : l.Nodup) {f : Seg → Prop} [DecidablePred f] {s : Seg} (hs : s ∈ l) (h : f s) (o : ∀ t ∈ l, f t → t = s) : l.countP (fun u => f u) = 1 := by
  rw [← List.count_eq_one_of_mem n hs, List.count]; refine List.countP_congr fun t ht => ?_
  simp only [decide_eq_true_eq, beq_iff_eq]; exact ⟨o t ht, fun e => e ▸ h⟩

/-- An end of a segment of one list is not inside a segment of the other. -/
theorem end_not_inside {k l : List Seg} (nk : Neat k) (nl : Neat l) (h : Alike k l) {s t : Seg} (hs : s ∈ k) (ht : t ∈ l) {p : Pt} (e : End s p) (o : On t p) : End t p := by
  by_contra i
  have tl := nl.long t ht; have d0 := way_ne tl; have d1 := way_ne tl.symm
  obtain ⟨a, a0, a1, hp⟩ := on_go o
  change p = go t.1 (way t.1 t.2) a at hp
  have a0 : 0 < a := lt_of_le_of_ne a0 fun x => i (Or.inl (by rw [hp, ← x]; simp [go]))
  have a1 : a < 1 := lt_of_le_of_ne a1 fun x => i (Or.inr (by rw [hp, x, go_way]))
  have g : Goes t p (way t.1 t.2) := ⟨1, a, a0.le, a1, (go_way _ _).symm, hp⟩
  have c : Came t p (way t.2 t.1) := ⟨1, 1 - a, by linarith, by linarith, (go_way _ _).symm, by rw [hp]; simp only [go, way, Prod.mk.injEq]; constructor <;> ring⟩
  have g' := (goes_leaves d0).2 g; have c' := (came_leaves d1).2 c
  obtain ⟨s1, h1, e1⟩ := move nl nk h.symm d0 ht (by rw [g']; norm_num)
  obtain ⟨s2, h2, e2⟩ := move nl nk h.symm d1 ht (by rw [c']; norm_num)
  rw [g'] at e1; rw [c'] at e2
  have G := (goes_leaves d0).1 e1; have C := (came_leaves d1).1 e2
  have os : On s p := by
    rcases e with e | e
    · rw [← e]; exact goes_on (goes_first s)
    · rw [← e]; exact came_on (came_last s)
  have begins : s1.1 = p := by
    have : End s1 p := by
      by_cases x : s = s1
      · rw [← x]; exact e
      · exact (nk.meet hs h1 x os (goes_on G)).2
    rcases this with x | x
    · exact x
    · exfalso; obtain ⟨n, m, _, mn, u, v⟩ := G; rw [u, v] at x; linarith [go_inj d0 x]
  have stops : s2.2 = p := by
    have : End s2 p := by
      by_cases x : s = s2
      · rw [← x]; exact e
      · exact (nk.meet hs h2 x os (came_on C)).2
    rcases this with x | x
    · exfalso; obtain ⟨n, m, _, mn, u, v⟩ := C; simp only at u v; rw [u, v] at x; linarith [go_inj d1 x]
    · exact x
  -- What leaves p in a direction in which t does not go would meet t in p.
  have only : ∀ d : Pt, d ≠ 0 → ∀ u ∈ k, leaves u p d ≠ 0 → leaves t p d = leaves u p d := by
    intro d hd u hu x
    obtain ⟨t', ht', y⟩ := move nk nl h hd hu x
    by_cases z : t' = t
    · rw [← z]; exact y
    · exfalso; apply i
      have : On t' p := by
        rcases leaves_other (s := t') (p := p) (d := d) with w | w | w
        · rw [← y] at x; exact absurd w x
        · exact goes_on ((goes_leaves hd).1 w)
        · exact came_on ((came_leaves hd).1 w)
      exact (nl.meet ht' ht z this o).2
  have b1 : ∀ u ∈ k, u.1 = p → u = s1 := by
    intro u hu x
    have ul := way_ne (nk.long u hu); have y := goes_first u; rw [x] at y ul
    have w := (goes_leaves ul).1 (by rw [only _ ul u hu (by rw [(goes_leaves ul).2 y]; norm_num)]; exact (goes_leaves ul).2 y)
    obtain ⟨n, m, m0, mn, q, r⟩ := w
    -- Its direction is that of t.
    have : Goes u p (way t.1 t.2) := ⟨1 / n, 0, le_rfl, div_pos one_pos (by linarith), by
      have n0 : n ≠ 0 := by intro z; linarith
      rw [q, x]; simp only [go, way] at *; refine Prod.ext ?_ ?_ <;> simp only <;> field_simp <;> ring, by rw [x]; simp [go]⟩
    exact nk.same hu h1 d0 (by rw [(goes_leaves d0).2 this]; norm_num) (by rw [e1]; norm_num)
  have b2 : ∀ u ∈ k, u.2 = p → u = s2 := by
    intro u hu x
    have ul := way_ne (nk.long u hu).symm; have y := came_last u; rw [x] at y ul
    have w := (came_leaves ul).1 (by rw [only _ ul u hu (by rw [(came_leaves ul).2 y]; norm_num)]; exact (came_leaves ul).2 y)
    obtain ⟨n, m, m0, mn, q, r⟩ := w; simp only at q r
    have : Came u p (way t.2 t.1) := ⟨1 / n, 0, le_rfl, div_pos one_pos (by linarith), by
      have n0 : n ≠ 0 := by intro z; linarith
      simp only; rw [q, x]; simp only [go, way] at *; refine Prod.ext ?_ ?_ <;> simp only <;> field_simp <;> ring, by simp only; rw [x]; simp [go]⟩
    exact nk.same hu h2 d1 (by rw [(came_leaves d1).2 this]; norm_num) (by rw [e2]; norm_num)
  refine nk.bent p s2 h2 s1 h1 stops begins (count_one nk.nodup h1 begins b1) (count_one nk.nodup h2 stops b2) ?_
  obtain ⟨n, m, _, _, u, _⟩ := G; obtain ⟨n', m', _, _, u', _⟩ := C; simp only at u'
  rw [u, u']; simp only [go, way]; ring

theorem in_other {k l : List Seg} (nk : Neat k) (nl : Neat l) (h : Alike k l) {s : Seg} (hs : s ∈ k) : s ∈ l := by
  have sl := nk.long s hs; have d0 := way_ne sl
  obtain ⟨t, ht, e⟩ := move nk nl h d0 hs (by rw [(goes_leaves d0).2 (goes_first s)]; norm_num)
  rw [(goes_leaves d0).2 (goes_first s)] at e; have G := (goes_leaves d0).1 e
  have x := end_not_inside nk nl h hs ht (Or.inl rfl) (goes_on G)
  obtain ⟨n, m, m0, mn, u, v⟩ := G
  have first : t.1 = s.1 := by
    rcases x with x | x
    · exact x
    · exfalso; linarith [go_inj d0 (u.symm.trans (x.trans v))]
  have n0 : 0 < n := by linarith
  rw [first] at u
  have n1 : n = 1 := by
    rcases lt_trichotomy n 1 with y | y | y
    · exfalso
      have o : On s t.2 := by rw [u]; exact go_on n0.le y.le
      rcases end_not_inside nl nk h.symm ht hs (Or.inr rfl) o with z | z
      · exact nl.long t ht (by rw [first, z])
      · rw [u] at z; nth_rw 1 [← go_way s.1 s.2] at z; linarith [go_inj d0 z]
    · exact y
    · exfalso
      have o : On t s.2 := by
        have := go_on (s := t) (a := 1 / n) (by positivity) (by rw [div_le_one n0]; exact y.le)
        have q : go t.1 (t.2.1 - t.1.1, t.2.2 - t.1.2) (1 / n) = s.2 := by rw [first, u]; refine Prod.ext ?_ ?_ <;> simp only [go, way] <;> field_simp <;> ring
        rwa [q] at this
      rcases end_not_inside nk nl h hs ht (Or.inr rfl) o with z | z
      · exact sl (by rw [← z, first])
      · rw [u] at z; nth_rw 2 [← go_way s.1 s.2] at z; linarith [go_inj d0 z]
  have : t = s := Prod.ext first (by rw [u, n1, go_way])
  rw [← this]; exact ht

/-- **One set of segments.** Two neat lists with the same turns at the points off some lines and off both lists have the same segments. -/
theorem one_set {k l g : List Seg} (nk : Neat k) (nl : Neat l)
    (h : ∀ p, (∀ s ∈ g, ¬ On s p) → (∀ s ∈ k, ¬ On s p) → (∀ s ∈ l, ¬ On s p) → total (turn · p) k = total (turn · p) l) (s : Seg) : s ∈ k ↔ s ∈ l :=
  have a : Alike k l := same_leaves h nk.ends nl.ends
  ⟨in_other nk nl a, in_other nl nk a.symm⟩

end Plane
