import Order

/-! Shapes as sets of points, in the words of section 2 of the rule, and what the lists of edges have to do with them. -/
set_option linter.all false
noncomputable section
open Classical
namespace Shapes
open Vox

/-! ## The words of the rule -/

/-- A position: longitude and latitude. -/
abbrev Pt := ℝ × ℝ

/-- The longitude of the line through `a` and `b` at the latitude `y`. -/
def lineAt (a b : Pt) (y : ℝ) : ℝ := a.1 + (y - a.2) * (b.1 - a.1) / (b.2 - a.2)

/-- The ray from `p` to the east crosses the side from `a` to `b`. A ray through a corner counts as one slightly
further north: a corner at the height of `p` is below it. -/
def Crosses (p a b : Pt) : Prop := (a.2 ≤ p.2 ∧ p.2 < b.2 ∨ b.2 ≤ p.2 ∧ p.2 < a.2) ∧ p.1 < lineAt a b p.2

/-- Each corner with the next one, and the last with the first. -/
def pairs {α : Type} (ring : List α) : List (α × α) := ring.zip (ring.tail ++ ring.take 1)

def InRing (p : Pt) (ring : List Pt) : Prop := Odd ((pairs ring).countP (fun s => Crosses p s.1 s.2))
def InPart (p : Pt) (rings : List (List Pt)) : Prop := Odd (rings.countP (InRing p))
def InShape (p : Pt) (parts : List (List (List Pt))) : Prop := ∃ part ∈ parts, InPart p part

/-- The ray from `q` crosses the side in its inside, and not in a corner. -/
def CrossesInside (q a b : Pt) : Prop := (a.2 < q.2 ∧ q.2 < b.2 ∨ b.2 < q.2 ∧ q.2 < a.2) ∧ q.1 < lineAt a b q.2
/-- `p` is on the side from `a` to `b`. -/
def OnSide (p a b : Pt) : Prop := (a.2 ≤ p.2 ∧ p.2 ≤ b.2 ∨ b.2 ≤ p.2 ∧ p.2 ≤ a.2) ∧ p.1 = lineAt a b p.2

/-- **A ray through a corner is avoided by one slightly further north.** For a point that is not on the side, `Crosses` says whether
all rays from slightly further north cross the side in its inside. -/
theorem crosses_north {p a b : Pt} (h : ¬ OnSide p a b) : ∃ d > 0, ∀ e, 0 < e → e < d → (Crosses p a b ↔ CrossesInside (p.1, p.2 + e) a b) := by
  have near : ∀ {x y : ℝ}, x < y → ∃ d > 0, ∀ e, 0 < e → e < d → x + e < y := fun {x y} h => ⟨y - x, by linarith, fun e _ h2 => by linarith⟩
  have hc : Continuous fun e : ℝ => lineAt a b (p.2 + e) := by unfold lineAt; fun_prop
  by_cases hs : a.2 ≤ p.2 ∧ p.2 < b.2 ∨ b.2 ≤ p.2 ∧ p.2 < a.2
  · obtain ⟨d1, d0, h1⟩ : ∃ d > 0, ∀ e, 0 < e → e < d → a.2 < p.2 + e ∧ p.2 + e < b.2 ∨ b.2 < p.2 + e ∧ p.2 + e < a.2 := by
      rcases hs with ⟨x, y⟩ | ⟨x, y⟩ <;> obtain ⟨d, d0, hd⟩ := near y
      · exact ⟨d, d0, fun e e0 h => Or.inl ⟨by linarith, hd e e0 h⟩⟩
      · exact ⟨d, d0, fun e e0 h => Or.inr ⟨by linarith, hd e e0 h⟩⟩
    have hne : p.1 ≠ lineAt a b p.2 := fun e => h ⟨hs.imp (fun h => ⟨h.1, h.2.le⟩) (fun h => ⟨h.1, h.2.le⟩), e⟩
    have side : ∃ d > 0, ∀ e, 0 < e → e < d → (p.1 < lineAt a b p.2 ↔ p.1 < lineAt a b (p.2 + e)) := by
      rcases hne.lt_or_gt with h2 | h2
      · obtain ⟨d, d0, hd⟩ := Metric.isOpen_iff.1 (isOpen_lt continuous_const hc) 0 (by simpa using h2)
        exact ⟨d, d0, fun e e0 e1 => iff_of_true h2 (hd (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos e0]; exact e1))⟩
      · obtain ⟨d, d0, hd⟩ := Metric.isOpen_iff.1 (isOpen_lt hc continuous_const) 0 (by simpa using h2)
        exact ⟨d, d0, fun e e0 e1 => iff_of_false h2.not_gt (not_lt.2 (le_of_lt (hd (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos e0]; exact e1))))⟩
    obtain ⟨d2, d3, h3⟩ := side
    refine ⟨min d1 d2, lt_min d0 d3, fun e e0 e1 => ?_⟩
    have h4 := h1 e e0 (e1.trans_le (min_le_left _ _)); have h5 := h3 e e0 (e1.trans_le (min_le_right _ _))
    exact ⟨fun h => ⟨h4, h5.1 h.2⟩, fun h => ⟨hs, h5.2 h.2⟩⟩
  · obtain ⟨d, d0, hd⟩ : ∃ d > 0, ∀ e, 0 < e → e < d → ¬ (a.2 < p.2 + e ∧ p.2 + e < b.2 ∨ b.2 < p.2 + e ∧ p.2 + e < a.2) := by
      have one : ∀ x y : ℝ, ¬ (x ≤ p.2 ∧ p.2 < y) → ∃ d > 0, ∀ e, 0 < e → e < d → ¬ (x < p.2 + e ∧ p.2 + e < y) := by
        intro x y hn
        by_cases hx : x ≤ p.2
        · exact ⟨1, one_pos, fun e e0 _ h => hn ⟨hx, by linarith [h.2]⟩⟩
        · obtain ⟨d, d0, hd⟩ := near (not_le.1 hx); exact ⟨d, d0, fun e e0 e1 h => absurd h.1 (hd e e0 e1).not_gt⟩
      obtain ⟨d1, d0, h1⟩ := one _ _ (fun h => hs (Or.inl h)); obtain ⟨d2, d3, h2⟩ := one _ _ (fun h => hs (Or.inr h))
      exact ⟨min d1 d2, lt_min d0 d3, fun e e0 e1 h => h.elim (h1 e e0 (e1.trans_le (min_le_left _ _))) (h2 e e0 (e1.trans_le (min_le_right _ _)))⟩
    exact ⟨d, d0, fun e e0 e1 => iff_of_false (fun h => hs h.1) (fun h => hd e e0 e1 h.1)⟩

/-! ## Edges and corners -/

def cast (c : Corner) : Pt := (c.x, c.y)
def ring (r : List Corner) : List Pt := r.map cast
def part (r : List (List Corner)) : List (List Pt) := r.map ring
def shape (r : List (List (List Corner))) : List (List (List Pt)) := r.map part

/-- The edge is there at the height `y`. -/
def Act (y : ℝ) (e : Edge) : Prop := (e.low : ℝ) ≤ y ∧ y < e.high
/-- The x of the edge at the height `y`. -/
def ex (e : Edge) (y : ℝ) : ℝ := (e.cut + y * e.lean) / e.rise
def Hit (p : Pt) (e : Edge) : Prop := Act p.2 e ∧ p.1 < ex e p.2

/-- How many edges of the part `k` have the property. -/
def cnt (C : Edge → Prop) (k : ℤ) (l : List Edge) : ℕ := l.countP (fun e => e.part = k ∧ C e)

/-- A property of sides, and the same of the edges made from them. -/
structure Same (C : Edge → Prop) (c : Corner → Corner → Prop) : Prop where
  up : ∀ m a b, a.y < b.y → (C (upward m a b) ↔ c a b)
  down : ∀ m a b, b.y < a.y → (C (upward m b a) ↔ c a b)
  level : ∀ a b, a.y = b.y → ¬ c a b

def ringCount (c : Corner → Corner → Prop) (r : List Corner) : ℕ := (pairs r).countP (fun s => c s.1 s.2)
def partCount (c : Corner → Corner → Prop) (r : List (List Corner)) : ℕ := (r.map (ringCount c)).sum

section
variable {C : Edge → Prop} {c : Corner → Corner → Prop} (h : Same C c)
include h

theorem cnt_side (k m : ℤ) (a b : Corner) (rest : List Edge) :
    cnt C k (side m a b rest) = (if m = k then (if c a b then 1 else 0) else 0) + cnt C k rest := by
  unfold side
  rcases lt_trichotomy a.y b.y with h1 | h1 | h1
  · simp only [h1, decide_true, if_true, cnt, List.countP_cons, h.up m a b h1]
    by_cases hm : m = k <;> by_cases hc : c a b <;> simp [upward, hm, hc, add_comm]
  · have := h.level a b h1
    simp [h1, this]
  · have h2 : ¬ a.y < b.y := by omega
    have h3 := h.down m a b h1
    simp only [h1, h2, decide_true, decide_false, if_true, Bool.false_eq_true, if_false, cnt, List.countP_cons, h3]
    by_cases hm : m = k <;> by_cases hc : c a b <;> simp [upward, hm, hc, add_comm]

theorem cnt_sides (k m : ℤ) (f : Corner) (rest : List Edge) : ∀ (later : List Corner) (a : Corner),
    cnt C k (sides m f a later rest) =
      (if m = k then ((a :: later).zip (later ++ [f])).countP (fun s => c s.1 s.2) else 0) + cnt C k rest
  | [], a => by simp [sides, cnt_side h, List.countP_cons]
  | b :: later, a => by
    rw [sides, cnt_side h, cnt_sides k m f rest later b]
    by_cases hm : m = k <;> simp [hm, List.countP_cons]; ring

theorem cnt_ring (k m : ℤ) (r : List Corner) (rest : List Edge) :
    cnt C k (ring_edges m r rest) = (if m = k then ringCount c r else 0) + cnt C k rest := by
  rcases r with _ | ⟨a, later⟩
  · simp [ring_edges, ringCount, pairs]
  · simpa [ring_edges, ringCount, pairs] using cnt_sides h k m a rest later a

theorem cnt_part (k m : ℤ) (rest : List Edge) : ∀ r : List (List Corner),
    cnt C k (part_edges m r rest) = (if m = k then partCount c r else 0) + cnt C k rest
  | [] => by simp [part_edges, partCount]
  | a :: r => by
    rw [part_edges, cnt_ring h, cnt_part k m rest r]
    by_cases hm : m = k <;> simp [hm, partCount]; ring

/-- The count of the part with the number `k`, when the parts are numbered from `n` in steps of `s`. -/
def idx (c : Corner → Corner → Prop) (n s : ℤ) : List (List (List Corner)) → ℤ → ℕ
  | [], _ => 0
  | p :: l, k => (if n = k then partCount c p else 0) + idx c (n + s) s l k

theorem cnt_edges (k s : ℤ) (rest : List Edge) : ∀ (l : List (List (List Corner))) (n : ℤ),
    cnt C k (edges n s l rest) = idx c n s l k + cnt C k rest
  | [], n => by simp [edges, idx]
  | p :: l, n => by rw [edges, cnt_part h, cnt_edges k s rest l]; simp [idx]; ring
end

theorem idx_before (c : Corner → Corner → Prop) : ∀ (l : List (List (List Corner))) (n k : ℤ), k < n → idx c n 1 l k = 0
  | [], n, k, _ => rfl
  | p :: l, n, k, h => by simp [idx, idx_before c l (n + 1) k (by omega), show n ≠ k by omega]

theorem idx_some (c : Corner → Corner → Prop) : ∀ (l : List (List (List Corner))) (n : ℤ),
    (∃ k, n ≤ k ∧ Odd (idx c n 1 l k)) ↔ ∃ p ∈ l, Odd (partCount c p)
  | [], n => by simp [idx]
  | p :: l, n => by
    rw [List.exists_mem_cons_iff, ← idx_some c l (n + 1)]
    constructor
    · rintro ⟨k, h1, h2⟩
      rcases h1.eq_or_lt with rfl | h3
      · left; simpa [idx, idx_before c l (n + 1) n (by omega)] using h2
      · right; exact ⟨k, by omega, by simpa [idx, h3.ne] using h2⟩
    · rintro (h1 | ⟨k, h1, h2⟩)
      · exact ⟨n, le_rfl, by simpa [idx, idx_before c l (n + 1) n (by omega)] using h1⟩
      · exact ⟨k, by omega, by simpa [idx, show n ≠ k by omega] using h2⟩

theorem idx_mirror (c : Corner → Corner → Prop) : ∀ (l : List (List (List Corner))) (n k : ℤ), idx c n (-1) l k = idx c (-n) 1 l (-k)
  | [], n, k => rfl
  | p :: l, n, k => by
    simp only [idx, idx_mirror c l (n + -1) k, neg_inj]; congr 2; ring

/-- An odd number of rings with an odd number is an odd number in all. -/
theorem odd_sum {α : Type} (f : α → ℕ) : ∀ l : List α, Odd ((l.map f).sum) ↔ Odd (l.countP (fun a => Odd (f a)))
  | [] => by simp
  | a :: l => by
    have := odd_sum f l
    simp only [List.map_cons, List.sum_cons, List.countP_cons, Nat.odd_add, ← Nat.not_odd_iff_even, this]
    by_cases h : Odd (f a) <;> simp [h, Nat.odd_add, ← Nat.not_odd_iff_even]

/-! ## The two properties: the ray crosses, and the edge is there -/

theorem lineAt_symm {a b : Pt} (h : a.2 ≠ b.2) (y : ℝ) : lineAt a b y = lineAt b a y := by
  have h1 : b.2 - a.2 ≠ 0 := sub_ne_zero.2 h.symm
  have h2 : a.2 - b.2 ≠ 0 := sub_ne_zero.2 h
  unfold lineAt; field_simp; ring

theorem ex_upward (m : ℤ) {a b : Corner} (h : a.y < b.y) (y : ℝ) : ex (upward m a b) y = lineAt (cast a) (cast b) y := by
  have h1 : ((b.y : ℝ) - a.y) ≠ 0 := by have : (a.y : ℝ) < b.y := by exact_mod_cast h
                                        linarith
  unfold ex upward lineAt cast; push_cast; field_simp; ring

def Spans (y : ℝ) (a b : Corner) : Prop := (a.y : ℝ) ≤ y ∧ y < b.y ∨ (b.y : ℝ) ≤ y ∧ y < a.y

theorem same_act (y : ℝ) : Same (Act y) (Spans y) where
  up m a b h := by
    have : (a.y : ℝ) < b.y := by exact_mod_cast h
    simp only [Act, Spans, upward]; constructor
    · exact Or.inl
    · rintro (h1 | h1); exacts [h1, by linarith [h1.1, h1.2]]
  down m a b h := by
    have : (b.y : ℝ) < a.y := by exact_mod_cast h
    simp only [Act, Spans, upward]; constructor
    · exact Or.inr
    · rintro (h1 | h1); exacts [by linarith [h1.1, h1.2], h1]
  level a b h := by simp only [Spans, h]; rintro (h1 | h1) <;> linarith [h1.1, h1.2]

theorem same_hit (p : Pt) : Same (Hit p) (fun a b => Crosses p (cast a) (cast b)) where
  up m a b h := by
    unfold Hit Crosses; rw [(same_act p.2).up m a b h, ex_upward m h]; rfl
  down m a b h := by
    have : (cast b).2 ≠ (cast a).2 := by simp only [cast]; exact_mod_cast h.ne
    unfold Hit Crosses; rw [(same_act p.2).down m a b h, ex_upward m h, lineAt_symm this]; rfl
  level a b h := fun hc => (same_act p.2).level a b h hc.1

theorem inPart_iff (p : Pt) (r : List (List Corner)) :
    InPart p (part r) ↔ Odd (partCount (fun a b => Crosses p (cast a) (cast b)) r) := by
  have hr : ∀ r : List Corner, InRing p (ring r) ↔ Odd (ringCount (fun a b => Crosses p (cast a) (cast b)) r) := by
    intro r
    have : pairs (ring r) = (pairs r).map (Prod.map cast cast) := by
      simp [pairs, ring, ← List.map_tail, ← List.map_take, ← List.map_append, List.zip_map]
    unfold InRing ringCount; rw [this, List.countP_map]; rfl
  unfold InPart partCount part
  rw [odd_sum, List.countP_map]
  have : (fun r => decide (InRing p r)) ∘ ring = fun r => decide (Odd (ringCount (fun a b => Crosses p (cast a) (cast b)) r)) := by
    funext r; simp only [Function.comp, decide_eq_decide]; exact hr r
  rw [this]

/-- A ring goes up through a height as often as down. -/
theorem even_path (y : ℝ) (f : Corner) : ∀ (later : List Corner) (a : Corner),
    Even (((a :: later).zip (later ++ [f])).countP (fun s => Spans y s.1 s.2)) ↔ ((a.y : ℝ) ≤ y ↔ (f.y : ℝ) ≤ y) := by
  have one : ∀ a b : Corner, Spans y a b ↔ ¬ ((a.y : ℝ) ≤ y ↔ (b.y : ℝ) ≤ y) := by
    intro a b; unfold Spans; by_cases h1 : (a.y : ℝ) ≤ y <;> by_cases h2 : (b.y : ℝ) ≤ y <;> simp [h1, h2, not_lt.2, not_le.1] <;> linarith
  intro later
  induction later with
  | nil => intro a; by_cases h1 : (a.y : ℝ) ≤ y <;> by_cases h2 : (f.y : ℝ) ≤ y <;> simp [List.countP_cons, one, h1, h2]
  | cons b later ih =>
    intro a
    simp only [List.cons_append, List.zip_cons_cons, List.countP_cons, Nat.even_add, one] at *
    rw [ih b]; by_cases h1 : (a.y : ℝ) ≤ y <;> by_cases h2 : (b.y : ℝ) ≤ y <;> by_cases h3 : (f.y : ℝ) ≤ y <;> simp [h1, h2, h3]

theorem even_part (y : ℝ) (r : List (List Corner)) : Even (partCount (Spans y) r) := by
  have hr : ∀ r : List Corner, Even (ringCount (Spans y) r) := by
    intro r
    rcases r with _ | ⟨a, later⟩
    · simp [ringCount, pairs]
    · simpa [ringCount, pairs] using (even_path y a later a).2 Iff.rfl
  unfold partCount
  induction r with
  | nil => simp
  | cons a r ih => simpa using (hr a).add ih

/-- Every part has an even number of edges at each height. -/
def Closed (l : List Edge) : Prop := ∀ k y, Even (cnt (Act y) k l)

theorem idx_even (y : ℝ) : ∀ (l : List (List (List Corner))) (n s k : ℤ), Even (idx (Spans y) n s l k)
  | [], _, _, _ => by simp [idx]
  | p :: l, n, s, k => by
    unfold idx; refine Even.add ?_ (idx_even y l _ _ _); split
    · exact even_part y p
    · simp

theorem closed_edges {rest : List Edge} (h : Closed rest) (n s : ℤ) (l : List (List (List Corner))) : Closed (edges n s l rest) := by
  intro k y; rw [cnt_edges (same_act y)]; exact (idx_even y l n s k).add (h k y)

/-! ## The set of points that the scan looks for -/

/-- The point is in a part with a number from 0 up and, unless `alone`, in one with a number below 0. -/
def Two (alone : Bool) (s : ℤ → ℕ) : Prop := (∃ k, 0 ≤ k ∧ Odd (s k)) ∧ (alone = true ∨ ∃ k, k < 0 ∧ Odd (s k))
def In (alone : Bool) (l : List Edge) (p : Pt) : Prop := Two alone (fun k => cnt (Hit p) k l)

theorem inShape_map (p : Pt) (r : List (List (List Corner))) : InShape p (shape r) ↔ ∃ q ∈ r, InPart p (part q) := by
  simp [InShape, shape]

theorem in_alone (w : List (List (List Corner))) (p : Pt) : In true (edges 0 1 w []) p ↔ InShape p (shape w) := by
  have h0 : ∀ k, cnt (Hit p) k ([] : List Edge) = 0 := fun k => rfl
  simp only [In, Two, cnt_edges (same_hit p), h0, add_zero, true_or, and_true, idx_some, inShape_map, inPart_iff]

theorem in_both (w r : List (List (List Corner))) (p : Pt) :
    In false (edges 0 1 w (edges (-1) (-1) r [])) p ↔ InShape p (shape w) ∧ InShape p (shape r) := by
  set c := fun a b => Crosses p (cast a) (cast b)
  have h0 : ∀ k, cnt (Hit p) k ([] : List Edge) = 0 := fun k => rfl
  have hc : ∀ k, cnt (Hit p) k (edges 0 1 w (edges (-1) (-1) r [])) = idx c 0 1 w k + idx c 1 1 r (-k) := by
    intro k; rw [cnt_edges (same_hit p), cnt_edges (same_hit p), h0, idx_mirror]; simp [c]
  have h1 : (∃ k, 0 ≤ k ∧ Odd (idx c 0 1 w k + idx c 1 1 r (-k))) ↔ InShape p (shape w) := by
    simp only [inShape_map, inPart_iff]; rw [← idx_some c w 0]
    refine exists_congr fun k => and_congr_right fun hk => ?_
    rw [idx_before c r 1 (-k) (by omega), add_zero]
  have h2 : (∃ k, k < 0 ∧ Odd (idx c 0 1 w k + idx c 1 1 r (-k))) ↔ InShape p (shape r) := by
    simp only [inShape_map, inPart_iff]; rw [← idx_some c r 1]
    constructor
    · rintro ⟨k, hk, h⟩; exact ⟨-k, by omega, by rwa [idx_before c w 0 k hk, zero_add] at h⟩
    · rintro ⟨k, hk, h⟩; exact ⟨-k, by omega, by rw [idx_before c w 0 (-k) (by omega), zero_add, neg_neg]; exact h⟩
  simp only [In, Two, hc, h1, h2, Bool.false_eq_true, false_or]

/-! ## Boxes -/

/-- The point is in the box. Its eastern and its northern side are not. -/
def InBox (b : Box) (p : Pt) : Prop :=
  match b with
  | .nothing => False
  | .box w e s n => (w : ℝ) ≤ p.1 ∧ p.1 < e ∧ (s : ℝ) ≤ p.2 ∧ p.2 < n
def Has (b : Box) (c : Corner) : Prop :=
  match b with
  | .nothing => False
  | .box w e s n => w ≤ c.x ∧ c.x ≤ e ∧ s ≤ c.y ∧ c.y ≤ n

theorem least_le (a b : ℤ) : least a b ≤ a ∧ least a b ≤ b := by unfold least; split <;> simp_all; omega
theorem most_ge (a b : ℤ) : a ≤ most a b ∧ b ≤ most a b := by unfold most; split <;> simp_all; omega
theorem least_eq (a b : ℤ) : least a b = min a b := by unfold least; simp only [decide_eq_true_iff]; split <;> omega
theorem most_eq (a b : ℤ) : most a b = max a b := by unfold most; simp only [decide_eq_true_iff]; split <;> omega

theorem has_with (c d : Corner) (b : Box) (h : d = c ∨ Has b d) : Has (with_corner c b) d := by
  cases b with
  | nothing => rcases h with rfl | h
               · simp [with_corner, Has]
               · exact h.elim
  | box w e s n =>
    simp only [with_corner, Has, least_eq, most_eq] at *
    rcases h with rfl | h <;> omega

theorem has_ring (d : Corner) (b : Box) : ∀ r : List Corner, d ∈ r ∨ Has b d → Has (ring_box r b) d
  | [], h => by simpa [ring_box] using h
  | c :: r, h => by
    refine has_with c d _ ?_
    rcases h with h | h
    · rcases List.mem_cons.1 h with rfl | h
      · exact Or.inl rfl
      · exact Or.inr (has_ring d b r (Or.inl h))
    · exact Or.inr (has_ring d b r (Or.inr h))

theorem has_part (d : Corner) (b : Box) : ∀ r : List (List Corner), (∃ q ∈ r, d ∈ q) ∨ Has b d → Has (part_box r b) d
  | [], h => by simpa [part_box] using h
  | c :: r, h => by
    refine has_ring d _ c ?_
    rcases h with ⟨q, h, hd⟩ | h
    · rcases List.mem_cons.1 h with rfl | h
      · exact Or.inl hd
      · exact Or.inr (has_part d b r (Or.inl ⟨q, h, hd⟩))
    · exact Or.inr (has_part d b r (Or.inr h))

theorem has_shape (d : Corner) (b : Box) : ∀ r : List (List (List Corner)), (∃ p ∈ r, ∃ q ∈ p, d ∈ q) ∨ Has b d → Has (shape_box r b) d
  | [], h => by simpa [shape_box] using h
  | c :: r, h => by
    refine has_part d _ c ?_
    rcases h with ⟨q, h, hd⟩ | h
    · rcases List.mem_cons.1 h with rfl | h
      · exact Or.inl hd
      · exact Or.inr (has_shape d b r (Or.inl ⟨q, h, hd⟩))
    · exact Or.inr (has_shape d b r (Or.inr h))

theorem mem_pairs {α : Type} {r : List α} {s : α × α} (h : s ∈ pairs r) : s.1 ∈ r ∧ s.2 ∈ r := by
  obtain ⟨h1, h2⟩ := List.of_mem_zip h
  refine ⟨h1, ?_⟩
  rcases List.mem_append.1 h2 with h2 | h2
  · exact List.mem_of_mem_tail h2
  · exact List.mem_of_mem_take h2

/-- Between two corners a side does not leave their longitudes. -/
theorem lineAt_between {a b : Pt} {y : ℝ} (h : a.2 ≤ y ∧ y < b.2 ∨ b.2 ≤ y ∧ y < a.2) :
    min a.1 b.1 ≤ lineAt a b y ∧ lineAt a b y ≤ max a.1 b.1 := by
  wlog hab : a.2 ≤ y ∧ y < b.2 generalizing a b
  · have h' := h.resolve_left hab
    have := this h.symm h'
    rwa [lineAt_symm (by linarith [h'.1, h'.2]), min_comm, max_comm] at this
  have h1 : 0 < b.2 - a.2 := by linarith
  have h2 : 0 ≤ (y - a.2) / (b.2 - a.2) := div_nonneg (by linarith) h1.le
  have h3 : (y - a.2) / (b.2 - a.2) ≤ 1 := by rw [div_le_one h1]; linarith
  have h4 : lineAt a b y = a.1 + (y - a.2) / (b.2 - a.2) * (b.1 - a.1) := by unfold lineAt; ring
  rw [h4]; set t := (y - a.2) / (b.2 - a.2)
  rcases le_total a.1 b.1 with h5 | h5
  · rw [min_eq_left h5, max_eq_right h5]; constructor <;> nlinarith
  · rw [min_eq_right h5, max_eq_left h5]; constructor <;> nlinarith

theorem odd_has {α : Type} {f : α → ℕ} {l : List α} (h : Odd ((l.map f).sum)) : ∃ a ∈ l, 0 < f a := by
  by_contra hn; push Not at hn
  have : (l.map f).sum = 0 := by rw [List.sum_eq_zero_iff]; simpa using hn
  rw [this] at h; simp at h

/-- A point of a part is in every box that has all its corners. -/
theorem part_in_box {p : Pt} {r : List (List Corner)} (h : InPart p (part r)) {b : Box} (hb : ∀ q ∈ r, ∀ d ∈ q, Has b d) : InBox b p := by
  rw [inPart_iff] at h
  obtain ⟨q, hq, h1⟩ := odd_has h
  obtain ⟨s, hs, h2⟩ := List.countP_pos_iff.1 h1
  simp only [decide_eq_true_iff] at h2
  have m := mem_pairs hs
  have b1 := hb q hq _ m.1
  have b2 := hb q hq _ m.2
  cases b with
  | nothing => exact b1.elim
  | box w e so n =>
    simp only [Has] at b1 b2
    have c1 : (w : ℝ) ≤ s.1.x ∧ (s.1.x : ℝ) ≤ e ∧ (so : ℝ) ≤ s.1.y ∧ (s.1.y : ℝ) ≤ n := by exact_mod_cast b1
    have c2 : (w : ℝ) ≤ s.2.x ∧ (s.2.x : ℝ) ≤ e ∧ (so : ℝ) ≤ s.2.y ∧ (s.2.y : ℝ) ≤ n := by exact_mod_cast b2
    have h3 := (lineAt_between h2.1).2
    have h4 : max (cast s.1).1 (cast s.2).1 ≤ e := max_le c1.2.1 c2.2.1
    refine ⟨?_, by linarith [h2.2], ?_, ?_⟩
    · -- West of all corners every edge at this height is to the east, and their number is even.
      by_contra hw; push Not at hw
      have he : partCount (fun a b => Crosses p (cast a) (cast b)) r = partCount (Spans p.2) r := by
        unfold partCount; congr 1; refine List.map_congr_left fun q hq => ?_
        unfold ringCount; refine List.countP_congr fun s hs => ?_
        simp only [decide_eq_true_iff]
        refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
        have m := mem_pairs hs
        have b1 := hb q hq _ m.1
        have b2 := hb q hq _ m.2
        simp only [Has] at b1 b2
        have c1 : (w : ℝ) ≤ s.1.x := by exact_mod_cast b1.1
        have c2 : (w : ℝ) ≤ s.2.x := by exact_mod_cast b2.1
        have h5 := (lineAt_between (a := cast s.1) (b := cast s.2) h).1
        have h6 : (w : ℝ) ≤ min (cast s.1).1 (cast s.2).1 := le_min c1 c2
        linarith
      rw [he] at h; exact (Nat.not_odd_iff_even.2 (even_part p.2 r)) h
    · rcases h2.1 with h | h
      · exact c1.2.2.1.trans h.1
      · exact c2.2.2.1.trans h.1
    · rcases h2.1 with h | h
      · exact h.2.trans_le c2.2.2.2
      · exact h.2.trans_le c1.2.2.2

theorem part_box_has {p : Pt} {r : List (List Corner)} (h : InPart p (part r)) : InBox (part_box r .nothing) p :=
  part_in_box h fun q hq d hd => has_part d _ r (Or.inl ⟨q, hq, hd⟩)

theorem shape_box_has {p : Pt} {r : List (List (List Corner))} (h : InShape p (shape r)) : InBox (shape_box r .nothing) p := by
  rw [inShape_map] at h
  obtain ⟨q, hq, h⟩ := h
  exact part_in_box h fun t ht d hd => has_shape d _ r (Or.inl ⟨q, hq, t, ht, hd⟩)

theorem apart_ok {a b : Box} {p : Pt} (ha : InBox a p) (hb : InBox b p) : apart a b = false := by
  cases a with
  | nothing => exact ha.elim
  | box w e s n =>
    cases b with
    | nothing => exact hb.elim
    | box w2 e2 s2 n2 =>
      simp only [InBox] at ha hb
      have h1 : ¬ e ≤ w2 := by intro h; have : (e : ℝ) ≤ w2 := by exact_mod_cast h
                               linarith [ha.2.1, hb.1]
      have h2 : ¬ e2 ≤ w := by intro h; have : (e2 : ℝ) ≤ w := by exact_mod_cast h
                               linarith [hb.2.1, ha.1]
      have h3 : ¬ n ≤ s2 := by intro h; have : (n : ℝ) ≤ s2 := by exact_mod_cast h
                               linarith [ha.2.2.2, hb.2.2.1]
      have h4 : ¬ n2 ≤ s := by intro h; have : (n2 : ℝ) ≤ s := by exact_mod_cast h
                               linarith [hb.2.2.2, ha.2.2.1]
      simp [apart, h1, h2, h3, h4]

/-- The parts whose box does not meet the box `b` have no point in it. -/
theorem near_ok {b : Box} {p : Pt} (hb : InBox b p) : ∀ r : List (List (List Corner)), InShape p (shape (near b r)) ↔ InShape p (shape r)
  | [] => by simp [near]
  | q :: r => by
    have ih := near_ok hb r
    simp only [inShape_map] at *
    unfold near
    by_cases h : apart b (part_box q .nothing) = true
    · simp only [h, if_true, List.exists_mem_cons_iff, ih]
      constructor
      · exact Or.inr
      · rintro (h1 | h1)
        · rw [apart_ok hb (part_box_has h1)] at h; exact absurd h (by simp)
        · exact h1
    · simp only [h, Bool.false_eq_true, if_false, List.exists_mem_cons_iff, ih]

theorem near_sub {b : Box} {p : Pt} : ∀ r : List (List (List Corner)), InShape p (shape (near b r)) → InShape p (shape r)
  | [], h => by simpa [near] using h
  | q :: r, h => by
    have ih := near_sub (b := b) (p := p) r
    simp only [inShape_map] at *
    unfold near at h
    by_cases h1 : apart b (part_box q .nothing) = true
    · simp only [h1, if_true] at h; exact (List.exists_mem_cons_iff _ _ _).2 (Or.inr (ih h))
    · simp only [h1, Bool.false_eq_true, if_false, List.exists_mem_cons_iff] at h
      exact (List.exists_mem_cons_iff _ _ _).2 (h.imp id ih)

/-- Leaving out the parts that are apart keeps the points that are in both shapes. -/
theorem near_both (w r : List (List (List Corner))) (p : Pt) :
    let r' := near (shape_box w .nothing) r
    (InShape p (shape (near (shape_box r' .nothing) w)) ∧ InShape p (shape r')) ↔ InShape p (shape w) ∧ InShape p (shape r) := by
  intro r'
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨near_sub _ h1, near_sub _ h2⟩
  · rintro ⟨h1, h2⟩
    have h3 : InShape p (shape r') := (near_ok (shape_box_has h1) r).2 h2
    exact ⟨(near_ok (shape_box_has h3) w).2 h1, h3⟩

end Shapes
