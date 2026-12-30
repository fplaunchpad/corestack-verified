import Strips

/-! The scan of native/overlaps for lists of edges that are not closed: nothing has to be asked but that nothing is inside far in the west. The proofs are those of `line_length` and
`slab_ok` in Section.lean and of `slabs_ok` and `strip_ok` in Strips.lean of native/overlaps, with that premise in the place of the one that each part has an even number of edges. -/
noncomputable section
open Classical MeasureTheory Set
namespace Shapes
open Vox

/-- The length of the line that is inside, when nothing is inside far in the west. -/
theorem line_length_open (alone : Bool) (l : List (ℤ × ℝ)) (ho : l.Pairwise (fun p q => q.2 ≤ p.2))
    (he : ¬ Two alone (fun k => l.countP (fun q => q.1 = k))) :
    volume {x | Two alone (east l x)} = ENNReal.ofReal (rlen alone false [] l) ∧ 0 ≤ rlen alone false [] l := by
  have h0 : State [] (fun _ => 0) := ⟨by simp, by simp⟩
  have hi : inside alone [] = false := by simp [inside, in_first]
  have hn : ¬ Two alone (fun k => 0 + l.countP (fun q => q.1 = k)) := by
    simpa only [zero_add] using he
  obtain ⟨X, hX⟩ : ∃ X, ∀ q ∈ l, q.2 ≤ X := by
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons a l ih =>
      clear ih; refine ⟨a.2, fun q hq => ?_⟩
      rcases List.mem_cons.1 hq with rfl | hq
      · exact le_rfl
      · exact (List.pairwise_cons.1 ho).1 q hq
  have := line_measure alone l [] _ X h0 ho hX hn
  rw [hi] at this; simp only [Bool.false_eq_true, if_false, add_zero, zero_add] at this
  have hs : {x | x < X ∧ Two alone (east l x)} = {x | Two alone (east l x)} := by
    ext x; simp only [mem_setOf_eq, and_iff_right_iff_imp]
    rintro ⟨⟨k, _, h⟩, _⟩; by_contra hx
    have : east l x k = 0 := by
      unfold east; rw [List.countP_eq_zero]; intro q hq; simp only [decide_eq_true_iff, not_and, not_lt]
      exact fun _ => (hX q hq).trans (not_lt.1 hx)
    rw [this] at h; simp at h
  have he' : (fun x => Two alone (fun k => east l x k)) = fun x => Two alone (east l x) := rfl
  rw [← hs]; exact this

theorem slab_open (alone : Bool) {l : List Edge} (hr : ∀ e ∈ l, 0 < e.rise) {a b : Place} (ha : 0 < a.below)
    (hb : 0 < b.below) (hc : ∀ y, pos a < y → y < pos b → ¬ Two alone (fun k => cnt (Act y) k l)) (hab : pos a ≤ pos b) (q : Quiet l (pos a) (pos b)) :
    Good (slab alone l a b) ∧ 0 ≤ val (slab alone l a b) ∧
      ∫⁻ y in Ico (pos a) (pos b), slice alone l y = ENNReal.ofReal (val (slab alone l a b)) := by
  have ha' : (0 : ℝ) < a.below := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b.below := by exact_mod_cast hb
  have hh : ((b.above * a.below - a.above * b.below : ℤ) : ℝ) = (pos b - pos a) * (a.below * b.below) := by
    unfold pos; push_cast; field_simp
  unfold slab
  set high := b.above * a.below - a.above * b.below with hhigh
  by_cases h0 : high ≤ 0
  · have : pos b ≤ pos a := by
      have h1 : (high : ℝ) ≤ 0 := by exact_mod_cast h0
      rw [hh] at h1; have := mul_pos ha' hb'
      by_contra h2; push Not at h2; nlinarith
    simp [h0, zero_good, Ico_eq_empty (not_lt.2 this)]
  simp only [h0, decide_false, Bool.false_eq_true, if_false]
  have hlt : pos a < pos b := by
    have h1 : (0 : ℝ) < high := by exact_mod_cast not_le.1 h0
    rw [hh] at h1; have := mul_pos ha' hb'
    by_contra h2; push Not at h2; nlinarith
  set m := a.above * b.below + b.above * a.below with hm
  set d := 2 * (a.below * b.below) with hd
  have d0 : 0 < d := by positivity
  have d1 : (0 : ℝ) < d := by exact_mod_cast d0
  have hmid : (m : ℝ) / d = (pos a + pos b) / 2 := by rw [hm, hd]; unfold pos; push_cast; field_simp
  set mid := (pos a + pos b) / 2 with hmid'
  have m1 : pos a < mid := by linarith
  have m2 : mid < pos b := by linarith
  set act := l.filter fun e => Act mid e with hact
  have fine : Fine (at_height m d l) := by
    rw [at_height_eq d0]; intro p hp; obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
    exact hr e (List.mem_filter.1 he).1
  obtain ⟨o1, o2⟩ := sorted_ok fine
  have o2 : (sorted (at_height m d l)).Perm (act.map (placed m d)) := by
    have h := at_height_eq (m := m) d0 l; rw [hmid] at h; rw [← h]; exact o2
  obtain ⟨E, p, e⟩ := perm_of_map _ _ _ o2
  have mE : ∀ e ∈ E, e ∈ l ∧ Act mid e := fun e he => by simpa using List.mem_filter.1 (p.mem_iff.1 he)
  have fine' : Fine (sorted (at_height m d l)) := by
    rw [← e]; intro x hx; obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx; exact hr e (mE e he).1
  obtain ⟨g1, g2⟩ := length_val alone _ false [] fine'
  -- The edges that are there are the same at every height of the slab, and so is their order.
  have same : ∀ y, pos a < y → y < pos b → ∀ e ∈ l, (Act y e ↔ Act mid e) := by
    intro y y1 y2 e he
    unfold Act; constructor <;> rintro ⟨h1, h2⟩ <;> constructor
    all_goals (rcases q.low e he with h3 | h3 <;> rcases q.high e he with h4 | h4 <;> linarith)
  have order : E.Pairwise (fun e f => ex f mid ≤ ex e mid) := by
    unfold InOrder at o1; rw [← e, List.pairwise_map] at o1
    refine o1.imp_of_mem fun {e f} he hf h => ?_
    have h1 := pos_placed (m := m) d0 (hr e (mE e he).1)
    have h2 := pos_placed (m := m) d0 (hr f (mE f hf).1)
    rw [hmid] at h1 h2
    have : (d : ℝ) * ex f mid ≤ d * ex e mid := by linarith
    exact le_of_mul_le_mul_left this d1
  have order' : ∀ y, pos a < y → y < pos b → E.Pairwise (fun e f => ex f y ≤ ex e y) := by
    intro y y1 y2
    refine order.imp_of_mem fun {e f} he hf h => ?_
    by_contra hn; push Not at hn
    -- The two lines would cross in between.
    set g : ℝ → ℝ := fun z => ex f z - ex e z with hg
    have gc : Continuous g := by simp only [hg]; unfold ex; fun_prop
    have g1 : g mid ≤ 0 := by simp only [hg]; linarith
    have g2 : 0 < g y := by simp only [hg]; linarith
    obtain ⟨z, hz, h0⟩ : ∃ z ∈ uIcc mid y, g z = 0 :=
      intermediate_value_uIcc gc.continuousOn (mem_uIcc.2 (Or.inl ⟨g1, g2.le⟩))
    have z1 : pos a < z := lt_of_lt_of_le (lt_min m1 y1) hz.1
    have z2 : z < pos b := lt_of_le_of_lt hz.2 (max_lt m2 y2)
    have hs := q.cross f (mE f hf).1 e (mE e he).1 z z1 z2 ((same z z1 z2 f (mE f hf).1).2 (mE f hf).2)
      ((same z z1 z2 e (mE e he).1).2 (mE e he).2) (by simp only [hg] at h0; linarith) y
    simp only [hg] at g2; linarith
  -- The scan gives the length at each height.
  have count : ∀ y, pos a < y → y < pos b → ∀ C : Edge → Prop, ∀ k, cnt (fun e => Act y e ∧ C e) k l = E.countP (fun e => e.part = k ∧ C e) := by
    intro y y1 y2 C k
    rw [p.countP_eq, hact, List.countP_filter]; unfold cnt
    refine List.countP_congr fun e he => ?_
    simp only [decide_eq_true_iff, Bool.and_eq_true, same y y1 y2 e he]; tauto
  have line : ∀ y, pos a < y → y < pos b →
      slice alone l y = ENNReal.ofReal (rlen alone false [] (E.map fun e => (e.part, ex e y))) ∧
        0 ≤ rlen alone false [] (E.map fun e => (e.part, ex e y)) := by
    intro y y1 y2
    have := line_length_open alone (E.map fun e => (e.part, ex e y)) (by rw [List.pairwise_map]; exact order' y y1 y2) (by
      have h1 := hc y y1 y2
      have h3 : (fun k => cnt (Act y) k l) = fun k => (E.map fun e => (e.part, ex e y)).countP fun q => q.1 = k := by
        funext k; have h2 := count y y1 y2 (fun _ => True) k; simp only [and_true] at h2; rw [List.countP_map]; exact h2
      rw [h3] at h1; exact h1)
    rw [← this.1]; refine ⟨?_, this.2⟩
    unfold slice; congr 1; ext x; simp only [mem_setOf_eq, In]
    have : (fun k => cnt (Hit (x, y)) k l) = east (E.map fun e => (e.part, ex e y)) x := by
      funext k; have := count y y1 y2 (fun e => x < ex e y) k
      unfold east; rw [List.countP_map]; exact this
    rw [this]
  obtain ⟨A, B, hAB⟩ := rlen_even alone E false []
  have value : val (reduced ⟨(length_inside alone false [] (sorted (at_height m d l))).n * high, (length_inside alone false [] (sorted (at_height m d l))).d * d * (a.below * b.below)⟩) = (pos b - pos a) * (A + B * mid) := by
    set L := length_inside alone false [] (sorted (at_height m d l))
    have g : Good ⟨L.n * high, L.d * d * (a.below * b.below)⟩ := mul_pos (mul_pos g1 d0) (mul_pos ha hb)
    rw [(reduced_ok g).2]
    have h1 : val L = d * (A + B * mid) := by
      rw [g2, ← hAB, ← rlen_scale, ← e, List.map_map, List.map_map]; congr 1
      refine List.map_congr_left fun x hx => ?_
      have := pos_placed (m := m) d0 (hr x (mE x hx).1); rw [hmid] at this
      simp only [Function.comp, this]; rfl
    have hL : (0 : ℝ) < L.d := by exact_mod_cast g1
    have h2 : (L.n : ℝ) = d * (A + B * mid) * L.d := by rw [← h1]; unfold val; field_simp
    unfold val; simp only [Int.cast_mul]; rw [hh, h2]; field_simp
  have good : Good (reduced ⟨(length_inside alone false [] (sorted (at_height m d l))).n * high, (length_inside alone false [] (sorted (at_height m d l))).d * d * (a.below * b.below)⟩) :=
    (reduced_ok (show Good ⟨(length_inside alone false [] (sorted (at_height m d l))).n * high, (length_inside alone false [] (sorted (at_height m d l))).d * d * (a.below * b.below)⟩ from mul_pos (mul_pos g1 d0) (mul_pos ha hb))).1
  refine ⟨good, ?_, ?_⟩
  · rw [value, ← hAB]; exact mul_nonneg (by linarith) (line mid m1 m2).2
  · rw [value, setLIntegral_congr Ioo_ae_eq_Ico.symm, ← even_integral hlt.le (fun y hy => by rw [← hAB]; exact (line y hy.1 hy.2).2)]
    exact setLIntegral_congr_fun measurableSet_Ioo fun y hy => by rw [(line y hy.1 hy.2).1, hAB]

theorem slabs_open (alone : Bool) {l : List Edge} (hr : ∀ e ∈ l, 0 < e.rise) {low high : ℝ}
    (hc : ∀ y, low < y → y < high → ¬ Two alone (fun k => cnt (Act y) k l)) (H : List Place)
    (hq : ∀ a b, low ≤ a → b ≤ high → (∀ p ∈ H, pos p ≤ a ∨ b ≤ pos p) → Quiet l a b) :
    ∀ (hs : List Place) (a : Place), 0 < a.below → Fine hs → InOrder hs → low ≤ pos a → pos a ≤ high → (∀ p ∈ hs, pos a ≤ pos p ∧ pos p ≤ high) →
      (∀ p ∈ H, pos p ≤ pos a ∨ p ∈ hs) → (high ≤ pos a ∨ ∃ p ∈ hs, pos p = high) →
      AllGood (slabs alone l a hs) ∧ 0 ≤ total (slabs alone l a hs) ∧
        ∫⁻ y in Ico (pos a) high, slice alone l y = ENNReal.ofReal (total (slabs alone l a hs))
  | [], a, _, _, _, _, h2, _, _, h5 => by
    have : pos a = high := le_antisymm h2 (by simpa using h5)
    simp [slabs, AllGood, total, this]
  | b :: hs, a, ha, hf, ho, h1, h2, h3, h4, h5 => by
    have hb := hf b (by simp)
    obtain ⟨o1, o2⟩ := List.pairwise_cons.1 ho
    obtain ⟨b1, b2⟩ := h3 b (by simp)
    have quiet : Quiet l (pos a) (pos b) := by
      refine hq _ _ h1 b2 fun p hp => ?_
      rcases h4 p hp with h | h
      · exact Or.inl h
      · right; rcases List.mem_cons.1 h with rfl | h
        · exact le_rfl
        · exact o1 p h
    obtain ⟨s1, s2, s3⟩ := slab_open alone hr ha hb (fun y y1 y2 => hc y (h1.trans_lt y1) (y2.trans_le b2)) b1 quiet
    obtain ⟨i1, i2, i3⟩ := slabs_open alone hr hc H hq hs b hb (fun p hp => hf p (by simp [hp])) o2 (h1.trans b1) b2
      (fun p hp => ⟨o1 p hp, (h3 p (by simp [hp])).2⟩) (fun p hp => by
        rcases h4 p hp with h | h
        · exact Or.inl (h.trans b1)
        · rcases List.mem_cons.1 h with rfl | h
          · exact Or.inl le_rfl
          · exact Or.inr h) (by
        rcases h5 with h | ⟨p, hp, h⟩
        · exact Or.inl (h.trans b1)
        · rcases List.mem_cons.1 hp with rfl | hp
          · exact Or.inl h.ge
          · exact Or.inr ⟨p, hp, h⟩)
    have ht : total (slabs alone l a (b :: hs)) = val (slab alone l a b) + total (slabs alone l b hs) := by simp [slabs, total]
    refine ⟨?_, by rw [ht]; exact add_nonneg s2 i2, ?_⟩
    · intro f hf; rcases List.mem_cons.1 hf with rfl | hf; exacts [s1, i1 f hf]
    · rw [ht, ENNReal.ofReal_add s2 i2, ← s3, ← i3, ← Ico_union_Ico_eq_Ico b1 b2, lintegral_union measurableSet_Ico]
      rw [Set.disjoint_left]; intro y hy hy2; exact absurd hy.2 (not_lt.2 hy2.1)

theorem strip_open (alone : Bool) {l : List Edge} (hr : ∀ e ∈ l, 0 < e.rise) {low high : ℤ} (h : low < high)
    (hc : ∀ y : ℝ, low < y → y < high → ¬ Two alone (fun k => cnt (Act y) k l)) :
    Good (Vox.strip alone l low high) ∧ 0 ≤ val (Vox.strip alone l low high) ∧
      ∫⁻ y in Ico (low : ℝ) high, slice alone l y = ENNReal.ofReal (val (Vox.strip alone l low high)) := by
  have hlow : (low : ℝ) < high := by exact_mod_cast h
  unfold Vox.strip
  set here := within low high l with hh
  have mem : ∀ e ∈ here, e ∈ l := fun e he => by rw [hh, within_eq] at he; exact (List.mem_filter.1 he).1
  have same : ∀ y, (low : ℝ) < y → y < high → ∀ C : Edge → Prop, (∀ e, C e → Act y e) → ∀ k, cnt C k here = cnt C k l := by
    intro y y1 y2 C hC k
    unfold cnt; rw [hh, within_eq, List.countP_filter]
    refine List.countP_congr fun e _ => ?_
    simp only [Bool.and_eq_true, decide_eq_true_iff, and_iff_left_iff_imp]
    rintro ⟨_, h1⟩; obtain ⟨a1, a2⟩ := hC e h1
    constructor
    · exact_mod_cast a1.trans_lt y2
    · exact_mod_cast y1.trans a2
  set last : Place := { above := high, below := 1, of_part := 0 } with hl
  set H := ends low high here (crossings low high here [last]) with hH
  have plast : pos last = high := by simp [pos, hl]
  have hm : ∀ p ∈ H, p = last ∨ Made low high p := by
    intro p hp; rcases ends_mem here hp with hp | hp
    · rcases crossings_mem here hp with hp | hp
      · left; simpa using hp
      · exact Or.inr hp
    · exact Or.inr hp
  have hlast : last ∈ H := ends_rest (crossings_rest (by simp) here) here
  have fine : Fine H := by intro p hp; rcases hm p hp with rfl | h; exacts [by simp [hl], h.1]
  obtain ⟨o1, o2⟩ := sorted_ok fine
  have quiet : ∀ a b : ℝ, (low : ℝ) ≤ a → b ≤ high → (∀ p ∈ sorted H, pos p ≤ a ∨ b ≤ pos p) → Quiet here a b := by
    intro a b ha hb hp
    have hp' : ∀ p ∈ H, pos p ≤ a ∨ b ≤ pos p := fun p h => hp p (o2.mem_iff.2 h)
    have point : ∀ z : ℤ, ((low < z → z < high → ∃ p ∈ H, pos p = z)) → (z : ℝ) ≤ a ∨ b ≤ z := by
      intro z hz
      rcases le_or_gt z low with h1 | h1
      · left; have : (z : ℝ) ≤ low := by exact_mod_cast h1
        linarith
      rcases le_or_gt high z with h2 | h2
      · right; have : (high : ℝ) ≤ z := by exact_mod_cast h2
        linarith
      · obtain ⟨p, h3, h4⟩ := hz h1 h2; rw [← h4]; exact hp' p h3
    have lo : ∀ e ∈ here, (e.low : ℝ) ≤ a ∨ b ≤ e.low := fun e he => point _ (ends_has _ here he).1
    have hi : ∀ e ∈ here, (e.high : ℝ) ≤ a ∨ b ≤ e.high := fun e he => point _ (ends_has _ here he).2
    refine ⟨lo, hi, fun e he f hf y y1 y2 ae af hy => ?_⟩
    by_contra hn; push Not at hn
    have e1 : (e.low : ℝ) < y := (lo e he).elim (fun h => h.trans_lt y1) (fun h => absurd ae.1 (not_le.2 (y2.trans_le h)))
    have f1 : (f.low : ℝ) < y := (lo f hf).elim (fun h => h.trans_lt y1) (fun h => absurd af.1 (not_le.2 (y2.trans_le h)))
    obtain ⟨p, h1, h2⟩ := crossings_has (low := low) (high := high) (y := y) [last] (hr e (mem e he)) (hr f (mem f hf))
      ⟨⟨ha.trans_lt y1, e1, f1⟩, ⟨y2.trans_le hb, ae.2, af.2⟩, hy, hn⟩ here he hf
    rcases hp' p (ends_rest h1 here) with h3 | h3 <;> linarith
  set first : Place := { above := low, below := 1, of_part := 0 } with hf
  have pfirst : pos first = low := by simp [pos, hf]
  have range : ∀ p ∈ sorted H, pos first ≤ pos p ∧ pos p ≤ high := by
    intro p hp; rw [pfirst]
    rcases hm p (o2.mem_iff.1 hp) with rfl | h
    · rw [plast]; exact ⟨hlow.le, le_rfl⟩
    · exact ⟨h.2.1.le, h.2.2.le⟩
  obtain ⟨s1, s2, s3⟩ := slabs_open alone (l := here) (fun e he => hr e (mem e he)) (low := low) (high := high)
    (fun y y1 y2 => by simp only [same y y1 y2 (Act y) (fun _ h => h)]; exact hc y y1 y2) (sorted H) quiet (sorted H) first (by simp [hf])
    (fun p hp => fine p (o2.mem_iff.1 hp)) o1 pfirst.ge (pfirst.le.trans hlow.le) range (fun p hp => Or.inr hp)
    (Or.inr ⟨last, o2.mem_iff.2 hlast, plast⟩)
  obtain ⟨t1, t2⟩ := sum_ok _ 24 (slabs alone here first (sorted H)) le_rfl s1
  refine ⟨t1, t2 ▸ s2, ?_⟩
  rw [t2, ← s3, pfirst, setLIntegral_congr Ioo_ae_eq_Ico.symm, setLIntegral_congr Ioo_ae_eq_Ico.symm]
  refine setLIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
  unfold slice; congr 1; ext x; simp only [mem_setOf_eq, In]
  have : (fun k => cnt (Hit (x, y)) k here) = fun k => cnt (Hit (x, y)) k l := by
    funext k; exact same y hy.1 hy.2 (Hit (x, y)) (fun _ h => h.1) k
  rw [this]

end Shapes
