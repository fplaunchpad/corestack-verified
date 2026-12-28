import Section

/-! From the slabs to a strip, from the strips to the area, and from units to degrees. -/
set_option linter.all false
noncomputable section
open Classical MeasureTheory Set
namespace Shapes
open Vox

/-! ## The heights of a strip -/

/-- A height that is made for the strip from `low` to `high`. -/
def Made (low high : ℤ) (p : Place) : Prop := 0 < p.below ∧ (low : ℝ) < pos p ∧ pos p < high

theorem inner_mem {low high y : ℤ} {rest : List Place} {p : Place} (h : p ∈ Vox.inner low high y rest) : p ∈ rest ∨ Made low high p := by
  unfold Vox.inner at h; split at h
  · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_iff] at hc
    rcases List.mem_cons.1 h with rfl | h
    · right; refine ⟨by simp, ?_, ?_⟩ <;> simp only [pos, Int.cast_one, div_one] <;> exact_mod_cast (by tauto)
    · exact Or.inl h
  · exact Or.inl h
theorem inner_rest {low high y : ℤ} {rest : List Place} {p : Place} (h : p ∈ rest) : p ∈ Vox.inner low high y rest := by
  unfold Vox.inner; split; exacts [List.mem_cons_of_mem _ h, h]
theorem inner_has {low high y : ℤ} (rest : List Place) (h1 : low < y) (h2 : y < high) : ∃ p ∈ Vox.inner low high y rest, pos p = y := by
  unfold Vox.inner; simp [h1, h2, pos]

theorem ends_mem {low high : ℤ} {rest : List Place} {p : Place} : ∀ l : List Edge, p ∈ ends low high l rest → p ∈ rest ∨ Made low high p
  | [], h => Or.inl h
  | e :: l, h => by
    rcases inner_mem h with h | h
    · rcases inner_mem h with h | h
      · exact ends_mem l h
      · exact Or.inr h
    · exact Or.inr h
theorem ends_rest {low high : ℤ} {rest : List Place} {p : Place} (h : p ∈ rest) : ∀ l : List Edge, p ∈ ends low high l rest
  | [] => h
  | e :: l => inner_rest (inner_rest (ends_rest h l))
theorem ends_has {low high : ℤ} (rest : List Place) {e : Edge} : ∀ l : List Edge, e ∈ l →
    (low < e.low → e.low < high → ∃ p ∈ ends low high l rest, pos p = e.low) ∧
    (low < e.high → e.high < high → ∃ p ∈ ends low high l rest, pos p = e.high)
  | [], h => absurd h (by simp)
  | f :: l, h => by
    rcases List.mem_cons.1 h with rfl | h
    · refine ⟨fun h1 h2 => inner_has _ h1 h2, fun h1 h2 => ?_⟩
      obtain ⟨p, hp, h3⟩ := inner_has (ends low high l rest) h1 h2; exact ⟨p, inner_rest hp, h3⟩
    · obtain ⟨i1, i2⟩ := ends_has rest l h
      constructor <;> intro h1 h2
      · obtain ⟨p, hp, h3⟩ := i1 h1 h2; exact ⟨p, inner_rest (inner_rest hp), h3⟩
      · obtain ⟨p, hp, h3⟩ := i2 h1 h2; exact ⟨p, inner_rest (inner_rest hp), h3⟩

/-- `crossing` in one step: the place where the two lines cross, or nothing. -/
theorem crossing_cases (low high : ℤ) (e f : Edge) (rest : List Place) :
    crossing low high e f rest = rest ∨ ∃ p, crossing low high e f rest = p :: rest ∧ Made low high p := by
  unfold crossing; simp only [most_eq, least_eq, decide_eq_true_iff, Bool.and_eq_true]
  by_cases h1 : max low (max e.low f.low) < min high (min e.high f.high)
  swap; · left; rw [if_neg h1]
  by_cases h2 : e.lean * f.rise - f.lean * e.rise = 0
  · left; rw [if_pos h1, if_pos h2]
  rw [if_pos h1, if_neg h2]
  set below := if e.lean * f.rise - f.lean * e.rise < 0 then 0 - (e.lean * f.rise - f.lean * e.rise) else e.lean * f.rise - f.lean * e.rise with hb
  set above := if e.lean * f.rise - f.lean * e.rise < 0 then 0 - (f.cut * e.rise - e.cut * f.rise) else f.cut * e.rise - e.cut * f.rise
  have b0 : 0 < below := by rw [hb]; split <;> omega
  have b1 : (0 : ℝ) < below := by exact_mod_cast b0
  by_cases h3 : max low (max e.low f.low) * below < above ∧ above < min high (min e.high f.high) * below
  swap; · left; rw [if_neg h3]
  right; rw [if_pos h3]; refine ⟨_, rfl, b0, ?_, ?_⟩
  · unfold pos; rw [lt_div_iff₀ b1]
    have : low * below ≤ max low (max e.low f.low) * below := mul_le_mul_of_nonneg_right (le_max_left _ _) b0.le
    exact_mod_cast this.trans_lt h3.1
  · unfold pos; rw [div_lt_iff₀ b1]
    have : min high (min e.high f.high) * below ≤ high * below := mul_le_mul_of_nonneg_right (min_le_left _ _) b0.le
    exact_mod_cast h3.2.trans_le this

theorem crossing_has {low high : ℤ} {e f : Edge} (rest : List Place) (he : 0 < e.rise) (hf : 0 < f.rise) {y : ℝ}
    (h1 : (low : ℝ) < y ∧ (e.low : ℝ) < y ∧ (f.low : ℝ) < y) (h2 : y < high ∧ y < e.high ∧ y < f.high)
    (hy : ex e y = ex f y) (hn : ∃ z, ex e z ≠ ex f z) : ∃ p ∈ crossing low high e f rest, pos p = y := by
  have he' : (0 : ℝ) < e.rise := by exact_mod_cast he
  have hf' : (0 : ℝ) < f.rise := by exact_mod_cast hf
  have key : ∀ z, ex e z = ex f z ↔ (e.cut : ℝ) * f.rise - f.cut * e.rise + z * (e.lean * f.rise - f.lean * e.rise) = 0 := by
    intro z; unfold ex; rw [div_eq_div_iff he'.ne' hf'.ne']; constructor <;> intro h <;> linear_combination h
  set turn := e.lean * f.rise - f.lean * e.rise with ht
  have ht' : (turn : ℝ) = e.lean * f.rise - f.lean * e.rise := by rw [ht]; push_cast; ring
  rw [key, ← ht'] at hy
  have t0 : turn ≠ 0 := by
    intro h0; obtain ⟨z, hz⟩ := hn; apply hz; rw [key, ← ht', h0]; rw [h0] at hy; simpa using hy
  have a1 : ((max low (max e.low f.low) : ℤ) : ℝ) < y := by push_cast; exact max_lt h1.1 (max_lt h1.2.1 h1.2.2)
  have a2 : y < ((min high (min e.high f.high) : ℤ) : ℝ) := by push_cast; exact lt_min h2.1 (lt_min h2.2.1 h2.2.2)
  have a3 : max low (max e.low f.low) < min high (min e.high f.high) := by exact_mod_cast a1.trans a2
  unfold crossing; simp only [most_eq, least_eq, decide_eq_true_iff, Bool.and_eq_true, a3, if_true, ← ht, t0, if_false]
  set below := if turn < 0 then 0 - turn else turn with hb
  set above := if turn < 0 then 0 - (f.cut * e.rise - e.cut * f.rise) else f.cut * e.rise - e.cut * f.rise with ha
  have b0 : 0 < below := by rw [hb]; split <;> omega
  have b1 : (0 : ℝ) < below := by exact_mod_cast b0
  have py : (above : ℝ) = y * below := by 
    rw [ha, hb]; by_cases ht : turn < 0
    · rw [if_pos ht, if_pos ht]; push_cast; linear_combination hy
    · rw [if_neg ht, if_neg ht]; push_cast; linear_combination -hy
  have c1 : max low (max e.low f.low) * below < above := by
    have : ((max low (max e.low f.low) : ℤ) : ℝ) * below < above := by rw [py]; exact mul_lt_mul_of_pos_right a1 b1
    exact_mod_cast this
  have c2 : above < min high (min e.high f.high) * below := by
    have : (above : ℝ) < ((min high (min e.high f.high) : ℤ) : ℝ) * below := by rw [py]; exact mul_lt_mul_of_pos_right a2 b1
    exact_mod_cast this
  rw [if_pos ⟨c1, c2⟩]
  exact ⟨_, List.mem_cons_self, by unfold pos; rw [py]; field_simp⟩

theorem crossings_of_mem {low high : ℤ} {rest : List Place} {p : Place} (e : Edge) : ∀ l : List Edge,
    p ∈ crossings_of low high e l rest → p ∈ rest ∨ Made low high p
  | [], h => Or.inl h
  | f :: l, h => by
    rw [crossings_of] at h
    rcases crossing_cases low high e f (crossings_of low high e l rest) with h1 | ⟨q, h1, h2⟩ <;> rw [h1] at h
    · exact crossings_of_mem e l h
    · rcases List.mem_cons.1 h with rfl | h
      · exact Or.inr h2
      · exact crossings_of_mem e l h
theorem crossing_rest {low high : ℤ} {rest : List Place} {p : Place} (e f : Edge) (h : p ∈ rest) : p ∈ crossing low high e f rest := by
  rcases crossing_cases low high e f rest with h1 | ⟨q, h1, h2⟩ <;> rw [h1]
  · exact h
  · exact List.mem_cons_of_mem _ h
theorem crossings_of_rest {low high : ℤ} {rest : List Place} {p : Place} (h : p ∈ rest) (e : Edge) : ∀ l : List Edge, p ∈ crossings_of low high e l rest
  | [] => h
  | f :: l => crossing_rest e f (crossings_of_rest h e l)
theorem crossings_mem {low high : ℤ} {rest : List Place} {p : Place} : ∀ l : List Edge, p ∈ crossings low high l rest → p ∈ rest ∨ Made low high p
  | [], h => Or.inl h
  | e :: l, h => by rcases crossings_of_mem e l h with h | h; exacts [crossings_mem l h, Or.inr h]
theorem crossings_rest {low high : ℤ} {rest : List Place} {p : Place} (h : p ∈ rest) : ∀ l : List Edge, p ∈ crossings low high l rest
  | [] => h
  | e :: l => crossings_of_rest (crossings_rest h l) e l

section
variable {low high : ℤ} {y : ℝ}
/-- The two edges are there around the height `y`, and their lines meet there and are not the same. -/
def Meet (low high : ℤ) (y : ℝ) (e f : Edge) : Prop := ((low : ℝ) < y ∧ (e.low : ℝ) < y ∧ (f.low : ℝ) < y) ∧ (y < high ∧ y < e.high ∧ y < f.high) ∧
  ex e y = ex f y ∧ ∃ z, ex e z ≠ ex f z
theorem Meet.symm {e f : Edge} (h : Meet low high y e f) : Meet low high y f e :=
  ⟨⟨h.1.1, h.1.2.2, h.1.2.1⟩, ⟨h.2.1.1, h.2.1.2.2, h.2.1.2.1⟩, h.2.2.1.symm, h.2.2.2.imp fun _ => Ne.symm⟩

theorem crossings_of_has (rest : List Place) {e f : Edge} (he : 0 < e.rise) (hf : 0 < f.rise) (h : Meet low high y e f) : ∀ l : List Edge, f ∈ l →
    ∃ p ∈ crossings_of low high e l rest, pos p = y
  | [], hl => absurd hl (by simp)
  | g :: l, hl => by
    rcases List.mem_cons.1 hl with rfl | hl
    · exact crossing_has _ he hf h.1 h.2.1 h.2.2.1 h.2.2.2
    · obtain ⟨p, hp, h1⟩ := crossings_of_has rest he hf h l hl; exact ⟨p, crossing_rest e g hp, h1⟩

theorem crossings_has (rest : List Place) {e f : Edge} (he : 0 < e.rise) (hf : 0 < f.rise) (h : Meet low high y e f) : ∀ l : List Edge, e ∈ l → f ∈ l →
    ∃ p ∈ crossings low high l rest, pos p = y
  | [], hl, _ => absurd hl (by simp)
  | g :: l, h1, h2 => by
    rcases List.mem_cons.1 h1 with rfl | i1 <;> rcases List.mem_cons.1 h2 with rfl | i2
    · obtain ⟨z, hz⟩ := h.2.2.2; exact absurd rfl hz
    · exact crossings_of_has _ he hf h l i2
    · exact crossings_of_has _ hf he h.symm l i1
    · obtain ⟨p, hp, h3⟩ := crossings_has rest he hf h l i1 i2; exact ⟨p, crossings_of_rest hp g l, h3⟩
end

/-! ## A strip -/

theorem slabs_ok (alone : Bool) {l : List Edge} (hr : ∀ e ∈ l, 0 < e.rise) {low high : ℝ}
    (hc : ∀ k y, low < y → y < high → Even (cnt (Act y) k l)) (H : List Place)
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
    obtain ⟨s1, s2, s3⟩ := slab_ok alone hr ha hb (fun k y y1 y2 => hc k y (h1.trans_lt y1) (y2.trans_le b2)) b1 quiet
    obtain ⟨i1, i2, i3⟩ := slabs_ok alone hr hc H hq hs b hb (fun p hp => hf p (by simp [hp])) o2 (h1.trans b1) b2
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

theorem within_eq (low high : ℤ) : ∀ l : List Edge, within low high l = l.filter fun e => e.low < high ∧ low < e.high
  | [] => rfl
  | e :: l => by unfold within; rw [within_eq low high l]; by_cases h : e.low < high <;> by_cases h2 : low < e.high <;> simp [h, h2]

theorem strip_ok (alone : Bool) {l : List Edge} (hr : ∀ e ∈ l, 0 < e.rise) (hc : Closed l) {low high : ℤ} (h : low < high) :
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
  obtain ⟨s1, s2, s3⟩ := slabs_ok alone (l := here) (fun e he => hr e (mem e he)) (low := low) (high := high)
    (fun k y y1 y2 => by rw [same y y1 y2 (Act y) (fun _ h => h)]; exact hc k y) (sorted H) quiet (sorted H) first (by simp [hf])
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

/-! ## All strips -/

/-- The area of the points in strip `j`, in square units. -/
def part_in (alone : Bool) (l : List Edge) (u j : ℤ) : ℝ := (∫⁻ y in Ico ((j * u : ℤ) : ℝ) ((j * u + u : ℤ) : ℝ), slice alone l y).toReal

theorem strips_ok (s : Surface) {u : ℤ} (hu : 0 < u) (alone : Bool) {l : List Edge} (hr : ∀ e ∈ l, 0 < e.rise) (hc : Closed l) (top : ℤ)
    (h0 : ∀ j, top ≤ j * u → part_in alone l u j = 0) : ∀ (n : ℕ) (j : ℤ), top - j * u ≤ n * u →
      AllGood (strips s u alone l top j (j * u)) ∧
        total (strips s u alone l top j (j * u)) = ∑ i ∈ Finset.range n, (cell s (j + i) : ℝ) * part_in alone l u (j + i) := by
  intro n
  induction n with
  | zero => intro j hj; have : ¬ j * u < top := by simp at hj; omega
            unfold strips; simp [this, AllGood, total]
  | succ n ih =>
    intro j hj
    by_cases h : j * u < top
    · have hs : (j + 1) * u = j * u + u := by ring
      obtain ⟨i1, i2⟩ := ih (j + 1) (by push_cast at hj; rw [hs]; nlinarith)
      obtain ⟨s1, s2, s3⟩ := strip_ok alone hr hc (low := j * u) (high := j * u + u) (by omega)
      have ht : strips s u alone l top j (j * u) =
          times (cell s j) (Vox.strip alone l (j * u) (j * u + u)) :: strips s u alone l top (j + 1) ((j + 1) * u) := by
        rw [strips.eq_1]; simp [hu, h, hs]
      rw [ht]; constructor
      · intro f hf; rcases List.mem_cons.1 hf with rfl | hf; exacts [s1, i1 f hf]
      · have hv : val (times (cell s j) (Vox.strip alone l (j * u) (j * u + u))) = cell s j * part_in alone l u j := by
          unfold part_in; rw [s3, ENNReal.toReal_ofReal s2]; simp [val, times]; ring
        rw [Finset.sum_range_succ']; simp only [total, List.map_cons, List.sum_cons] at *
        rw [hv, i2, add_comm]; congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_; push_cast; rw [show j + 1 + (i : ℤ) = j + (i + 1) by ring]
        · simp
    · unfold strips; simp only [h, decide_false, Bool.and_false, Bool.false_eq_true, if_false]
      refine ⟨by simp [AllGood], ?_⟩
      rw [Finset.sum_eq_zero]; · simp [total]
      intro i _; rw [h0 _ (by nlinarith), mul_zero]

theorem measured_ok (s : Surface) {u : ℤ} (hu : 0 < u) (alone : Bool) {l : List Edge} (hr : ∀ e ∈ l, 0 < e.rise) (hc : Closed l) {south north : ℤ}
    (h0 : ∀ y : ℝ, y < south ∨ north ≤ y → slice alone l y = 0) :
    Good (measured s u alone l south north) ∧
      val (measured s u alone l south north) = 10 / u ^ 2 * ∑' j : ℤ, (cell s j : ℝ) * part_in alone l u j := by
  have zero : ∀ j : ℤ, (j * u + u ≤ south ∨ north ≤ j * u) → part_in alone l u j = 0 := by
    intro j hj; unfold part_in
    rw [setLIntegral_congr_fun measurableSet_Ico (g := fun _ => 0) (fun y hy => ?_)]; · simp
    apply h0; rcases hj with hj | hj
    · left; have : ((j * u + u : ℤ) : ℝ) ≤ south := by exact_mod_cast hj
      exact hy.2.trans_le this
    · right; have : (north : ℝ) ≤ ((j * u : ℤ) : ℝ) := by exact_mod_cast hj
      exact this.trans hy.1
  have start : south / u * u ≤ south := Int.ediv_mul_le _ hu.ne'
  set n := (north - south / u * u).toNat
  have hn : north - south / u * u ≤ n * u := by
    have : north - south / u * u ≤ n := Int.self_le_toNat _
    nlinarith [Int.natCast_nonneg n]
  obtain ⟨g1, g2⟩ := strips_ok s hu alone hr hc north (fun j hj => zero j (Or.inr hj)) n (south / u) hn
  obtain ⟨t1, t2⟩ := sum_ok _ 24 _ le_rfl g1
  unfold measured in_cm2
  set S := Vox.sum 24 (strips s u alone l north (south / u) (south / u * u))
  have g : Good ⟨10 * S.n, S.d * (u * u)⟩ := mul_pos t1 (mul_pos hu hu)
  obtain ⟨r1, r2⟩ := reduced_ok g
  refine ⟨r1, r2.trans ?_⟩
  have hv : val ⟨10 * S.n, S.d * (u * u)⟩ = 10 / u ^ 2 * val S := by
    have : (0 : ℝ) < S.d := by exact_mod_cast t1
    have : (0 : ℝ) < u := by exact_mod_cast hu
    unfold val; push_cast; field_simp
  rw [hv, t2, g2]; congr 1
  let f : ℕ ↪ ℤ := ⟨fun i => south / u + i, fun a b h => by simpa using h⟩
  rw [tsum_eq_sum (s := (Finset.range n).map f), Finset.sum_map]; · rfl
  intro j hj; rw [zero j, mul_zero]
  by_contra hx; push Not at hx; apply hj
  rw [Finset.mem_map]
  have h1 : south / u ≤ j := by
    by_contra h; push Not at h
    have : (j + 1) * u ≤ south / u * u := mul_le_mul_of_nonneg_right (by omega) hu.le
    nlinarith
  refine ⟨(j - south / u).toNat, Finset.mem_range.2 ?_, ?_⟩
  · have : (j - south / u) * u < north - south / u * u := by nlinarith
    have : j - south / u < n * 1 := by
      by_contra h; push Not at h; nlinarith [Int.self_le_toNat (north - south / u * u)]
    omega
  · show south / u + ((j - south / u).toNat : ℤ) = j; omega

/-! ## Two dimensions -/

theorem hit_measurable (e : Edge) : MeasurableSet {p : Pt | Hit p e} := by
  have h1 : Measurable fun p : Pt => ex e p.2 := by unfold ex; fun_prop
  exact ((measurableSet_le measurable_const measurable_snd).inter (measurableSet_lt measurable_snd measurable_const)).inter (measurableSet_lt measurable_fst h1)

theorem cnt_measurable (k : ℤ) : ∀ l : List Edge, Measurable fun p : Pt => cnt (Hit p) k l
  | [] => by simp [cnt]
  | e :: l => by
    have : (fun p : Pt => cnt (Hit p) k (e :: l)) = fun p => cnt (Hit p) k l + if e.part = k ∧ Hit p e then 1 else 0 := by
      funext p; simp [cnt, List.countP_cons]
    rw [this]
    refine (cnt_measurable k l).add (Measurable.ite ?_ measurable_const measurable_const)
    by_cases h : e.part = k
    · simpa [h] using hit_measurable e
    · simp [h]

theorem in_measurable (alone : Bool) (l : List Edge) : MeasurableSet {p | In alone l p} := by
  have h : ∀ k, MeasurableSet {p : Pt | Odd (cnt (Hit p) k l)} := fun k => (cnt_measurable k l) (MeasurableSet.of_discrete (s := {n | Odd n}))
  have e : {p | In alone l p} = (⋃ k : ℤ, {p | 0 ≤ k} ∩ {p | Odd (cnt (Hit p) k l)}) ∩ ({p | alone = true} ∪ ⋃ k : ℤ, {p | k < 0} ∩ {p | Odd (cnt (Hit p) k l)}) := by
    ext p; simp [In, Two]
  rw [e]
  exact (MeasurableSet.iUnion fun k => (MeasurableSet.const _).inter (h k)).inter
    ((MeasurableSet.const _).union (MeasurableSet.iUnion fun k => (MeasurableSet.const _).inter (h k)))

/-- By Fubini, the area of the points between two heights is the integral of the lengths. -/
theorem area_slices (alone : Bool) (l : List Edge) (a b : ℝ) :
    volume ({p : Pt | In alone l p} ∩ {p | a ≤ p.2 ∧ p.2 < b}) = ∫⁻ y in Ico a b, slice alone l y := by
  have m : MeasurableSet ({p : Pt | In alone l p} ∩ {p | a ≤ p.2 ∧ p.2 < b}) :=
    (in_measurable alone l).inter ((measurableSet_le measurable_const measurable_snd).inter (measurableSet_lt measurable_snd measurable_const))
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm m, ← lintegral_indicator measurableSet_Ico]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ Ico a b
  · rw [indicator_of_mem hy]; unfold slice; congr 1; ext x; simp [hy.1, hy.2]
  · rw [indicator_of_notMem hy]; convert measure_empty (μ := (volume : Measure ℝ)); ext x; simp; intro _ h1; by_contra h2; exact hy ⟨h1, not_le.1 h2⟩

/-! ## Degrees -/

/-- The position of a corner in degrees, when a hundredth of a degree has `u` units. -/
def degrees (u : ℤ) (c : Corner) : Pt := ((c.x : ℝ) / (100 * u), (c.y : ℝ) / (100 * u))
def inDegrees (u : ℤ) (w : List (List (List Corner))) : List (List (List Pt)) := w.map (List.map (List.map (degrees u)))
/-- The points of a shape. -/
def points (u : ℤ) (w : List (List (List Corner))) : Set Pt := {p | InShape p (inDegrees u w)}
/-- Strip `j` has the latitudes from j / 100 to (j + 1) / 100 degree. -/
def band (j : ℤ) : Set Pt := {p | (j : ℝ) / 100 ≤ p.2 ∧ p.2 < ((j : ℝ) + 1) / 100}
/-- The area of a set of points in square centimetres: over all strips, 100,000 K times the area in square degrees. -/
def ground (K : ℤ → ℝ) (S : Set Pt) : ℝ := ∑' j : ℤ, 100000 * K j * (volume (S ∩ band j)).toReal

theorem crosses_scale {r : ℝ} (hr : 0 < r) (p a b : Pt) : Crosses (r • p) (r • a) (r • b) ↔ Crosses p a b := by
  have h : ∀ x y : ℝ, r * x ≤ r * y ↔ x ≤ y := fun x y => mul_le_mul_iff_right₀ hr
  have h' : ∀ x y : ℝ, r * x < r * y ↔ x < y := fun x y => mul_lt_mul_iff_right₀ hr
  have hl : lineAt (r • a) (r • b) (r • p).2 = r * lineAt a b p.2 := by
    unfold lineAt; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [← mul_sub, ← mul_sub, ← mul_sub, mul_assoc, mul_left_comm (p.2 - a.2), mul_div_mul_left _ _ hr.ne', mul_add, mul_div_assoc]
  unfold Crosses; rw [hl]; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, h, h']

theorem inShape_scale {u : ℤ} (hu : 0 < u) (p : Pt) (w : List (List (List Corner))) :
    InShape ((100 * (u : ℝ)) • p) (shape w) ↔ InShape p (inDegrees u w) := by
  have hr : 0 < 100 * (u : ℝ) := by have : (0 : ℝ) < u := by exact_mod_cast hu
                                    linarith
  have hc : ∀ c : Corner, cast c = (100 * (u : ℝ)) • degrees u c := by
    intro c; unfold cast degrees; ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> rw [mul_div_cancel₀ _ hr.ne']
  have h1 : ∀ r : List Corner, InRing ((100 * (u : ℝ)) • p) (ring r) ↔ InRing p (r.map (degrees u)) := by
    intro r
    have e1 : pairs (ring r) = (pairs r).map (Prod.map cast cast) := by simp [pairs, ring, ← List.map_tail, ← List.map_take, ← List.map_append, List.zip_map]
    have e2 : pairs (r.map (degrees u)) = (pairs r).map (Prod.map (degrees u) (degrees u)) := by simp [pairs, ← List.map_tail, ← List.map_take, ← List.map_append, List.zip_map]
    unfold InRing; rw [e1, e2, List.countP_map, List.countP_map]
    have : ((fun s : Pt × Pt => decide (Crosses ((100 * (u : ℝ)) • p) s.1 s.2)) ∘ Prod.map cast cast) =
        ((fun s : Pt × Pt => decide (Crosses p s.1 s.2)) ∘ Prod.map (degrees u) (degrees u)) := by
      funext s; simp only [Function.comp, Prod.map, hc, crosses_scale hr]
    rw [this]
  have h2 : ∀ r : List (List Corner), InPart ((100 * (u : ℝ)) • p) (part r) ↔ InPart p (r.map (List.map (degrees u))) := by
    intro r; unfold InPart part; rw [List.countP_map, List.countP_map]
    have : (fun r => decide (InRing ((100 * (u : ℝ)) • p) r)) ∘ ring = (fun r => decide (InRing p r)) ∘ List.map (degrees u) := by
      funext r; simp only [Function.comp, h1]
    rw [this]
  rw [inShape_map]; unfold InShape inDegrees; simp only [List.mem_map, exists_exists_and_eq_and, h2]

/-- The sum over the strips, for a set that is given in units. -/
theorem ground_of (s : Surface) {u : ℤ} (hu : 0 < u) (alone : Bool) (l : List Edge) (S : Set Pt)
    (hS : ∀ p, In alone l ((100 * (u : ℝ)) • p) ↔ p ∈ S) :
    10 / (u : ℝ) ^ 2 * ∑' j : ℤ, (cell s j : ℝ) * part_in alone l u j = ground (fun j => cell s j) S := by
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hr : 0 < 100 * (u : ℝ) := by linarith
  unfold ground; rw [← tsum_mul_left]
  refine tsum_congr fun j => ?_
  have e : S ∩ band j = (fun p : Pt => (100 * (u : ℝ)) • p) ⁻¹' ({p : Pt | In alone l p} ∩ {p | ((j * u : ℤ) : ℝ) ≤ p.2 ∧ p.2 < ((j * u + u : ℤ) : ℝ)}) := by
    ext p; simp only [mem_inter_iff, mem_preimage, mem_setOf_eq, hS, band, Prod.smul_snd, smul_eq_mul]
    have h1 : (j : ℝ) / 100 ≤ p.2 ↔ ((j * u : ℤ) : ℝ) ≤ 100 * u * p.2 := by
      rw [div_le_iff₀ (by norm_num)]; push_cast; constructor <;> intro h <;> nlinarith
    have h2 : p.2 < ((j : ℝ) + 1) / 100 ↔ 100 * u * p.2 < ((j * u + u : ℤ) : ℝ) := by
      rw [lt_div_iff₀ (by norm_num)]; push_cast; constructor <;> intro h <;> nlinarith
    rw [h1, h2]
  haveI : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by rw [Measure.volume_eq_prod]; infer_instance
  rw [e, Measure.addHaar_preimage_smul _ hr.ne', area_slices, ENNReal.toReal_mul]
  unfold part_in
  have f : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  rw [f, ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (by positivity)]
  field_simp; ring

theorem rise_pos : ∀ (n s : ℤ) (w : List (List (List Corner))) (rest : List Edge), (∀ e ∈ rest, 0 < e.rise) → ∀ e ∈ edges n s w rest, 0 < e.rise := by
  have h1 : ∀ m a b rest, (∀ e ∈ rest, 0 < e.rise) → ∀ e ∈ side m a b rest, 0 < e.rise := by
    intro m a b rest h e he; unfold side at he; simp only [decide_eq_true_iff] at he
    split at he
    · rcases List.mem_cons.1 he with rfl | he; exacts [by simp [upward]; omega, h e he]
    · split at he
      · rcases List.mem_cons.1 he with rfl | he; exacts [by simp [upward]; omega, h e he]
      · exact h e he
  have h2 : ∀ m f later a rest, (∀ e ∈ rest, 0 < e.rise) → ∀ e ∈ sides m f a later rest, 0 < e.rise := by
    intro m f later; induction later with
    | nil => intro a rest h; exact h1 m a f rest h
    | cons b l ih => intro a rest h; exact h1 m a b _ (ih b rest h)
  have h3 : ∀ m r rest, (∀ e ∈ rest, 0 < e.rise) → ∀ e ∈ ring_edges m r rest, 0 < e.rise := by
    intro m r rest h; rcases r with _ | ⟨a, l⟩; exacts [h, h2 m a l a rest h]
  have h4 : ∀ m r rest, (∀ e ∈ rest, 0 < e.rise) → ∀ e ∈ part_edges m r rest, 0 < e.rise := by
    intro m r rest h; induction r with
    | nil => exact h
    | cons a l ih => exact h3 m a _ ih
  intro n s w; induction w generalizing n with
  | nil => intro rest h; exact h
  | cons a l ih => intro rest h; exact h4 n a _ (ih (n + s) rest h)

theorem slice_zero {alone : Bool} {l : List Edge} {y : ℝ} (h : ∀ x, ¬ In alone l (x, y)) : slice alone l y = 0 := by
  unfold slice; simp [h]

theorem ground_empty (K : ℤ → ℝ) {S : Set Pt} (h : S = ∅) : ground K S = 0 := by simp [ground, h]

/-- **The area of a shape** is the area of its set of points. -/
theorem area_ok (s : Surface) {u : ℤ} (hu : 0 < u) (w : List (List (List Corner))) :
    Good (Vox.area s u w) ∧ val (Vox.area s u w) = ground (fun j => cell s j) (points u w) := by
  have hb := fun p => shape_box_has (p := p) (r := w)
  unfold Vox.area
  rcases hbox : shape_box w .nothing with _ | ⟨a, b, south, north⟩ <;> simp only [hbox] at hb ⊢
  · refine ⟨zero_good, ?_⟩; rw [zero_val, ground_empty]; ext p
    simp only [points, mem_setOf_eq, mem_empty_iff_false, iff_false, ← inShape_scale hu]; exact fun h => hb _ h
  · have hin := in_alone w
    obtain ⟨h1, h2⟩ := measured_ok s hu true (rise_pos 0 1 w [] (by simp)) (closed_edges (rest := []) (fun k y => by simp [cnt]) 0 1 w)
      (south := south) (north := north) (fun y hy => slice_zero fun x hx => by
        have := hb _ ((hin _).1 hx); simp only [InBox] at this; rcases hy with hy | hy <;> linarith [this.2.2.1, this.2.2.2])
    exact ⟨h1, h2.trans (ground_of s hu true _ _ fun p => by rw [hin, inShape_scale hu]; rfl)⟩

/-- **The shared area** of two shapes is the area of the points that are in both. -/
theorem shared_ok (s : Surface) {u : ℤ} (hu : 0 < u) (w r : List (List (List Corner))) :
    Good (Vox.shared s u w r) ∧ val (Vox.shared s u w r) = ground (fun j => cell s j) (points u w ∩ points u r) := by
  have both := near_both w r
  unfold Vox.shared; simp only at both ⊢
  set r' := near (shape_box w .nothing) r
  set w' := near (shape_box r' .nothing) w
  have set_eq : points u w ∩ points u r = {p | InShape ((100 * (u : ℝ)) • p) (shape w') ∧ InShape ((100 * (u : ℝ)) • p) (shape r')} := by
    ext p; simp only [points, mem_inter_iff, mem_setOf_eq, ← inShape_scale hu, both]
  have hb := fun p => shape_box_has (p := p) (r := w')
  have hb2 := fun p => shape_box_has (p := p) (r := r')
  rcases hbox : shape_box w' .nothing with _ | ⟨a, b, south, north⟩ <;> simp only [hbox] at hb ⊢
  · refine ⟨zero_good, ?_⟩; rw [zero_val, ground_empty]; rw [set_eq]; ext p
    simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]; exact fun h => hb _ h.1
  rcases hbox2 : shape_box r' .nothing with _ | ⟨a2, b2, south2, north2⟩ <;> simp only [hbox2] at hb2 ⊢
  · refine ⟨zero_good, ?_⟩; rw [zero_val, ground_empty]; rw [set_eq]; ext p
    simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]; exact fun h => hb2 _ h.2
  have hin := in_both w' r'
  obtain ⟨h1, h2⟩ := measured_ok s hu false (rise_pos 0 1 w' _ (rise_pos (-1) (-1) r' [] (by simp)))
    (closed_edges (closed_edges (rest := []) (fun k y => by simp [cnt]) (-1) (-1) r') 0 1 w')
    (south := most south south2) (north := least north north2) (fun y hy => slice_zero fun x hx => by
      have h := (hin _).1 hx
      have b1 := hb _ h.1; have b2 := hb2 _ h.2; simp only [InBox] at b1 b2
      rw [most_eq, least_eq] at hy; push_cast at hy
      rcases hy with hy | hy
      · rcases lt_max_iff.1 hy with hy | hy <;> linarith [b1.2.2.1, b2.2.2.1]
      · rcases min_le_iff.1 hy with hy | hy <;> linarith [b1.2.2.2, b2.2.2.2])
  exact ⟨h1, h2.trans (ground_of s hu false _ _ fun p => by rw [hin, set_eq]; rfl)⟩

end Shapes
