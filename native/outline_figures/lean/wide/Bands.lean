import Sheets
import Laws

/-! From the sheets of a band to the area in the wide outline. -/
noncomputable section
open Classical MeasureTheory Set
namespace Shapes
open Vox

/-! ## The sheets with their numbers -/

theorem edges_put_eq (b : List Edge) : ∀ a : List Edge, edges_put a b = a ++ b
  | [] => rfl
  | e :: a => by simp only [edges_put, List.cons_append, edges_put_eq b a]
theorem sheets_put_eq (b : List (List Edge)) : ∀ a : List (List Edge), sheets_put a b = a ++ b
  | [] => rfl
  | e :: a => by simp only [sheets_put, List.cons_append, sheets_put_eq b a]
theorem numbered_cnt (p : Pt) (n k : ℤ) (rest : List Edge) : ∀ l : List Edge, cnt (Hit p) k (numbered n l rest) = (if n = k then l.countP (fun e => Hit p e) else 0) + cnt (Hit p) k rest
  | [] => by simp [numbered]
  | e :: l => by
    have ih := numbered_cnt p n k rest l
    unfold numbered; unfold cnt at *; rw [List.countP_cons, ih, List.countP_cons]
    have : Hit p { part := n, low := e.low, high := e.high, cut := e.cut, lean := e.lean, rise := e.rise } ↔ Hit p e := Iff.rfl
    simp only [this]; by_cases h : n = k <;> by_cases h2 : Hit p e <;> simp [h, h2]; omega
theorem sheet_cnt (p : Pt) : ∀ (l : List (List Edge)) (n : ℤ), (∀ k, n < k → cnt (Hit p) k (sheet_edges n l) = 0) ∧ ((∃ k, Odd (cnt (Hit p) k (sheet_edges n l))) ↔ Any l p)
  | [], n => by simp [sheet_edges, cnt, Any]
  | g :: l, n => by
    obtain ⟨a, b⟩ := sheet_cnt p l (n - 1)
    unfold sheet_edges; simp only [numbered_cnt]
    refine ⟨fun k hk => by rw [a k (by omega), if_neg (by omega)], ?_⟩
    unfold Any at b ⊢; rw [List.exists_mem_cons_iff, ← b]
    constructor
    · rintro ⟨k, hk⟩; by_cases h : n = k
      · subst h; rw [a n (by omega), if_pos rfl, add_zero] at hk; exact Or.inl hk
      · rw [if_neg h, zero_add] at hk; exact Or.inr ⟨k, hk⟩
    · rintro (h | ⟨k, hk⟩)
      · exact ⟨n, by rw [a n (by omega), if_pos rfl, add_zero]; exact h⟩
      · have : k ≤ n - 1 := by by_contra h; rw [a k (by omega)] at hk; simp at hk
        exact ⟨k, by rw [if_neg (by omega), zero_add]; exact hk⟩
theorem sheet_rises : ∀ (l : List (List Edge)) (n : ℤ), n < 0 → (∀ s ∈ l, Rises s) → ∀ e ∈ sheet_edges n l, 0 < e.rise ∧ e.part < 0
  | [], n, _, _, e, he => by simp [sheet_edges] at he
  | g :: l, n, hn, h, e, he => by
    have num : ∀ (l rest : List Edge), Rises l → (∀ e ∈ rest, 0 < e.rise ∧ e.part < 0) → ∀ e ∈ numbered n l rest, 0 < e.rise ∧ e.part < 0 := by
      intro l rest; induction l with
      | nil => intro _ h; exact h
      | cons f l ih =>
        intro h1 h2 e he; unfold numbered at he; rcases List.mem_cons.1 he with rfl | he
        · exact ⟨(h1 f (by simp)).1, hn⟩
        · exact ih (fun f hf => h1 f (List.mem_cons_of_mem _ hf)) h2 e he
    unfold sheet_edges at he
    exact num g _ (h g (by simp)) (sheet_rises l (n - 1) (by omega) (fun s m => h s (List.mem_cons_of_mem _ m))) e he
theorem cnt_append (C : Edge → Prop) (k : ℤ) (a b : List Edge) : cnt C k (a ++ b) = cnt C k a + cnt C k b := by unfold cnt; rw [List.countP_append]
theorem cnt_zero {C : Edge → Prop} {k : ℤ} {l : List Edge} (h : ∀ e ∈ l, e.part ≠ k) : cnt C k l = 0 := by
  unfold cnt; rw [List.countP_eq_zero]; intro e he; simp [h e he]
theorem two_sheets (C : Edge → Prop) {P : List Edge} (hP : ∀ e ∈ P, 0 ≤ e.part) {l : List (List Edge)} (hl : ∀ s ∈ l, Rises s) :
    Two false (fun k => cnt C k (P ++ sheet_edges (-1) l)) ↔ (∃ k, 0 ≤ k ∧ Odd (cnt C k P)) ∧ ∃ k, Odd (cnt C k (sheet_edges (-1) l)) := by
  have S := sheet_rises l (-1) (by norm_num) hl
  unfold Two; simp only [cnt_append, Bool.false_eq_true, false_or]
  refine and_congr ⟨fun ⟨k, h0, h⟩ => ⟨k, h0, ?_⟩, fun ⟨k, h0, h⟩ => ⟨k, h0, ?_⟩⟩ ⟨fun ⟨k, h0, h⟩ => ⟨k, ?_⟩, fun ⟨k, h⟩ => ?_⟩
  · rwa [cnt_zero (l := sheet_edges (-1) l) (fun e he => by have := (S e he).2; omega), add_zero] at h
  · rwa [cnt_zero (l := sheet_edges (-1) l) (fun e he => by have := (S e he).2; omega), add_zero]
  · rwa [cnt_zero (l := P) (fun e he => by have := hP e he; omega), zero_add] at h
  · have h0 : k < 0 := by by_contra h0; rw [cnt_zero (fun e he => by have := (S e he).2; omega)] at h; simp at h
    exact ⟨k, h0, by rwa [cnt_zero (l := P) (fun e he => by have := hP e he; omega), zero_add]⟩
/-- The points of the polygon that are in some sheet. -/
def Both (P : List Edge) (l : List (List Edge)) (p : Pt) : Prop := In true P p ∧ Any l p
theorem in_sheets {P : List Edge} (hP : ∀ e ∈ P, 0 ≤ e.part) {l : List (List Edge)} (hl : ∀ s ∈ l, Rises s) (p : Pt) :
    In false (edges_put P (sheet_edges (-1) l)) p ↔ Both P l p := by
  unfold In Both; rw [edges_put_eq, two_sheets _ hP hl, (sheet_cnt p l (-1)).2]; simp [In, Two]

/-! ## One band -/

/-- What is known of the polygon's edges between two heights. -/
structure Fits (P : List Edge) (west east low high : ℤ) : Prop where
  rise : ∀ e ∈ P, 0 < e.rise
  parts : ∀ e ∈ P, 0 ≤ e.part
  even : ∀ (k : ℤ) (y : ℝ), low ≤ y → y < high → Even (cnt (Act y) k P)
  side : ∀ x y : ℝ, low ≤ y → y < high → In true P (x, y) → west ≤ x ∧ x < east
theorem Fits.part {P : List Edge} {west east low high a b : ℤ} (h : Fits P west east low high) (h1 : low ≤ a) (h2 : b ≤ high) : Fits P west east a b := by
  have h1' : (low : ℝ) ≤ a := by exact_mod_cast h1
  have h2' : (b : ℝ) ≤ high := by exact_mod_cast h2
  exact ⟨h.rise, h.parts, fun k y y1 y2 => h.even k y (h1'.trans y1) (y2.trans_le h2'), fun x y y1 y2 => h.side x y (h1'.trans y1) (y2.trans_le h2')⟩
theorem within_cnt {low high : ℤ} {y : ℝ} (y1 : (low : ℝ) ≤ y) (y2 : y < high) {C : Edge → Prop} (hC : ∀ e, C e → Act y e) (k : ℤ) (P : List Edge) : cnt C k (within low high P) = cnt C k P := by
  have := within_count y1 y2 (fun e => e.part = k ∧ C e) (fun e h => hC e h.2) P
  unfold cnt; convert this
theorem within_in {low high : ℤ} {x y : ℝ} (y1 : (low : ℝ) ≤ y) (y2 : y < high) (P : List Edge) : In true (within low high P) (x, y) ↔ In true P (x, y) := by
  unfold In; simp only [within_cnt y1 y2 (C := Hit (x, y)) (fun e h => h.1)]
theorem Fits.cutOff {P : List Edge} {west east low high : ℤ} (h : Fits P west east low high) : Fits (within low high P) west east low high := by
  have sub : ∀ e ∈ Vox.within low high P, e ∈ P := fun e he => by rw [within_eq] at he; exact (List.mem_filter.1 he).1
  exact ⟨fun e he => h.rise e (sub e he), fun e he => h.parts e (sub e he), fun k y y1 y2 => by rw [within_cnt y1 y2 (fun _ h => h)]; exact h.even k y y1 y2,
    fun x y y1 y2 k => h.side x y y1 y2 ((within_in y1 y2 P).1 k)⟩
/-- The length of a line that is in the polygon and in a sheet. -/
def width (P : List Edge) (l : List (List Edge)) (y : ℝ) : ENNReal := volume {x : ℝ | Both P l (x, y)}

theorem band_ok : ∀ (n : ℕ) (rounds : ℤ) (P : List Edge) (l : List (List Edge)) (west east low high : ℤ), rounds.toNat ≤ n → low < high → Fits P west east low high → (∀ s ∈ l, Rises s) →
    Good (Vox.band rounds P l west east low high) ∧ 0 ≤ val (Vox.band rounds P l west east low high) ∧
      ∫⁻ y in Ico (low : ℝ) high, width P l y = ENNReal.ofReal (val (Vox.band rounds P l west east low high)) := by
  intro n
  induction n with
  | zero => ?_
  | succ n ih => ?_
  all_goals
    intro rounds P l west east low high hn lh hP hl
    rw [Vox.band.eq_1]; simp only
    have fP := hP.cutOff
    have fl := sheets_left_rises west east low high l hl
    have same : ∀ y ∈ Ico (low : ℝ) high, width P l y = width (Vox.within low high P) (sheets_left l west east low high) y := by
      intro y hy; unfold width; congr 1; ext x; simp only [mem_setOf_eq, Both, within_in hy.1 hy.2]
      refine and_congr_right fun h => ?_
      obtain ⟨x1, x2⟩ := hP.side x y hy.1 hy.2 h
      exact (sheets_left_ok hy.1 hy.2 x1 x2 l hl).symm
    rw [setLIntegral_congr_fun measurableSet_Ico same]
    generalize Vox.within low high P = P' at *
    generalize sheets_left l west east low high = l' at *
    rcases l' with _ | ⟨s, l'⟩
    · refine ⟨zero_good, zero_val.ge, ?_⟩; simp [zero_val, width, Both, Any]
    simp only
    split
    · rename_i full
      have west_open : ∀ y : ℝ, low < y → y < high → ¬ Two true (fun k => cnt (Act y) k P') := by
        rintro y y1 y2 ⟨⟨k, _, h⟩, -⟩; exact (Nat.not_odd_iff_even.2 (fP.even k y y1.le y2)) h
      obtain ⟨g1, g2, g3⟩ := strip_open true fP.rise lh west_open
      refine ⟨g1, g2, ?_⟩; rw [← g3]
      refine setLIntegral_congr_fun measurableSet_Ico fun y hy => ?_
      unfold width slice; congr 1; ext x; simp only [mem_setOf_eq, Both]
      exact ⟨fun h => h.1, fun h => ⟨h, some_full_ok hy.1 hy.2 (fP.side x y hy.1 hy.2 h).2 _ fl full⟩⟩
    have leaf : Good (strip false (edges_put P' (sheet_edges (0 - 1) (s :: l'))) low high) ∧ 0 ≤ val (strip false (edges_put P' (sheet_edges (0 - 1) (s :: l'))) low high) ∧
        ∫⁻ y in Ico (low : ℝ) high, width P' (s :: l') y = ENNReal.ofReal (val (strip false (edges_put P' (sheet_edges (0 - 1) (s :: l'))) low high)) := by
      rw [show (0 : ℤ) - 1 = -1 by norm_num]
      obtain ⟨g1, g2, g3⟩ := strip_open false (l := edges_put P' (sheet_edges (-1) (s :: l'))) (low := low) (high := high) (by
          intro e he; rw [edges_put_eq] at he; rcases List.mem_append.1 he with he | he; exacts [fP.rise e he, (sheet_rises _ (-1) (by norm_num) fl e he).1]) lh (by
          intro y y1 y2; rw [edges_put_eq, two_sheets _ fP.parts fl]; rintro ⟨⟨k, _, h⟩, -⟩; exact (Nat.not_odd_iff_even.2 (fP.even k y y1.le y2)) h)
      refine ⟨g1, g2, ?_⟩; rw [← g3]
      refine setLIntegral_congr_fun measurableSet_Ico fun y hy => ?_
      unfold width slice; congr 1; ext x; simp only [mem_setOf_eq]; exact (in_sheets fP.parts fl _).symm
  · rw [if_neg (by simp only [Bool.and_eq_true, decide_eq_true_iff]; omega)]; exact leaf
  · split
    · rename_i c; simp only [Bool.and_eq_true, decide_eq_true_iff] at c
      set mid := (low + high) / 2 with hm
      have m1 : low < mid := by omega
      have m2 : mid < high := by omega
      obtain ⟨a1, a2, a3⟩ := ih (rounds - 1) P' (s :: l') west east low mid (by omega) m1 (fP.part le_rfl m2.le) fl
      obtain ⟨b1, b2, b3⟩ := ih (rounds - 1) P' (s :: l') west east mid high (by omega) m2 (fP.part m1.le le_rfl) fl
      obtain ⟨p1, p2⟩ := plus_ok a1 b1; obtain ⟨r1, r2⟩ := reduced_ok p1
      have m1' : (low : ℝ) ≤ mid := by exact_mod_cast m1.le
      have m2' : (mid : ℝ) ≤ high := by exact_mod_cast m2.le
      refine ⟨r1, by rw [r2, p2]; exact add_nonneg a2 b2, ?_⟩
      rw [r2, p2, ENNReal.ofReal_add a2 b2, ← a3, ← b3, ← Ico_union_Ico_eq_Ico m1' m2', lintegral_union measurableSet_Ico]
      rw [Set.disjoint_left]; intro y hy hy2; exact absurd hy.2 (not_lt.2 hy2.1)
    · exact leaf

end Shapes
