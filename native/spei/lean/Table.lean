import Edge
import Numbers

/-! The table of the edges: the steps of Numbers.lean are those of Defs.lean, so each number of the table is near ln (N / (1 - N)). -/
namespace Spei
open Vox

theorem oddT_eq (x : ℤ) (n : ℕ) : ∀ j, odd_parts x j n = oddT x j n := by
  induction n with
  | zero => intro j; exact odd_parts_zero x j
  | succ n ih => intro j; rw [odd_parts_succ, ih]; rfl
theorem smallT_eq (p q : ℤ) : ln_small p q = smallT p q := by unfold ln_small ln_turned; rw [show (36 : ℤ) = ((36 : ℕ) : ℤ) from rfl, oddT_eq]; rfl
theorem upT_eq (p : ℤ) (n : ℕ) : ∀ q, ln_up p q n = upT p q n := by
  induction n with
  | zero => intro q; rw [Nat.cast_zero, ln_up_zero, smallT_eq]; rfl
  | succ n ih => intro q; rw [ln_up_succ, ih, smallT_eq]; rfl
theorem lnT_eq (p q : ℤ) : ln_of p q = lnT p q := by unfold ln_of lnT; rw [← upT_eq, ← upT_eq]; rfl
theorem expT_eq (p q : ℤ) (n : ℕ) : ∀ k, exp_parts p q k n = expT p q k n := by
  induction n with
  | zero => intro k; exact exp_parts_zero p q k
  | succ n ih => intro k; rw [exp_parts_succ, ih]; rfl
theorem stepT_eq (p q : ℤ) (n : ℕ) : ∀ k, step_parts p q k n = stepT p q k n := by
  induction n with
  | zero => intro k; exact step_parts_zero p q k
  | succ n ih => intro k; rw [step_parts_succ, ih]; rfl
theorem edgeT_eq (top low : ℤ) : edge_by_sums top low = edgeT top low := by
  have t : terms top low = (termsT top low : ℕ) := by unfold terms termsT; split_ifs <;> rfl
  unfold edge_by_sums edge_from edgeT; rw [t, expT_eq, stepT_eq, lnT_eq]

theorem nearT_at (l : List ℤ) : ∀ (i : ℤ) (n : ℕ) (v : ℤ), nearT l i = true → l[n]? = some v →
    v * 10 ^ 16 - 10 ^ 17 ≤ edgeT (2 * (i + n) + 1) 200 ∧ edgeT (2 * (i + n) + 1) 200 ≤ v * 10 ^ 16 + 10 ^ 17 := by
  induction l with
  | nil => intro i n v _ h; simp at h
  | cons x r ih =>
    intro i n v h e; rw [nearT, Bool.and_eq_true, decide_eq_true_iff] at h
    cases n with
    | zero => simp at e; rw [← e]; simpa using h.1
    | succ n => simp at e; have := ih (i + 1) n v h.2 e; push_cast; rw [show i + ((n : ℤ) + 1) = i + 1 + n by ring]; exact this
theorem chunks (i : ℕ) (h : i < 33) : chunk i = true := by
  interval_cases i
  · exact chunk_0
  · exact chunk_1
  · exact chunk_2
  · exact chunk_3
  · exact chunk_4
  · exact chunk_5
  · exact chunk_6
  · exact chunk_7
  · exact chunk_8
  · exact chunk_9
  · exact chunk_10
  · exact chunk_11
  · exact chunk_12
  · exact chunk_13
  · exact chunk_14
  · exact chunk_15
  · exact chunk_16
  · exact chunk_17
  · exact chunk_18
  · exact chunk_19
  · exact chunk_20
  · exact chunk_21
  · exact chunk_22
  · exact chunk_23
  · exact chunk_24
  · exact chunk_25
  · exact chunk_26
  · exact chunk_27
  · exact chunk_28
  · exact chunk_29
  · exact chunk_30
  · exact chunk_31
  · exact chunk_32
theorem table_right (n : ℕ) (v : ℤ) (h : known_edges[n]? = some v) : |((v * 10 ^ 16 : ℤ) : ℝ) / W - L ((2 * n + 1 : ℝ) / 200)| ≤ 3 / 10 ^ 16 := by
  have n800 : n < 801 := by rw [← table_length]; exact (List.getElem?_eq_some_iff.1 h).1
  have a := nearT_at _ _ (n % 25) v (chunks (n / 25) (by omega)) (by rw [List.getElem?_take_of_lt (Nat.mod_lt _ (by norm_num)), List.getElem?_drop, Nat.div_add_mod]; exact h)
  have c : ((25 * (n / 25) : ℕ) : ℤ) + (n % 25 : ℕ) = n := by exact_mod_cast Nat.div_add_mod n 25
  rw [c, ← edgeT_eq] at a
  have b := edge_near (2 * n + 1) 200 (by omega) (by norm_num) (by omega)
  have e : ((2 * (n : ℤ) + 1 : ℤ) : ℝ) / ((200 : ℤ) : ℝ) = (2 * n + 1 : ℝ) / 200 := by push_cast; rfl
  rw [e] at b
  have a1 : ((v * 10 ^ 16 - 10 ^ 17 : ℤ) : ℝ) ≤ edge_by_sums (2 * n + 1) 200 := by exact_mod_cast a.1
  have a2 : (edge_by_sums (2 * n + 1) 200 : ℝ) ≤ ((v * 10 ^ 16 + 10 ^ 17 : ℤ) : ℝ) := by exact_mod_cast a.2
  have hW := W_pos
  have w : (10 ^ 17 : ℝ) ≤ 1 / 10 ^ 16 * W := by unfold W; norm_num
  have f : |((v * 10 ^ 16 : ℤ) : ℝ) / W - (edge_by_sums (2 * n + 1) 200 : ℝ) / W| ≤ 1 / 10 ^ 16 := by
    rw [← sub_div, abs_div, abs_of_pos hW, div_le_iff₀ hW]; push_cast at *; rw [abs_le]; constructor <;> linarith
  rw [abs_le] at *; constructor <;> linarith [b.1, b.2, f.1, f.2]
end Spei
