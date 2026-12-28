import Sums

/-! The sorted list has the same places, in the order of their numbers. -/
set_option linter.all false
noncomputable section
namespace Shapes
open Vox

def pos (p : Place) : ℝ := p.above / p.below
def Fine (l : List Place) : Prop := ∀ p ∈ l, 0 < p.below
def InOrder (l : List Place) : Prop := l.Pairwise (fun p q => pos p ≤ pos q)

theorem before_iff {p q : Place} (hp : 0 < p.below) (hq : 0 < q.below) : before p q = true ↔ pos p ≤ pos q := by
  have h1 : (0 : ℝ) < p.below := by exact_mod_cast hp
  have h2 : (0 : ℝ) < q.below := by exact_mod_cast hq
  unfold before pos; rw [div_le_div_iff₀ h1 h2, decide_eq_true_iff]; exact_mod_cast Iff.rfl

theorem merged_perm : ∀ (n : ℕ) (a b : List Place), a.length + b.length ≤ n → (merged a b).Perm (a ++ b) := by
  intro n
  induction n with
  | zero => intro a b h; have h1 : a = [] := List.length_eq_zero_iff.1 (by omega)
            have h2 : b = [] := List.length_eq_zero_iff.1 (by omega)
            subst h1 h2; unfold merged; simp
  | succ n ih =>
    intro a b h
    unfold merged
    rcases a with _ | ⟨p, a⟩
    · simp
    rcases b with _ | ⟨q, b⟩
    · simp
    simp only [List.length_cons] at h
    by_cases hb : before p q = true
    · simp only [hb, if_true]; exact (ih a (q :: b) (by simp; omega)).cons p
    · simp only [hb]
      refine ((ih (p :: a) b (by simp; omega)).cons q).trans ?_
      exact List.perm_middle.symm

theorem merged_order : ∀ (n : ℕ) (a b : List Place), a.length + b.length ≤ n → Fine a → Fine b → InOrder a → InOrder b →
    InOrder (merged a b) := by
  intro n
  induction n with
  | zero => intro a b h _ _ ha hb; have h1 : a = [] := List.length_eq_zero_iff.1 (by omega)
            subst h1; unfold merged; simpa using hb
  | succ n ih =>
    intro a b h fa fb ha hb
    unfold merged
    rcases a with _ | ⟨p, a⟩
    · simpa using hb
    rcases b with _ | ⟨q, b⟩
    · simpa using ha
    simp only [List.length_cons] at h
    have hp := fa p (by simp)
    have hq := fb q (by simp)
    have fa' : Fine a := fun x hx => fa x (by simp [hx])
    have fb' : Fine b := fun x hx => fb x (by simp [hx])
    have ha' := List.pairwise_cons.1 ha
    have hb' := List.pairwise_cons.1 hb
    by_cases hc : before p q = true
    · simp only [hc, if_true]
      have hpq := (before_iff hp hq).1 hc
      refine List.pairwise_cons.2 ⟨fun x hx => ?_, ih a (q :: b) (by simp; omega) fa' fb ha'.2 hb⟩
      have := (merged_perm _ a (q :: b) le_rfl).mem_iff.1 hx
      rcases List.mem_append.1 this with h1 | h1
      · exact ha'.1 x h1
      · rcases List.mem_cons.1 h1 with rfl | h1
        · exact hpq
        · exact hpq.trans (hb'.1 x h1)
    · simp only [hc]
      have hpq : pos q ≤ pos p := le_of_not_ge (fun h => hc ((before_iff hp hq).2 h))
      refine List.pairwise_cons.2 ⟨fun x hx => ?_, ih (p :: a) b (by simp; omega) fa fb' ha hb'.2⟩
      have := (merged_perm _ (p :: a) b le_rfl).mem_iff.1 hx
      rcases List.mem_append.1 this with h1 | h1
      · rcases List.mem_cons.1 h1 with rfl | h1
        · exact hpq
        · exact hpq.trans (ha'.1 x h1)
      · exact hb'.1 x h1

/-- Every list of `ll` is in order. -/
def Each (ll : List (List Place)) : Prop := ∀ l ∈ ll, Fine l ∧ InOrder l

theorem merged_ok {a b : List Place} (ha : Fine a ∧ InOrder a) (hb : Fine b ∧ InOrder b) :
    Fine (merged a b) ∧ InOrder (merged a b) := by
  refine ⟨fun p hp => ?_, merged_order _ a b le_rfl ha.1 hb.1 ha.2 hb.2⟩
  rcases List.mem_append.1 ((merged_perm _ a b le_rfl).mem_iff.1 hp) with h | h
  · exact ha.1 p h
  · exact hb.1 p h

theorem by_two_lists : ∀ (ll : List (List Place)), Each ll → Each (merged_by_two ll) ∧ (merged_by_two ll).flatten.Perm ll.flatten
  | [], _ => by simp [merged_by_two, Each]
  | [a], h => by simpa [merged_by_two, Each] using h
  | a :: b :: rest, h => by
    obtain ⟨h1, h2⟩ := by_two_lists rest (fun f hf => h f (by simp [hf]))
    constructor
    · intro f hf; simp only [merged_by_two, List.mem_cons] at hf
      rcases hf with rfl | hf
      · exact merged_ok (h a (by simp)) (h b (by simp))
      · exact h1 f hf
    · simp only [merged_by_two, List.flatten_cons]
      rw [← List.append_assoc]
      exact (merged_perm _ a b le_rfl).append h2

theorem all_lists : ∀ (ll : List (List Place)), Each ll → (Fine (all_merged ll) ∧ InOrder (all_merged ll)) ∧ (all_merged ll).Perm ll.flatten
  | [], _ => by simp [all_merged, Fine, InOrder]
  | a :: rest, h => by
    obtain ⟨h1, h2⟩ := all_lists rest (fun f hf => h f (by simp [hf]))
    simp only [all_merged, List.flatten_cons]
    exact ⟨merged_ok (h a (by simp)) h1, (merged_perm _ _ _ le_rfl).trans (h2.append_left a)⟩

theorem in_lists : ∀ (n : ℕ) (r : ℤ) (ll : List (List Place)), r.toNat ≤ n → Each ll →
    (Fine (merged_in r ll) ∧ InOrder (merged_in r ll)) ∧ (merged_in r ll).Perm ll.flatten := by
  intro n
  induction n with
  | zero => intro r l hr h; unfold merged_in; have : ¬ 0 < r := by omega
            simpa [this] using all_lists l h
  | succ n ih =>
    intro r l hr h; unfold merged_in
    by_cases h0 : 0 < r
    · obtain ⟨h1, h2⟩ := by_two_lists l h
      obtain ⟨h3, h4⟩ := ih (r - 1) (merged_by_two l) (by omega) h1
      simp only [h0, decide_true, if_true]; exact ⟨h3, h4.trans h2⟩
    · simpa [h0] using all_lists l h

theorem single_ok : ∀ (l : List Place), Fine l → Each (single l) ∧ (single l).flatten = l
  | [], _ => by simp [single, Each]
  | p :: l, h => by
    obtain ⟨h1, h2⟩ := single_ok l (fun f hf => h f (by simp [hf]))
    constructor
    · intro f hf; simp only [single, List.mem_cons] at hf
      rcases hf with rfl | hf
      · exact ⟨fun x hx => h x (by simp at hx; simp [hx]), by simp [InOrder]⟩
      · exact h1 f hf
    · simp [single, h2]

theorem sorted_ok {l : List Place} (h : Fine l) : InOrder (sorted l) ∧ (sorted l).Perm l := by
  obtain ⟨h1, h2⟩ := single_ok l h
  obtain ⟨h3, h4⟩ := in_lists _ 24 (single l) le_rfl h1
  exact ⟨h3.2, by rw [h2] at h4; exact h4⟩

end Shapes
