/-! # Runs of consecutive days or weeks -/

namespace Envspec

/-- The list starts with `n` marked entries. -/
def StartsRun : Nat → List Bool → Prop
  | 0, _ => True
  | n+1, true :: xs => StartsRun n xs
  | _+1, _ => False

/-- `n` marked entries in a row start somewhere in the list. -/
def HasRun (n : Nat) : List Bool → Prop
  | [] => n = 0
  | x :: xs => StartsRun n (x :: xs) ∨ HasRun n xs

/-- The longest run, given `c` marked entries just before the list. -/
def longestFrom (c : Nat) : List Bool → Nat
  | [] => c
  | true :: xs => longestFrom (c+1) xs
  | false :: xs => max c (longestFrom 0 xs)

def longestRun (xs : List Bool) : Nat := longestFrom 0 xs

theorem startsRun_nil (n : Nat) : StartsRun n [] ↔ n = 0 := by cases n <;> simp [StartsRun]

theorem startsRun_marked (n c : Nat) (xs : List Bool) (h : ∀ m, StartsRun m xs ↔ m = 0) :
    StartsRun n (List.replicate c true ++ xs) ↔ n ≤ c := by
  induction c generalizing n with
  | zero => simp [h]
  | succ c ih => cases n <;> simp [List.replicate_succ, StartsRun, ih]

theorem hasRun_marked (n c : Nat) : HasRun n (List.replicate c true) ↔ n ≤ c := by
  induction c with
  | zero => simp [HasRun]
  | succ c ih =>
    have s := startsRun_marked n (c+1) [] (startsRun_nil ·)
    rw [List.append_nil, List.replicate_succ] at s
    rw [List.replicate_succ, HasRun, s, ih]; omega

theorem hasRun_break (n c : Nat) (xs : List Bool) :
    HasRun n (List.replicate c true ++ false :: xs) ↔ n ≤ c ∨ HasRun n xs := by
  have f : ∀ m, StartsRun m (false :: xs) ↔ m = 0 := by intro m; cases m <;> simp [StartsRun]
  induction c with
  | zero => simp [HasRun, f]
  | succ c ih =>
    have s := startsRun_marked n (c+1) (false :: xs) f
    rw [List.replicate_succ, List.cons_append] at s ⊢
    have u : HasRun n (true :: (List.replicate c true ++ false :: xs)) ↔
        StartsRun n (true :: (List.replicate c true ++ false :: xs)) ∨
          HasRun n (List.replicate c true ++ false :: xs) := Iff.rfl
    rw [u, s]
    constructor
    · rintro (h | h)
      · exact .inl h
      · rcases ih.mp h with h | h
        · exact .inl (by omega)
        · exact .inr h
    · rintro (h | h)
      · exact .inl h
      · exact .inr (ih.mpr (.inr h))

theorem hasRun_iff_from (n c : Nat) (xs : List Bool) :
    HasRun n (List.replicate c true ++ xs) ↔ n ≤ longestFrom c xs := by
  induction xs generalizing c with
  | nil => simpa [longestFrom] using hasRun_marked n c
  | cons x xs ih =>
    cases x with
    | true =>
      have e : List.replicate c true ++ true :: xs = List.replicate (c+1) true ++ xs := by
        rw [List.replicate_succ', List.append_assoc]; rfl
      rw [e, ih, longestFrom]
    | false =>
      have z := ih 0
      simp only [List.replicate_zero, List.nil_append] at z
      rw [hasRun_break, z, longestFrom]; omega

/-- The computed length is the longest run that occurs. -/
theorem hasRun_iff (n : Nat) (xs : List Bool) : HasRun n xs ↔ n ≤ longestRun xs := by
  have h := hasRun_iff_from n 0 xs
  rw [List.replicate_zero, List.nil_append] at h
  exact h

end Envspec
