import Envspec.Time

/-! # Daily runoff by the SCS curve number method

Rain and retentions are in millimetres. S1, S2 and S3 are the retentions for
dry, average and wet ground, chosen by the rain of the five days before. -/

namespace Envspec.Runoff

def antecedent : Window := .previous 5

def retention (P5 S1 S2 S3 : Rat) : Rat :=
  if P5 ≤ 35 then S1 else if P5 ≤ 105/2 then S2 else S3

def scs (P S : Rat) : Rat :=
  if P < S/5 then 0 else (P - S/5) * (P - S/5) / (P - S/5 + S)

/-- Runoff of day `d`, missing when the rain of that day or of any
    antecedent day is missing. -/
def daily (rain : Series) (S1 S2 S3 : Rat) (d : Int) : Reading := do
  return scs (← rain d) (retention (← windowTotal antecedent rain d) S1 S2 S3)

theorem daily_isSome (rain : Series) (S1 S2 S3 : Rat) (d : Int) :
    (daily rain S1 S2 S3 d).isSome ↔ ∀ x, d - 5 ≤ x → x ≤ d → (rain x).isSome := by
  have w := windowTotal_isSome antecedent rain d
  have e : (daily rain S1 S2 S3 d).isSome ↔
      (rain d).isSome ∧ (windowTotal antecedent rain d).isSome := by
    unfold daily
    cases rain d <;> cases windowTotal antecedent rain d <;> simp
  rw [e, w]
  simp only [antecedent, Window.previous]
  constructor
  · rintro ⟨a, b⟩ x h1 h2
    by_cases h : x = d
    · subst h; exact a
    · exact b x (by omega) (by omega)
  · intro h; exact ⟨h d (by omega) (by omega), fun x a b => h x (by omega) (by omega)⟩

/-- A date filter from four days before the end of day `d` up to that end
    selects day `d` and three earlier days. It is not the antecedent window. -/
theorem four_day_filter :
    Window.halfOpen (-3) 1 = .throughToday 4 ∧ Window.halfOpen (-3) 1 ≠ antecedent := by
  decide

/-! ## A loop with a running total -/

/-- The total after `n` steps that each drop the oldest day and add the next. -/
def running (r : Int → Rat) (start : Int) : Nat → Rat
  | 0 => sumFrom r (start - 5) 5
  | n+1 => running r start n - r (start + n - 5) + r (start + n)

theorem running_eq (r : Int → Rat) (start : Int) (n : Nat) :
    running r start n = sumFrom r (start + n - 5) 5 := by
  induction n with
  | zero => simp [running]
  | succ n ih =>
    have h := slide r (start + n - 5) 5
    have a : start + (n : Int) - 5 + ((5 : Nat) : Int) = start + n := by omega
    have b : start + (n : Int) - 5 + 1 = start + ((n+1 : Nat) : Int) - 5 := by omega
    rw [a, b] at h
    rw [running, ih, h]

/-- With exact numbers and no gaps, the loop computes the definition. -/
theorem loop_correct (r : Int → Rat) (start : Int) (n : Nat) (S1 S2 S3 : Rat) :
    daily (fun x => some (r x)) S1 S2 S3 (start + n) =
      some (scs (r (start + n)) (retention (running r start n) S1 S2 S3)) := by
  have l : antecedent.length = 5 := Window.length_previous 5
  have f : start + (n : Int) + antecedent.first = start + n - 5 := by
    simp only [antecedent, Window.previous]; omega
  unfold daily
  rw [windowTotal_present, l, f, running_eq]; rfl

end Envspec.Runoff

#print axioms Envspec.zeroFilled_le
#print axioms Envspec.Window.eq_of_same_days
#print axioms Envspec.slide
#print axioms Envspec.Runoff.daily_isSome
#print axioms Envspec.Runoff.loop_correct
