import Std

/- Daily runoff by the standard SCS-CN method, and models of the two CoRE
   Stack implementations at revision d5cdc25d. Depths are exact rationals in
   millimetres. S1, S2, S3 are the retentions for dry, average and wet
   antecedent conditions. The Earth Engine formula also takes m1, m2, m3,
   which it computes with a square root. Here they are arbitrary inputs. -/

/-! ## Definition -/

def retention (P5 S1 S2 S3 : Rat) : Rat :=
  if P5 ≤ 35 then S1 else if P5 ≤ 105/2 then S2 else S3

/-- Q = (P - Ia)² / (P - Ia + S) with Ia = 0.2 S, and none below Ia. -/
def scs (P S : Rat) : Rat :=
  if P < S/5 then 0 else (P - S/5) * (P - S/5) / (P - S/5 + S)

def spec (P P5 S1 S2 S3 : Rat) : Rat := scs P (retention P5 S1 S2 S3)

/-! ## Models of the implementations -/

def gpuQ (P S : Rat) : Rat := (P - S/5) * (P - S/5) / (P - S/5 + S)

def gpu (P P5 S1 S2 S3 : Rat) : Rat :=
  if S1/5 ≤ P ∧ (0 ≤ P5 ∧ P5 ≤ 35) ∧ 0 ≤ gpuQ P S1 then gpuQ P S1
  else if S2/5 ≤ P ∧ (35 < P5 ∧ P5 ≤ 105/2) ∧ 0 ≤ gpuQ P S2 then gpuQ P S2
  else if S3/5 ≤ P ∧ (0 ≤ P5 ∧ 105/2 < P5) ∧ 0 ≤ gpuQ P S3 then gpuQ P S3
  else 0

def geeQ (P S m : Rat) : Rat := (P - S/5) * (P - S/5 + m) / (P + S/5 + S + m)

def gee (P P5 S1 S2 S3 m1 m2 m3 : Rat) : Rat :=
  if S1/5 ≤ P ∧ 0 ≤ P5 ∧ P5 ≤ 35 ∧ 0 ≤ geeQ P S1 m1 then geeQ P S1 m1
  else if S2/5 ≤ P ∧ 0 ≤ P5 ∧ 35 < P5 ∧ 0 ≤ geeQ P S2 m2 then geeQ P S2 m2
  else if S3/5 ≤ P ∧ 0 ≤ P5 ∧ 105/2 < P5 ∧ 0 ≤ geeQ P S3 m3 then geeQ P S3 m3
  else 0

/-! ## Facts -/

theorem div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a / b := by
  rw [Rat.div_def]
  by_cases h : b = 0
  · subst h; simp
  · exact Rat.mul_nonneg ha (Rat.le_of_lt (Rat.inv_pos.mpr (by grind)))

theorem div_le_of {a b c : Rat} (hb : 0 < b) (h : a ≤ c * b) : a / b ≤ c := by
  rw [Rat.div_def]
  have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.inv_pos.mpr hb))
  rwa [Rat.mul_assoc, Rat.mul_inv_cancel _ (by grind), Rat.mul_one] at this

theorem gpuQ_nonneg {P S : Rat} (hS : 0 ≤ S) (h : S/5 ≤ P) : 0 ≤ gpuQ P S :=
  div_nonneg (Rat.mul_nonneg (by grind) (by grind)) (by grind)

/-- The GPU logic is the definition, for all nonnegative rain and retention. -/
theorem gpu_correct (P P5 S1 S2 S3 : Rat) (h5 : 0 ≤ P5)
    (h1 : 0 ≤ S1) (h2 : 0 ≤ S2) (h3 : 0 ≤ S3) :
    gpu P P5 S1 S2 S3 = spec P P5 S1 S2 S3 := by
  have q1 := @gpuQ_nonneg P S1 h1
  have q2 := @gpuQ_nonneg P S2 h2
  have q3 := @gpuQ_nonneg P S3 h3
  unfold gpu spec scs retention
  change _ = _
  by_cases a : P5 ≤ 35
  · by_cases p : S1/5 ≤ P
    · rw [if_pos ⟨p, ⟨h5, a⟩, q1 p⟩, if_pos a, if_neg (by grind)]; rfl
    · rw [if_neg (by grind), if_neg (by grind), if_neg (by grind), if_pos a, if_pos (by grind)]
  · by_cases b : P5 ≤ 105/2
    · by_cases p : S2/5 ≤ P
      · rw [if_neg (by grind), if_pos ⟨p, ⟨by grind, b⟩, q2 p⟩, if_neg a, if_pos b, if_neg (by grind)]; rfl
      · rw [if_neg (by grind), if_neg (by grind), if_neg (by grind), if_neg a, if_pos b, if_pos (by grind)]
    · by_cases p : S3/5 ≤ P
      · rw [if_neg (by grind), if_neg (by grind), if_pos ⟨p, ⟨h5, by grind⟩, q3 p⟩, if_neg a, if_neg b, if_neg (by grind)]; rfl
      · rw [if_neg (by grind), if_neg (by grind), if_neg (by grind), if_neg a, if_neg b, if_pos (by grind)]

/-- Runoff lies between zero and the rain. -/
theorem spec_bounds (P P5 S1 S2 S3 : Rat) (hP : 0 ≤ P)
    (h1 : 0 ≤ S1) (h2 : 0 ≤ S2) (h3 : 0 ≤ S3) :
    0 ≤ spec P P5 S1 S2 S3 ∧ spec P P5 S1 S2 S3 ≤ P := by
  have hS : 0 ≤ retention P5 S1 S2 S3 := by unfold retention; grind
  unfold spec
  generalize retention P5 S1 S2 S3 = S at hS
  unfold scs
  split
  · exact ⟨Rat.le_refl, hP⟩
  · rename_i h
    refine ⟨gpuQ_nonneg hS (by grind), ?_⟩
    by_cases z : P - S/5 + S = 0
    · rw [z, Rat.div_def]; simp [hP]
    · apply div_le_of (by grind)
      have a : 0 ≤ P * S := Rat.mul_nonneg hP hS
      have b : 0 ≤ (P - S/5) * (S/5) := Rat.mul_nonneg (by grind) (by grind)
      grind

/-- Above 52.5 mm of antecedent rain, Earth Engine keeps the average
    condition whenever the rain passes its threshold. S3 plays no part. -/
theorem gee_very_wet (P P5 S1 S2 S3 m1 m2 m3 : Rat) (wet : 105/2 < P5)
    (hS : 0 ≤ S2) (hm : 0 ≤ m2) (hP : S2/5 ≤ P) :
    gee P P5 S1 S2 S3 m1 m2 m3 = geeQ P S2 m2 := by
  have q : 0 ≤ geeQ P S2 m2 :=
    div_nonneg (Rat.mul_nonneg (by grind) (by grind)) (by grind)
  unfold gee
  rw [if_neg (by grind), if_pos ⟨hP, by grind, by grind, q⟩]

/-- With no antecedent rain the M term is zero and the Earth Engine value is
    strictly below the definition as soon as there is runoff. -/
theorem gee_dry_low (P S1 S2 S3 m2 m3 : Rat) (hS : 0 < S1) (hP : S1/5 < P) :
    gee P 0 S1 S2 S3 0 m2 m3 < spec P 0 S1 S2 S3 := by
  have q : 0 ≤ geeQ P S1 0 :=
    div_nonneg (Rat.mul_nonneg (by grind) (by grind)) (by grind)
  have r : retention 0 S1 S2 S3 = S1 := by unfold retention; grind
  have l : gee P 0 S1 S2 S3 0 m2 m3 = geeQ P S1 0 := by
    unfold gee; rw [if_pos ⟨by grind, by grind, by grind, q⟩]
  have s : spec P 0 S1 S2 S3 = gpuQ P S1 := by
    unfold spec; rw [r]; unfold scs; rw [if_neg (by grind)]; rfl
  rw [l, s]
  unfold geeQ gpuQ
  have n : 0 < (P - S1/5) * (P - S1/5) := Rat.mul_pos (by grind) (by grind)
  have d1 : 0 < P - S1/5 + S1 := by grind
  have d2 : 0 < P + S1/5 + S1 := by grind
  have e : P - S1/5 + 0 = P - S1/5 := by grind
  have e' : P + S1/5 + S1 + 0 = P + S1/5 + S1 := by grind
  rw [e, e']
  generalize (P - S1/5) * (P - S1/5) = N at *
  have i : N / (P + S1/5 + S1) * (P + S1/5 + S1) = N := Rat.div_mul_cancel (by grind)
  have j : N / (P - S1/5 + S1) * (P - S1/5 + S1) = N := Rat.div_mul_cancel (by grind)
  have pos : 0 < N / (P + S1/5 + S1) := by
    rw [Rat.div_def]; exact Rat.mul_pos n (Rat.inv_pos.mpr d2)
  apply Classical.byContradiction
  intro h
  have h' : N / (P - S1/5 + S1) ≤ N / (P + S1/5 + S1) := by grind
  have k := Rat.mul_le_mul_of_nonneg_right h' (Rat.le_of_lt d1)
  have l := Rat.mul_pos pos (show 0 < S1 * 2 / 5 by grind)
  grind

/-! ## Days

   Rain is a function from day number to depth. The definition says which days
   count as antecedent, so an implementation has to get the dates right too. -/

abbrev Rain := Int → Rat

/-- The five days before day d. -/
def before (r : Rain) (d : Int) : Rat := r (d-5) + r (d-4) + r (d-3) + r (d-2) + r (d-1)

def daily (r : Rain) (d : Int) (S1 S2 S3 : Rat) : Rat := spec (r d) (before r d) S1 S2 S3

/-- The Earth Engine window: day d and the three days before it. -/
def upToToday (r : Rain) (d : Int) : Rat := r (d-3) + r (d-2) + r (d-1) + r d

/-- The GPU loop keeps the last five days, oldest first, and their total. -/
def step (s : List Rat × Rat) (today : Rat) : List Rat × Rat :=
  match s with
  | (old :: rest, total) => (rest ++ [today], total - old + today)
  | ([], total) => ([today], total + today)

def queue (r : Rain) (start : Int) : Nat → List Rat × Rat
  | 0 => ([r (start-5), r (start-4), r (start-3), r (start-2), r (start-1)], before r start)
  | n+1 => step (queue r start n) (r (start + n))

theorem queue_eq (r : Rain) (start : Int) (n : Nat) :
    let d := start + n
    queue r start n = ([r (d-5), r (d-4), r (d-3), r (d-2), r (d-1)], before r d) := by
  induction n with
  | zero => simp [queue]
  | succ n ih =>
    have e5 : start + ((n+1 : Nat) : Int) - 5 = start + n - 4 := by omega
    have e4 : start + ((n+1 : Nat) : Int) - 4 = start + n - 3 := by omega
    have e3 : start + ((n+1 : Nat) : Int) - 3 = start + n - 2 := by omega
    have e2 : start + ((n+1 : Nat) : Int) - 2 = start + n - 1 := by omega
    have e1 : start + ((n+1 : Nat) : Int) - 1 = start + n := by omega
    simp only [] at ih ⊢
    simp only [queue, ih, step, before, e5, e4, e3, e2, e1, List.cons_append, List.nil_append]
    congr 1
    grind

/-- In exact arithmetic the GPU loop computes the definition on every day. -/
theorem gpu_daily (r : Rain) (start : Int) (n : Nat) (S1 S2 S3 : Rat)
    (hr : ∀ d, 0 ≤ r d) (h1 : 0 ≤ S1) (h2 : 0 ≤ S2) (h3 : 0 ≤ S3) :
    gpu (r (start+n)) (queue r start n).2 S1 S2 S3 = daily r (start+n) S1 S2 S3 := by
  have q := queue_eq r start n
  simp only [] at q
  rw [q]
  have a := hr (start+n-5); have b := hr (start+n-4); have c := hr (start+n-3)
  have d := hr (start+n-2); have e := hr (start+n-1)
  exact gpu_correct _ _ _ _ _ (by unfold before; grind) h1 h2 h3

/-- A total below zero gives no runoff, however heavy the rain. Exact totals
    are never negative. Totals updated in floating point can be. -/
theorem gpu_negative (P P5 S1 S2 S3 : Rat) (h : P5 < 0) : gpu P P5 S1 S2 S3 = 0 := by
  unfold gpu
  rw [if_neg (by grind), if_neg (by grind), if_neg (by grind)]

/-- The two windows agree exactly when today's rain equals that of days d-5
    and d-4 together. -/
theorem windows_agree (r : Rain) (d : Int) :
    upToToday r d = before r d ↔ r d = r (d-5) + r (d-4) := by
  unfold upToToday before; grind

/-- One storm on a dry record: dry by the definition, very wet by the window
    that includes the day. -/
def storm : Rain := fun d => if d = 0 then 100 else 0

theorem storm_classes (S1 S2 S3 : Rat) :
    retention (before storm 0) S1 S2 S3 = S1 ∧ retention (upToToday storm 0) S1 S2 S3 = S3 := by
  have a : before storm 0 = 0 := by decide +kernel
  have b : upToToday storm 0 = 100 := by decide +kernel
  rw [a, b]; unfold retention; constructor <;> grind

#print axioms gpu_correct
#print axioms spec_bounds
#print axioms gee_very_wet
#print axioms gee_dry_low
#print axioms gpu_daily
#print axioms gpu_negative
#print axioms windows_agree
#print axioms storm_classes

/-! ## Reference program

   Each input line holds P P5 S1 S2 S3 as n/d. Prints the definition as n/d. -/
def parseRat (s : String) : Option Rat := do
  let [n, d] := s.splitOn "/" | none
  let d ← d.toNat?
  if d == 0 then none else return ((← n.toInt?) : Rat) / (d : Rat)

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "usage: Runoff.lean FILE")
  for line in (← IO.FS.lines path) do
    let some [P, P5, S1, S2, S3] := (line.splitOn " ").mapM parseRat
      | throw (IO.userError "expected five fractions")
    let q := spec P P5 S1 S2 S3
    IO.println s!"{q.num}/{q.den}"
