import Envspec.Drought
import Envspec.Quotient

/-! # Weekly drought classes in whole numbers

The same definitions as `native/drought/drought_spec.ml`, which the compiler
checks the shipped code against. Here they are proved equal to the definitions
of `Envspec.Drought`, which use exact fractions and explicit missing values.

A series is a function of the week. The OCaml text reads an array, and gives -1
for a week outside it. The text of the two has to be kept equal by hand.

Rain is in micrometres, VCI and MAI in hundredths of a percent, SPI in
thousandths. -1 is a missing value, and -1,000,000 a missing SPI. -/

namespace Envspec.WeeklyDrought

/-! ## The definitions -/

def dry (rain normal : Int → Int) (w : Int) : Bool :=
  0 ≤ rain w && 0 ≤ normal w && 2 * rain w < normal w

def four (s : Int → Int) (w : Int) : Int :=
  if s w < 0 ∨ s (w+1) < 0 ∨ s (w+2) < 0 ∨ s (w+3) < 0 then -1
  else s w + s (w+1) + s (w+2) + s (w+3)

def scanty (rain normal : Int → Int) (w : Int) : Bool :=
  0 ≤ four rain w && 0 < four normal w && 5 * four rain w ≤ 2 * four normal w

def lowSpi (spi : Int → Int) (w : Int) : Bool := -1000000 < spi w && spi w < -1500

def trigger (rain normal spi : Int → Int) (w : Int) : Bool :=
  (dry rain normal w && dry rain normal (w+1) && dry rain normal (w+2) && dry rain normal (w+3))
    || scanty rain normal w || lowSpi spi w

def vciLevel (x : Int) : Nat := if x < 0 then 0 else if x < 4000 then 2 else if x < 6000 then 1 else 0
def maiLevel (x : Int) : Nat := if x < 0 then 0 else if x ≤ 5000 then 2 else if x ≤ 7500 then 1 else 0
def sownLevel (sown usual : Int) : Nat :=
  if sown < 0 ∨ usual ≤ 0 then 0
  else if 4 * sown ≤ 3 * usual then 2
  else if 20 * sown < 17 * usual then 1
  else 0

def atLeast (k a b c : Nat) : Nat :=
  (if k ≤ a then 1 else 0) + (if k ≤ b then 1 else 0) + (if k ≤ c then 1 else 0)

def classOf (t : Bool) (a b c : Nat) : Nat :=
  if t = false then 0
  else if 2 ≤ atLeast 2 a b c ∧ atLeast 1 a b c = 3 then 3
  else if 2 ≤ atLeast 1 a b c then 2
  else 1

structure Season where
  onset : Int
  rain : Int → Int
  normal : Int → Int
  spi : Int → Int
  vci : Int → Int
  mai : Int → Int
  sown : Int
  usual : Int

def window (x : Season) (w : Int) : Nat :=
  if x.onset < 0 then 0
  else classOf (x.onset ≤ w && trigger x.rain x.normal x.spi w)
    (vciLevel (x.vci w)) (maiLevel (x.mai w)) (sownLevel x.sown x.usual)

def inSeason (x : Season) (n w : Int) : Nat := if 0 ≤ w ∧ w ≤ n - 4 then window x w else 0

def label (x : Season) (n w : Int) : Nat :=
  max (max (max (inSeason x n (w-3)) (inSeason x n (w-2))) (inSeason x n (w-1))) (inSeason x n w)

def dryAfterOnset (x : Season) (w : Int) : Bool :=
  0 ≤ x.onset && x.onset ≤ w && dry x.rain x.normal w

/-- `k` weeks are left from week `w`, and `c` dry weeks come just before it. -/
def longest (x : Season) : Nat → Nat → Int → Nat
  | 0, c, _ => c
  | k+1, c, w => if dryAfterOnset x w then longest x k (c+1) (w+1) else max c (longest x k 0 (w+1))

def drySpell (x : Season) (n : Nat) : Nat :=
  if 4 ≤ longest x n 0 0 then longest x n 0 0 else 0

/-! ## What the numbers stand for -/

/-- The reading that a whole number stands for, with `u` units to one. -/
def reading (u : Rat) (x : Int) : Reading := if x < 0 then none else some (x / u)

def spiReading (x : Int) : Reading := if x ≤ -1000000 then none else some (x / 1000)

/-- Sown land in percent of the usual, missing without a usual area. -/
def percent (sown usual : Int) : Reading :=
  if sown < 0 ∨ usual ≤ 0 then none else some ((sown : Rat) / usual * 100)

def inputs (x : Season) : Drought.Inputs where
  onset := if x.onset < 0 then none else some x.onset
  rain := fun w => reading 1000 (x.rain w)
  normal := fun w => reading 1000 (x.normal w)
  spi := fun w => spiReading (x.spi w)
  vci := fun w => reading 100 (x.vci w)
  mai := fun w => reading 100 (x.mai w)
  sown := percent x.sown x.usual

/-! ## They agree -/

theorem lt_number (x c : Int) (q : Rat) (h : q = (c : Rat)) : (x : Rat) < q ↔ x < c := by
  rw [h]; exact Rat.intCast_lt_intCast

theorem le_number (x c : Int) (q : Rat) (h : q = (c : Rat)) : (x : Rat) ≤ q ↔ x ≤ c := by
  rw [h]; exact Rat.intCast_le_intCast

theorem fourWeeks_days (w : Int) : Drought.fourWeeks.days w = [w, w+1, w+2, w+3] := by
  simp [Drought.fourWeeks, Window.days, Window.length, List.range_succ]

theorem containing_days (w : Int) : Drought.containing.days w = [w-3, w-2, w-1, w] := by
  simp [Drought.containing, Window.days, Window.length, List.range_succ]
  omega

theorem dry_eq (rain normal : Int → Int) (w : Int) :
    dry rain normal w =
      Drought.dry (fun w => reading 1000 (rain w)) (fun w => reading 1000 (normal w)) w := by
  unfold dry Drought.dry reading
  dsimp only
  generalize rain w = r
  generalize normal w = n
  by_cases a : r < 0
  · have : ¬ (0 ≤ r) := by omega
    simp [a, this]
  by_cases b : n < 0
  · have : ¬ (0 ≤ n) := by omega
    simp [a, b, this]
  have p : 0 ≤ r := by omega
  have q : 0 ≤ n := by omega
  have key : (r : Rat) / 1000 < n / 1000 / 2 ↔ 2 * r < n := by
    constructor
    · intro h; have : (2 : Rat) * r < n := by grind
      exact_mod_cast this
    · intro h; have : (2 : Rat) * r < n := by exact_mod_cast h
      grind
  simp only [a, b, if_false, key, p, q, decide_true, Bool.true_and]

theorem total_four (s : Int → Int) (w : Int) :
    windowTotal Drought.fourWeeks (fun w => reading 1000 (s w)) w = reading 1000 (four s w) := by
  unfold windowTotal
  rw [fourWeeks_days]
  unfold four reading
  by_cases a : s w < 0 <;> by_cases b : s (w+1) < 0 <;> by_cases c : s (w+2) < 0 <;>
    by_cases d : s (w+3) < 0 <;> simp [total, a, b, c, d]
  exact ⟨by omega, by grind⟩

theorem scanty_eq (rain normal : Int → Int) (w : Int) :
    scanty rain normal w =
      (levelOr 0 [.upTo (-60)] (Drought.deviation (fun w => reading 1000 (rain w))
        (fun w => reading 1000 (normal w)) w) == 1) := by
  unfold scanty Drought.deviation
  rw [total_four, total_four]
  generalize four rain w = r
  generalize four normal w = n
  unfold reading
  by_cases a : r < 0
  · have : ¬ (0 ≤ r) := by omega
    simp [a, this, levelOr]
  by_cases b : n ≤ 0
  · by_cases c : n < 0
    · have : ¬ (0 < n) := by omega
      simp [a, c, this, levelOr]
    · have : n = 0 := by omega
      subst this
      have z : ((0 : Int) : Rat) / 1000 = 0 := by decide +kernel
      simp only [z]; simp [a, levelOr]
  have hn : (0 : Rat) < (n : Rat) / 1000 := by
    have : (0 : Rat) < (n : Rat) := by exact_mod_cast (by omega : 0 < n)
    grind
  have hb : ¬ n < 0 := by omega
  have key : ((r : Rat)/1000 - n/1000) / (n/1000) * 100 ≤ -60 ↔ 5 * r ≤ 2 * n := by
    have e : ((r : Rat)/1000 - n/1000) / (n/1000) * 100 ≤ -60 ↔
        ((r : Rat)/1000 - n/1000) / (n/1000) ≤ -60/100 := by grind
    rw [e, div_le_iff hn]
    constructor
    · intro h; have : (5 : Rat) * r ≤ 2 * n := by grind
      exact_mod_cast this
    · intro h; have : (5 : Rat) * r ≤ 2 * n := by exact_mod_cast h
      grind
  have p : 0 ≤ r := by omega
  have q : 0 < n := by omega
  simp only [a, hb, if_false, Option.bind_eq_bind, Option.bind_some, if_pos hn, levelOr, level,
    List.countP_cons, List.countP_nil, Cut.holds, Cut.upTo, if_true, decide_eq_true_eq, key, p, q,
    decide_true, Bool.true_and]
  by_cases h : 5 * r ≤ 2 * n <;> simp [h]

theorem lowSpi_eq (spi : Int → Int) (w : Int) :
    lowSpi spi w = (levelOr 0 [.under (-3/2)] (spiReading (spi w)) == 1) := by
  unfold lowSpi spiReading
  generalize spi w = x
  by_cases a : x ≤ -1000000
  · have p : decide (-1000000 < x) = false := decide_eq_false (by omega)
    rw [if_pos a, p]; rfl
  · have p : -1000000 < x := by omega
    have key : (x : Rat) / 1000 < -3/2 ↔ x < -1500 := by
      rw [← lt_number x (-1500) (-1500) (by decide +kernel)]; constructor <;> intro h <;> grind
    simp only [a, if_false, levelOr, level, List.countP_cons, List.countP_nil, Cut.holds, Cut.under,
      Bool.false_eq_true, decide_eq_true_eq, key, p, decide_true, Bool.true_and]
    by_cases h : x < -1500 <;> simp [h]

theorem trigger_eq (rain normal spi : Int → Int) (w : Int) :
    trigger rain normal spi w =
      Drought.trigger (fun w => reading 1000 (rain w)) (fun w => reading 1000 (normal w))
        (fun w => spiReading (spi w)) w := by
  unfold trigger Drought.trigger
  rw [fourWeeks_days, scanty_eq, lowSpi_eq]
  simp only [dry_eq, List.all_cons, List.all_nil, Bool.and_true, Bool.and_assoc]

theorem vci_eq (x : Int) : vciLevel x = levelOr 0 Drought.vciCuts (reading 100 x) := by
  unfold vciLevel reading
  by_cases a : x < 0
  · simp [a, levelOr]
  · have k1 : (x : Rat) / 100 < 40 ↔ x < 4000 := by
      rw [← lt_number x 4000 4000 (by decide +kernel)]; constructor <;> intro h <;> grind
    have k2 : (x : Rat) / 100 < 60 ↔ x < 6000 := by
      rw [← lt_number x 6000 6000 (by decide +kernel)]; constructor <;> intro h <;> grind
    simp only [a, if_false, levelOr, level, Drought.vciCuts, List.countP_cons, List.countP_nil,
      Cut.holds, Cut.under, Bool.false_eq_true, decide_eq_true_eq, k1, k2]
    repeat' split
    all_goals omega

theorem mai_eq (x : Int) : maiLevel x = levelOr 0 Drought.maiCuts (reading 100 x) := by
  unfold maiLevel reading
  by_cases a : x < 0
  · simp [a, levelOr]
  · have k1 : (x : Rat) / 100 ≤ 50 ↔ x ≤ 5000 := by
      rw [← le_number x 5000 5000 (by decide +kernel)]; constructor <;> intro h <;> grind
    have k2 : (x : Rat) / 100 ≤ 75 ↔ x ≤ 7500 := by
      rw [← le_number x 7500 7500 (by decide +kernel)]; constructor <;> intro h <;> grind
    simp only [a, if_false, levelOr, level, Drought.maiCuts, List.countP_cons, List.countP_nil,
      Cut.holds, Cut.upTo, if_true, decide_eq_true_eq, k1, k2]
    repeat' split
    all_goals omega

theorem sown_eq (s u : Int) : sownLevel s u = levelOr 0 Drought.sownCuts (percent s u) := by
  unfold sownLevel percent
  by_cases a : s < 0 ∨ u ≤ 0
  · simp [a, levelOr]
  · have hu : (0 : Rat) < u := by exact_mod_cast (by omega : 0 < u)
    have k1 : (s : Rat) / u * 100 ≤ 75 ↔ 4 * s ≤ 3 * u := by
      have e : (s : Rat) / u * 100 ≤ 75 ↔ (s : Rat) / u ≤ 75/100 := by grind
      rw [e, div_le_iff hu]
      constructor
      · intro h; have : (4 : Rat) * s ≤ 3 * u := by grind
        exact_mod_cast this
      · intro h; have : (4 : Rat) * s ≤ 3 * u := by exact_mod_cast h
        grind
    have k2 : (s : Rat) / u * 100 < 85 ↔ 20 * s < 17 * u := by
      have e : (s : Rat) / u * 100 < 85 ↔ (s : Rat) / u < 85/100 := by grind
      rw [e, Rat.div_lt_iff hu]
      constructor
      · intro h; have : (20 : Rat) * s < 17 * u := by grind
        exact_mod_cast this
      · intro h; have : (20 : Rat) * s < 17 * u := by exact_mod_cast h
        grind
    simp only [a, if_false, levelOr, level, Drought.sownCuts, List.countP_cons, List.countP_nil,
      Cut.holds, Cut.upTo, Cut.under, if_true, Bool.false_eq_true, decide_eq_true_eq, k1, k2]
    repeat' split
    all_goals omega

theorem class_eq (t : Bool) (a b c : Nat) : classOf t a b c = Drought.classOf t a b c := by
  unfold classOf atLeast Drought.classOf
  simp only [Drought.countP3]
  cases t <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, if_true, if_false,
    Bool.true_eq_false]
  by_cases a1 : 1 ≤ a <;> by_cases a2 : 2 ≤ a <;> by_cases b1 : 1 ≤ b <;> by_cases b2 : 2 ≤ b <;>
    by_cases c1 : 1 ≤ c <;> by_cases c2 : 2 ≤ c <;> simp [a1, a2, b1, b2, c1, c2]

/-- The class of a window is the one that the definition gives. -/
theorem window_eq (x : Season) (w : Int) : window x w = Drought.windowClass (inputs x) w := by
  unfold window Drought.windowClass inputs
  by_cases h : x.onset < 0
  · simp [h]
  · simp only [h, if_false, class_eq, trigger_eq, vci_eq, mai_eq, sown_eq]

/-- So is the class of every week. -/
theorem label_eq (x : Season) (n w : Int) : label x n w = Drought.label (inputs x) 0 (n-4) w := by
  unfold label Drought.label inSeason
  rw [containing_days]
  simp only [window_eq, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, Nat.zero_max]

/-! ## The dry spell -/

/-- `k` weeks from week `w` on. -/
def weeksFrom : Nat → Int → List Int
  | 0, _ => []
  | k+1, w => w :: weeksFrom k (w+1)

theorem mem_weeksFrom (k : Nat) (w x : Int) : x ∈ weeksFrom k w ↔ w ≤ x ∧ x < w + k := by
  induction k generalizing w with
  | zero => simp [weeksFrom]
  | succ k ih => simp only [weeksFrom, List.mem_cons, ih]; omega

theorem longest_eq (x : Season) (k c : Nat) (w : Int) :
    longest x k c w = longestFrom c ((weeksFrom k w).map (dryAfterOnset x)) := by
  induction k generalizing c w with
  | zero => rfl
  | succ k ih =>
    simp only [longest, weeksFrom, List.map_cons]
    cases dryAfterOnset x w <;> simp [longestFrom, ih]

/-- The longest dry spell is the one of the definition. -/
theorem drySpell_eq (x : Season) (n : Nat) :
    drySpell x n = Drought.longestDrySpell (inputs x) (weeksFrom n 0) := by
  unfold drySpell Drought.longestDrySpell
  rw [longest_eq]
  by_cases h : x.onset < 0
  · have e : ∀ ws : List Int, longestFrom 0 (ws.map (dryAfterOnset x)) = 0 := by
      intro ws
      induction ws with
      | nil => rfl
      | cons a ws ih =>
        have : dryAfterOnset x a = false := by
          have : ¬ (0 ≤ x.onset) := by omega
          simp [dryAfterOnset, this]
        simp [this, longestFrom, ih]
    simp [inputs, h, e]
  · have p : 0 ≤ x.onset := by omega
    have e : dryAfterOnset x = fun w => decide (x.onset ≤ w) &&
        Drought.dry (fun w => reading 1000 (x.rain w)) (fun w => reading 1000 (x.normal w)) w := by
      funext w; simp [dryAfterOnset, p, dry_eq]
    simp only [inputs, h, if_false, longestRun, e]

end Envspec.WeeklyDrought

#print axioms Envspec.WeeklyDrought.window_eq
#print axioms Envspec.WeeklyDrought.label_eq
#print axioms Envspec.WeeklyDrought.drySpell_eq
