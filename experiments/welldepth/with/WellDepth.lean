import Envspec

/-! # Change in well depth of a watershed

Water stored or lost over a year (`deltaG`, millimetres over the watershed)
moves the water level in wells by `deltaG / (yield * 1000)` metres. The yield
is the average over the ground whose area and yield are both known, weighted
by area. Ground that is unmapped or has no known yield is left out, which is
the same as giving it the average of the rest (`meanYield_fill`). -/

namespace WellDepth
open Envspec

/-- An aquifer inside the watershed. The yield is a fraction of the volume. -/
structure Piece where
  area : Reading
  yield : Reading

structure Watershed where
  area : Reading
  /-- Millimetres of water over the whole watershed, negative for a loss. -/
  deltaG : Reading
  pieces : List Piece

/-! ## Definitions -/

/-- The piece as an area with a yield, when both are known. -/
def Piece.known (p : Piece) : Option (Pixel Rat) :=
  match p.area, p.yield with
  | some a, some y => some ⟨a, y⟩
  | _, _ => none

def known (ps : List Piece) : List (Pixel Rat) := ps.filterMap Piece.known

def allArea (z : List (Pixel Rat)) : Rat := areaOf (fun _ => true) z

/-- Area times value, added up. -/
def weighted : List (Pixel Rat) → Rat
  | [] => 0
  | x :: xs => x.area * x.value + weighted xs

/-- The yield averaged by area over the known ground. Missing when there is none. -/
def meanYield (ps : List Piece) : Option Rat :=
  share (weighted (known ps)) (allArea (known ps))

/-- Metres of well level for `deltaG` millimetres of water. Missing for yield zero. -/
def wellChange (deltaG yield : Rat) : Option Rat := share deltaG (yield * 1000)

/-- What is known about the piece is possible: no negative area, and a yield
    between 0 and 1. -/
def Piece.Possible (p : Piece) : Prop :=
  (∀ a ∈ p.area, 0 ≤ a) ∧ (∀ y ∈ p.yield, 0 ≤ y ∧ y ≤ 1)

instance (p : Piece) : Decidable p.Possible := by unfold Piece.Possible; infer_instance

/-- What is known about the watershed is possible. -/
def Watershed.Possible (w : Watershed) : Prop :=
  (∀ a ∈ w.area, 0 < a) ∧ ∀ p ∈ w.pieces, p.Possible

instance (w : Watershed) : Decidable w.Possible := by unfold Watershed.Possible; infer_instance

/-- The change in well depth in metres. Missing when `deltaG` is, when no ground
    has a known yield, when the average yield is zero, or for impossible data. -/
def change (w : Watershed) : Option Rat :=
  if w.Possible then do wellChange (← w.deltaG) (← meanYield w.pieces) else none

/-! ## General facts -/

theorem share_eq_some (part whole q : Rat) :
    share part whole = some q ↔ whole ≠ 0 ∧ whole * q = part := by
  constructor
  · intro h
    exact ⟨by intro h0; simp [share, h0] at h, share_mul _ _ _ h⟩
  · rintro ⟨h0, rfl⟩
    simp only [share, h0, if_false, Option.some.injEq]
    rw [Rat.mul_comm, Rat.mul_div_cancel h0]

theorem share_isSome (part : Rat) {whole : Rat} (h : whole ≠ 0) : ∃ q, share part whole = some q :=
  ⟨part / whole, by simp [share, h]⟩

theorem allArea_cons (x : Pixel Rat) (xs) : allArea (x :: xs) = x.area + allArea xs := by
  simp [allArea, areaOf]

theorem allArea_nonneg (z : List (Pixel Rat)) (h : Valid z) : 0 ≤ allArea z := areaOf_nonneg _ z h

theorem allArea_perm {y z : List (Pixel Rat)} (h : y.Perm z) : allArea y = allArea z := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [allArea_cons, ih]
  | swap => simp only [allArea_cons]; grind
  | trans _ _ h1 h2 => exact h1.trans h2

theorem weighted_perm {y z : List (Pixel Rat)} (h : y.Perm z) : weighted y = weighted z := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [weighted, ih]
  | swap => simp only [weighted]; grind
  | trans _ _ h1 h2 => exact h1.trans h2

/-- A weighted sum is at least the area times any lower bound of the values. -/
theorem le_weighted (lo : Rat) (z : List (Pixel Rat)) (hv : Valid z)
    (h : ∀ x ∈ z, lo ≤ x.value) : allArea z * lo ≤ weighted z := by
  induction z with
  | nil => simp [allArea, areaOf, weighted]
  | cons x xs ih =>
    have := ih (fun y hy => hv y (by simp [hy])) (fun y hy => h y (by simp [hy]))
    have := Rat.mul_le_mul_of_nonneg_left (h x (by simp)) (hv x (by simp))
    simp only [allArea_cons, weighted]; grind

theorem weighted_le (hi : Rat) (z : List (Pixel Rat)) (hv : Valid z)
    (h : ∀ x ∈ z, x.value ≤ hi) : weighted z ≤ allArea z * hi := by
  induction z with
  | nil => simp [allArea, areaOf, weighted]
  | cons x xs ih =>
    have := ih (fun y hy => hv y (by simp [hy])) (fun y hy => h y (by simp [hy]))
    have := Rat.mul_le_mul_of_nonneg_left (h x (by simp)) (hv x (by simp))
    simp only [allArea_cons, weighted]; grind

theorem known_cons (p : Piece) (ps) : known (p :: ps) = p.known.toList ++ known ps := by
  cases h : p.known <;> simp [known, h]

theorem mem_known {ps : List Piece} {x : Pixel Rat} (h : x ∈ known ps) :
    ∃ p ∈ ps, p.area = some x.area ∧ p.yield = some x.value := by
  obtain ⟨p, hp, hx⟩ := List.mem_filterMap.mp h
  refine ⟨p, hp, ?_⟩
  unfold Piece.known at hx
  split at hx <;> simp_all
  subst hx; simp

theorem valid_known {ps : List Piece} (h : ∀ p ∈ ps, p.Possible) : Valid (known ps) := by
  intro x hx
  obtain ⟨p, hp, ha, _⟩ := mem_known hx
  exact (h p hp).1 _ ha

/-! ## The average yield -/

/-- The average lies between any bounds of the known yields. -/
theorem meanYield_bounds (ps : List Piece) (lo hi y : Rat) (hp : ∀ p ∈ ps, p.Possible)
    (hb : ∀ p ∈ ps, ∀ v ∈ p.yield, lo ≤ v ∧ v ≤ hi) (h : meanYield ps = some y) :
    lo ≤ y ∧ y ≤ hi := by
  obtain ⟨h0, hm⟩ := (share_eq_some _ _ _).mp h
  have hv := valid_known hp
  have hb' : ∀ x ∈ known ps, lo ≤ x.value ∧ x.value ≤ hi := by
    intro x hx
    obtain ⟨p, hp, _, hy⟩ := mem_known hx
    exact hb p hp _ hy
  have h1 := le_weighted lo _ hv fun x hx => (hb' x hx).1
  have h2 := weighted_le hi _ hv fun x hx => (hb' x hx).2
  have hpos : 0 < allArea (known ps) := by have := allArea_nonneg _ hv; grind
  rw [← hm] at h1 h2
  exact ⟨Rat.le_of_mul_le_mul_left h1 hpos, Rat.le_of_mul_le_mul_left h2 hpos⟩

/-- When every known yield is the same, that is the average. -/
theorem meanYield_uniform (ps : List Piece) (v y : Rat) (hp : ∀ p ∈ ps, p.Possible)
    (hb : ∀ p ∈ ps, ∀ u ∈ p.yield, u = v) (h : meanYield ps = some y) : y = v := by
  have := meanYield_bounds ps v v y hp (fun p hm u hu => by have := hb p hm u hu; grind) h
  grind

/-- A piece without a known area and yield has no effect. -/
theorem meanYield_unknown (p : Piece) (ps) (h : p.known = none) :
    meanYield (p :: ps) = meanYield ps := by simp [meanYield, known_cons, h]

/-- The order of the pieces has no effect. -/
theorem meanYield_perm {ps qs : List Piece} (h : ps.Perm qs) : meanYield ps = meanYield qs := by
  have hk : (known ps).Perm (known qs) := h.filterMap _
  simp only [meanYield, weighted_perm hk, allArea_perm hk]

/-- Drawing one aquifer as two pieces has no effect. -/
theorem meanYield_split (a b : Rat) (y : Reading) (ps) :
    meanYield (⟨some (a + b), y⟩ :: ps) = meanYield (⟨some a, y⟩ :: ⟨some b, y⟩ :: ps) := by
  cases y with
  | none => simp [meanYield, known_cons, Piece.known]
  | some y =>
    simp only [meanYield, known_cons, Piece.known, Option.toList_some, List.singleton_append,
      weighted, allArea_cons]
    congr 1 <;> grind

/-- Gives a piece the yield `y` if it has none. -/
def Piece.fill (y : Rat) (p : Piece) : Piece := ⟨p.area, some (p.yield.getD y)⟩

/-- Leaving out the ground with no known yield is the same as giving it the
    average of the rest. -/
theorem meanYield_fill (ps : List Piece) (y : Rat) (hp : ∀ p ∈ ps, p.Possible)
    (h : meanYield ps = some y) : meanYield (ps.map (Piece.fill y)) = some y := by
  obtain ⟨h0, hm⟩ := (share_eq_some _ _ _).mp h
  have hpos : 0 < allArea (known ps) := by have := allArea_nonneg _ (valid_known hp); grind
  have key : ∀ qs : List Piece, (∀ p ∈ qs, p.Possible) →
      allArea (known qs) ≤ allArea (known (qs.map (Piece.fill y))) ∧
      weighted (known (qs.map (Piece.fill y))) - weighted (known qs) =
        (allArea (known (qs.map (Piece.fill y))) - allArea (known qs)) * y := by
    intro qs hq
    induction qs with
    | nil => simp [known, allArea, areaOf, weighted]; grind
    | cons q qs ih =>
      have ih := ih fun p hp => hq p (by simp [hp])
      have ha := (hq q (by simp)).1
      obtain ⟨a, v⟩ := q
      cases a <;> cases v <;>
        simp_all [known_cons, Piece.known, Piece.fill, weighted, allArea_cons] <;> grind
  have := key ps hp
  exact (share_eq_some _ _ _).mpr ⟨by grind, by grind⟩

/-- Dividing by an area larger than the known ground, such as that of the whole
    watershed, gives a yield that is never higher. It treats the rest as rock
    that holds no water, and so exaggerates the change in wells. -/
theorem yield_over_larger_area_le (ps : List Piece) (whole y y' : Rat)
    (hp : ∀ p ∈ ps, p.Possible) (hw : allArea (known ps) ≤ whole)
    (h : meanYield ps = some y) (h' : share (weighted (known ps)) whole = some y') : y' ≤ y := by
  obtain ⟨h0, hm⟩ := (share_eq_some _ _ _).mp h
  obtain ⟨_, hm'⟩ := (share_eq_some _ _ _).mp h'
  have hpos : 0 < allArea (known ps) := by have := allArea_nonneg _ (valid_known hp); grind
  have hy := (meanYield_bounds ps 0 1 y hp (fun p hm v hv => (hp p hm).2 v hv) h).1
  have := Rat.mul_le_mul_of_nonneg_right hw hy
  exact Rat.le_of_mul_le_mul_left (c := whole) (by grind) (by grind)

/-! ## The change for a given yield -/

theorem wellChange_eq_some (d y c : Rat) :
    wellChange d y = some c ↔ y ≠ 0 ∧ y * 1000 * c = d := by
  rw [wellChange, share_eq_some]; grind

/-- For the same loss, less porous rock has the deeper fall in wells. -/
theorem wellChange_loss (d y y' c c' : Rat) (hy : 0 < y) (hyy : y ≤ y') (hd : d ≤ 0)
    (h : wellChange d y = some c) (h' : wellChange d y' = some c') : c ≤ c' := by
  obtain ⟨_, hc⟩ := (wellChange_eq_some _ _ _).mp h
  obtain ⟨_, hc'⟩ := (wellChange_eq_some _ _ _).mp h'
  refine Rat.not_lt.mp fun hn => ?_
  have h1 := Rat.mul_lt_mul_of_pos_left hn hy
  have h2 : c' < 0 ∨ 0 ≤ c' := by grind
  rcases h2 with h2 | h2
  · have := Rat.mul_le_mul_of_nonneg_right hyy (c := -c') (by grind); grind
  · have := Rat.mul_nonneg (Rat.le_of_lt hy) h2; grind

/-- For the same gain, less porous rock has the larger rise in wells. -/
theorem wellChange_gain (d y y' c c' : Rat) (hy : 0 < y) (hyy : y ≤ y') (hd : 0 ≤ d)
    (h : wellChange d y = some c) (h' : wellChange d y' = some c') : c' ≤ c := by
  rw [wellChange_eq_some] at h h'
  have := wellChange_loss (-d) y y' (-c) (-c') hy hyy (by grind)
    ((wellChange_eq_some _ _ _).mpr (by grind)) ((wellChange_eq_some _ _ _).mpr (by grind))
  grind

/-! ## The change for a watershed -/

/-- The program's answer, stated without division: `y` spreads the pore space
    of the known ground evenly, and `c` metres of rock with that yield hold
    `d` millimetres of water. -/
theorem change_eq_some (w : Watershed) (c : Rat) :
    change w = some c ↔ w.Possible ∧ ∃ d y, w.deltaG = some d ∧ 0 < y ∧
      0 < allArea (known w.pieces) ∧
      allArea (known w.pieces) * y = weighted (known w.pieces) ∧ y * 1000 * c = d := by
  unfold change
  by_cases hp : w.Possible
  · have ha := allArea_nonneg _ (valid_known hp.2)
    simp only [hp, if_true, true_and]
    constructor
    · intro h
      simp only [bind, Option.bind_eq_some_iff] at h
      obtain ⟨d, hd, y, hy, hc⟩ := h
      have hb := (meanYield_bounds _ 0 1 y hp.2 (fun p hm v hv => (hp.2 p hm).2 v hv) hy).1
      obtain ⟨h0, hm⟩ := (share_eq_some _ _ _).mp hy
      obtain ⟨hy0, hc⟩ := (wellChange_eq_some _ _ _).mp hc
      exact ⟨d, y, hd, by grind, by grind, hm, hc⟩
    · rintro ⟨d, y, hd, hy, h0, hm, hc⟩
      simp only [bind, Option.bind_eq_some_iff]
      exact ⟨d, hd, y, (share_eq_some _ _ _).mpr ⟨by grind, hm⟩,
        (wellChange_eq_some _ _ _).mpr ⟨by grind, hc⟩⟩
  · simp [hp]

/-- There is an answer exactly when the data are possible, `deltaG` is known, and
    some piece has a known positive area and a known positive yield. -/
theorem change_isSome (w : Watershed) : (change w).isSome ↔
    w.Possible ∧ w.deltaG.isSome ∧ ∃ p ∈ w.pieces, ∃ a ∈ p.area, ∃ y ∈ p.yield, 0 < a ∧ 0 < y := by
  have pos : ∀ z : List (Pixel Rat), Valid z → (∀ x ∈ z, 0 ≤ x.value) →
      0 ≤ weighted z ∧ (0 < weighted z ↔ ∃ x ∈ z, 0 < x.area ∧ 0 < x.value) := by
    intro z hv hn
    induction z with
    | nil => simp [weighted]
    | cons x xs ih =>
      have ih := ih (fun y hy => hv y (by simp [hy])) (fun y hy => hn y (by simp [hy]))
      have hx := hv x (by simp)
      have hy := hn x (by simp)
      have hxy := Rat.mul_nonneg hx hy
      simp only [weighted, List.mem_cons, exists_eq_or_imp, ← ih.2]
      refine ⟨by grind, ?_⟩
      by_cases h : 0 < x.area ∧ 0 < x.value
      · have := Rat.mul_pos h.1 h.2; grind
      · have : x.area = 0 ∨ x.value = 0 := by grind
        have : x.area * x.value = 0 := by rcases this with h | h <;> simp [h]
        grind
  by_cases hp : w.Possible
  · have hv := valid_known hp.2
    have hn : ∀ x ∈ known w.pieces, 0 ≤ x.value := by
      intro x hx
      obtain ⟨p, hm, _, hy⟩ := mem_known hx
      exact ((hp.2 p hm).2 _ hy).1
    have hw := (pos _ hv hn).2
    have hex : (∃ x ∈ known w.pieces, 0 < x.area ∧ 0 < x.value) ↔
        ∃ p ∈ w.pieces, ∃ a ∈ p.area, ∃ y ∈ p.yield, 0 < a ∧ 0 < y := by
      constructor
      · rintro ⟨x, hx, h⟩
        obtain ⟨p, hm, ha, hy⟩ := mem_known hx
        exact ⟨p, hm, _, ha, _, hy, h⟩
      · rintro ⟨p, hm, a, ha, y, hy, h⟩
        refine ⟨⟨a, y⟩, List.mem_filterMap.mpr ⟨p, hm, ?_⟩, h⟩
        simp only [Option.mem_def] at ha hy
        simp [Piece.known, ha, hy]
    rw [← hex, ← hw]
    simp only [hp, true_and, Option.isSome_iff_exists]
    constructor
    · rintro ⟨c, h⟩
      obtain ⟨_, d, y, hd, hy, h0, hm, _⟩ := (change_eq_some _ _).mp h
      exact ⟨⟨d, hd⟩, hm ▸ Rat.mul_pos h0 hy⟩
    · rintro ⟨⟨d, hd⟩, hpos⟩
      have hle := weighted_le 1 _ hv (by
        intro x hx
        obtain ⟨p, hm, _, hy⟩ := mem_known hx
        exact ((hp.2 p hm).2 _ hy).2)
      have ha : 0 < allArea (known w.pieces) := by grind
      obtain ⟨y, hy⟩ := share_isSome (weighted (known w.pieces)) (by grind : allArea (known w.pieces) ≠ 0)
      have hm := share_mul _ _ _ hy
      have hy0 : 0 < y := Rat.not_le.mp fun hn => by
        have := Rat.mul_le_mul_of_nonneg_left hn (Rat.le_of_lt ha); grind
      obtain ⟨c, hc⟩ := share_isSome d (by grind : y * 1000 ≠ 0)
      exact ⟨c, (change_eq_some _ _).mpr ⟨hp, d, y, hd, hy0, ha, hm, share_mul _ _ _ hc⟩⟩
  · have : ¬ (change w).isSome := by simp [change, hp]
    simp [hp, this]

/-- The water that the known ground gives up or takes in when wells move by `c`
    metres is `deltaG` over that ground. -/
theorem change_balance (w : Watershed) (c : Rat) (h : change w = some c) :
    ∃ d, w.deltaG = some d ∧
      weighted (known w.pieces) * c = allArea (known w.pieces) * (d / 1000) := by
  obtain ⟨_, d, y, hd, _, _, hm, hc⟩ := (change_eq_some _ _).mp h
  exact ⟨d, hd, by grind⟩

/-- Wells fall for a loss, rise for a gain, and stay for no change. -/
theorem change_sign (w : Watershed) (d c : Rat) (hd : w.deltaG = some d) (h : change w = some c) :
    (c < 0 ↔ d < 0) ∧ (0 < c ↔ 0 < d) ∧ (c = 0 ↔ d = 0) := by
  obtain ⟨_, d', y, hd', hy, _, _, hc⟩ := (change_eq_some _ _).mp h
  have hn : c < 0 → d < 0 := fun h => by have := Rat.mul_lt_mul_of_pos_left h hy; grind
  have hp : 0 < c → 0 < d := fun h => by have := Rat.mul_pos hy h; grind
  have hz : c = 0 → d = 0 := by grind
  grind

/-- The level in wells moves at least as far as the water spread over the
    watershed would. -/
theorem change_at_least (w : Watershed) (d c : Rat) (hd : w.deltaG = some d)
    (h : change w = some c) : (d ≤ 0 → c ≤ d / 1000) ∧ (0 ≤ d → d / 1000 ≤ c) := by
  have hs := change_sign w d c hd h
  obtain ⟨hp, d', y, hd', hy, h0, hm, hc⟩ := (change_eq_some _ _).mp h
  have hy1 := (meanYield_bounds _ 0 1 y hp.2 (fun p hm v hv => (hp.2 p hm).2 v hv)
    ((share_eq_some _ _ _).mpr ⟨by grind, hm⟩)).2
  constructor
  · intro hd0
    have := Rat.mul_le_mul_of_nonneg_right hy1 (c := -c) (by grind); grind
  · intro hd0
    have := Rat.mul_le_mul_of_nonneg_right hy1 (c := c) (by grind); grind

/-- The changes of two years add up to the change for their total. -/
theorem change_add (w : Watershed) (d e c b : Rat)
    (hc : change { w with deltaG := some d } = some c)
    (hb : change { w with deltaG := some e } = some b) :
    change { w with deltaG := some (d + e) } = some (c + b) := by
  rw [change_eq_some] at *
  obtain ⟨hp, d', y, hd, hy, h0, hm, hc⟩ := hc
  obtain ⟨_, e', y', he, _, _, hm', hb⟩ := hb
  have : y' = y := by
    have h : allArea (known w.pieces) * y' = allArea (known w.pieces) * y := hm'.trans hm.symm
    exact Rat.le_antisymm (Rat.le_of_mul_le_mul_left (by grind) h0)
      (Rat.le_of_mul_le_mul_left (by grind) h0)
  exact ⟨hp, d + e, y, rfl, hy, h0, hm, by grind⟩

/-- A larger `deltaG` never gives a lower change. -/
theorem change_mono (w : Watershed) (d e c b : Rat) (hde : d ≤ e)
    (hc : change { w with deltaG := some d } = some c)
    (hb : change { w with deltaG := some e } = some b) : c ≤ b := by
  have hn : change { w with deltaG := some (-d) } = some (-c) := by
    rw [change_eq_some] at *
    obtain ⟨hp, d', y, hd, hy, h0, hm, hc⟩ := hc
    exact ⟨hp, -d, y, rfl, hy, h0, hm, by grind⟩
  have := (change_sign _ _ _ rfl (change_add w e (-d) b (-c) hb hn))
  grind

/-- The watershed's own area has no effect, known or not, as long as it is positive. -/
theorem change_area (w : Watershed) (a : Rat) (h : ∀ b ∈ w.area, 0 < b) (ha : 0 < a) :
    change { w with area := some a } = change w := by
  have : Watershed.Possible { w with area := some a } ↔ w.Possible := by
    simp only [Watershed.Possible, Option.mem_def, Option.some.injEq, forall_eq', ha, true_and]
    exact ⟨fun hp => ⟨h, hp⟩, fun hp => hp.2⟩
  simp only [change, this]

/-! ## Text -/

def parsePiece (s : String) : Option Piece := do
  let [a, y] := s.splitOn ":" | none
  return ⟨← parseReading a, ← parseReading y⟩

/-- `none` when the line does not have the form `AREA DELTAG PIECE ...`. -/
def parseWatershed (line : String) : Option Watershed := do
  let words := line.map (fun c => if c.isWhitespace then ' ' else c) |>.splitOn " "
  let a :: d :: ps := words.filter (· ≠ "") | none
  return ⟨← parseReading a, ← parseReading d, ← ps.mapM parsePiece⟩

def showReading : Reading → String
  | some q => s!"{q.num}/{q.den}"
  | none => "-"

end WellDepth
