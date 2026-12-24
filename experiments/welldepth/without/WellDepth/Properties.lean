import WellDepth.Spec

/-! Properties of the change in well depth. -/

namespace WellDepth

/-! ## Sums and division over the rationals -/

theorem div_mul_self {a b : Rat} (h : 0 < b) : a / b * b = a := by grind

theorem eq_div_iff {a b c : Rat} (h : 0 < b) : c = a / b ↔ c * b = a := by grind

theorem le_div_iff {a b c : Rat} (h : 0 < b) : c ≤ a / b ↔ c * b ≤ a := by
  have := Rat.div_lt_iff (a := a) (c := c) h
  grind

theorem div_le_iff {a b c : Rat} (h : 0 < b) : a / b ≤ c ↔ a ≤ c * b := by
  have := Rat.lt_div_iff (a := c) (b := a) h
  grind

theorem perm_sum {l₁ l₂ : List Rat} (h : l₁.Perm l₂) : l₁.sum = l₂.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; grind
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

/-! ## The two sums -/

@[simp] theorem knownArea_nil : knownArea [] = 0 := rfl
@[simp] theorem yieldArea_nil : yieldArea [] = 0 := rfl

theorem knownArea_cons (p : Piece) (ps : List Piece) :
    knownArea (p :: ps) = knownArea [p] + knownArea ps := by
  unfold knownArea; cases h : p.known? <;> simp [h] <;> grind

theorem yieldArea_cons (p : Piece) (ps : List Piece) :
    yieldArea (p :: ps) = yieldArea [p] + yieldArea ps := by
  unfold yieldArea; cases h : p.known? <;> simp [h] <;> grind

@[simp] theorem knownArea_known (a y : Rat) : knownArea [⟨some a, some y⟩] = a := by
  simp [knownArea, Piece.known?]; try grind
@[simp] theorem yieldArea_known (a y : Rat) : yieldArea [⟨some a, some y⟩] = a * y := by
  simp [yieldArea, Piece.known?]; try grind

/-- Bounds on the known yields carry over to the sums. -/
theorem yieldArea_bounds {ps : List Piece} {lo hi : Rat} (hv : ∀ p ∈ ps, p.Valid)
    (hb : ∀ p ∈ ps, ∀ y ∈ p.specificYield, lo ≤ y ∧ y ≤ hi) :
    lo * knownArea ps ≤ yieldArea ps ∧ yieldArea ps ≤ hi * knownArea ps := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have ih := ih (fun q hq => hv q (by simp [hq])) (fun q hq => hb q (by simp [hq]))
    have hv := hv p (by simp)
    have hb := hb p (by simp)
    rw [knownArea_cons, yieldArea_cons]
    obtain ⟨a, y⟩ := p
    cases a with
    | none => simp [knownArea, yieldArea, Piece.known?] at ih ⊢; grind
    | some a =>
      cases y with
      | none => simp [knownArea, yieldArea, Piece.known?] at ih ⊢; grind
      | some y =>
        have ha : 0 ≤ a := hv.1 a rfl
        have hy := hb y rfl
        have h₁ := Rat.mul_le_mul_of_nonneg_left hy.1 ha
        have h₂ := Rat.mul_le_mul_of_nonneg_left hy.2 ha
        simp only [knownArea_known, yieldArea_known]
        grind

/-! ## Average yield -/

/-- The average lies between any bounds on the known yields. -/
theorem meanYield_bounds {ps : List Piece} {lo hi m : Rat} (hv : ∀ p ∈ ps, p.Valid)
    (hb : ∀ p ∈ ps, ∀ y ∈ p.specificYield, lo ≤ y ∧ y ≤ hi) (hm : meanYield ps = some m) :
    lo ≤ m ∧ m ≤ hi := by
  unfold meanYield at hm
  split at hm
  · next h =>
    cases hm
    have := yieldArea_bounds hv hb
    exact ⟨(le_div_iff h).2 this.1, (div_le_iff h).2 this.2⟩
  · cases hm

theorem meanYield_perm {ps qs : List Piece} (h : ps.Perm qs) : meanYield ps = meanYield qs := by
  have h₁ : knownArea ps = knownArea qs := perm_sum ((h.filterMap _).map _)
  have h₂ : yieldArea ps = yieldArea qs := perm_sum ((h.filterMap _).map _)
  simp [meanYield, h₁, h₂]

/-- Giving the ground without a known yield the average yield does not change the average. -/
theorem meanYield_fill {ps : List Piece} {m a : Rat} (ha : 0 ≤ a) (hm : meanYield ps = some m) :
    meanYield (⟨some a, some m⟩ :: ps) = some m := by
  unfold meanYield at hm ⊢
  split at hm
  · next h =>
    have hm : yieldArea ps / knownArea ps = m := by simpa using hm
    have e := (eq_div_iff h).1 hm.symm
    rw [knownArea_cons, yieldArea_cons]
    simp only [knownArea_known, yieldArea_known]
    have h' : 0 < a + knownArea ps := by grind
    have e' : m = (a * m + yieldArea ps) / (a + knownArea ps) := (eq_div_iff h').2 (by grind)
    rw [if_pos h', ← e']
  · cases hm

/-! ## Change in well depth -/

/-- When there is an answer, and which one. The equation says that the water stored or drained in
the pores of the known pieces is `DeltaG` over the area of those pieces. -/
theorem wellDepth_eq_some_iff {w : Watershed} {d : Rat} :
    wellDepth w = some d ↔
      w.Valid ∧ 0 < knownArea w.pieces ∧ 0 < yieldArea w.pieces ∧
      ∃ g, w.deltaG = some g ∧
        d * 1000 * yieldArea w.pieces = g * knownArea w.pieces := by
  unfold wellDepth meanYield depthOf
  by_cases hv : w.Valid
  · by_cases hk : 0 < knownArea w.pieces
    · have hpos : 0 < yieldArea w.pieces / knownArea w.pieces ↔ 0 < yieldArea w.pieces := by
        have := Rat.mul_lt_mul_right (a := 0) (b := yieldArea w.pieces / knownArea w.pieces) hk
        rw [div_mul_self hk, Rat.zero_mul] at this; exact this.symm
      cases hg : w.deltaG with
      | none => simp [hv, hk]
      | some g =>
        by_cases hy : 0 < yieldArea w.pieces
        · simp only [hv, hk, hpos, hy, if_true, true_and, Option.some.injEq, exists_eq_left']
          constructor <;> intro h <;> grind
        · simp [hv, hk, hpos, hy]
    · cases w.deltaG <;> simp [hv, hk]
  · simp [hv]

/-- The answer is the formula applied to `DeltaG` and the average yield. -/
theorem wellDepth_formula {w : Watershed} {d : Rat} (h : wellDepth w = some d) :
    ∃ g y, w.deltaG = some g ∧ meanYield w.pieces = some y ∧ 0 < y ∧ y ≤ 1 ∧
      d = g / (y * 1000) := by
  unfold wellDepth at h
  split at h
  · next hv =>
    split at h
    · next g y hg hy =>
      split at h
      · next hpos =>
        cases h
        have := meanYield_bounds (lo := 0) (hi := 1) hv.2 (fun p hp => (hv.2 p hp).2) hy
        exact ⟨g, y, hg, hy, hpos, this.2, rfl⟩
      · cases h
    · cases h
  · cases h

theorem wellDepth_deltaG_missing {w : Watershed} (h : w.deltaG = none) : wellDepth w = none := by
  cases e : wellDepth w with
  | none => rfl
  | some d => obtain ⟨g, _, hg, _⟩ := wellDepth_formula e; simp [h] at hg

theorem wellDepth_no_known_piece {w : Watershed} (h : ∀ p ∈ w.pieces, p.known? = none) :
    wellDepth w = none := by
  have : w.pieces.filterMap Piece.known? = [] := by simpa [List.filterMap_eq_nil_iff] using h
  cases e : wellDepth w with
  | none => rfl
  | some d =>
    have hk := (wellDepth_eq_some_iff.1 e).2.1
    simp [knownArea, this] at hk

/-- Wells rise with a gain, fall with a loss and stay when nothing changes. -/
theorem wellDepth_sign {w : Watershed} {g d : Rat} (hg : w.deltaG = some g)
    (h : wellDepth w = some d) : (0 < d ↔ 0 < g) ∧ (d < 0 ↔ g < 0) ∧ (d = 0 ↔ g = 0) := by
  obtain ⟨g', y, hg', _, hy, _, rfl⟩ := wellDepth_formula h
  cases hg.symm.trans hg'
  have hy' : 0 < y * 1000 := by grind
  have h₁ := le_div_iff (a := g) (c := 0) hy'
  have h₂ := div_le_iff (a := g) (c := 0) hy'
  grind

/-- The level in wells changes at least as much as the depth of water, `g / 1000` metres. -/
theorem wellDepth_amplifies {w : Watershed} {g d : Rat} (hg : w.deltaG = some g)
    (h : wellDepth w = some d) :
    (0 ≤ g → g / 1000 ≤ d) ∧ (g ≤ 0 → d ≤ g / 1000) := by
  obtain ⟨g', y, hg', _, hy, hy1, rfl⟩ := wellDepth_formula h
  cases hg.symm.trans hg'
  have hy' : 0 < y * 1000 := by grind
  rw [le_div_iff hy', div_le_iff hy']
  constructor <;> intro hs
  · have := Rat.mul_le_mul_of_nonneg_left hy1 hs; grind
  · have := Rat.mul_le_mul_of_nonneg_left hy1 (show 0 ≤ -g by grind); grind

/-- For a gain, a higher yield means a smaller rise. -/
theorem depthOf_anti {g y z : Rat} (hy : 0 < y) (hyz : y ≤ z) (hg : 0 ≤ g) :
    depthOf g z ≤ depthOf g y := by
  have hz : 0 < z * 1000 := by grind
  have hy' : 0 < y * 1000 := by grind
  have hq : 0 ≤ g / (y * 1000) := (le_div_iff hy').2 (by grind)
  have := Rat.mul_le_mul_of_nonneg_left hyz hq
  unfold depthOf
  rw [div_le_iff hz]
  have := div_mul_self (a := g) hy'
  grind

/-- For a loss, a higher yield means a smaller fall. -/
theorem depthOf_mono {g y z : Rat} (hy : 0 < y) (hyz : y ≤ z) (hg : g ≤ 0) :
    depthOf g y ≤ depthOf g z := by
  have := depthOf_anti (g := -g) hy hyz (by grind)
  unfold depthOf at *
  grind

/-- With known yields between `lo` and `hi`, a gain raises wells by an amount between those that
`hi` and `lo` would give alone; a loss is the mirror image. -/
theorem wellDepth_between {w : Watershed} {g d lo hi : Rat} (hlo : 0 < lo)
    (hb : ∀ p ∈ w.pieces, ∀ y ∈ p.specificYield, lo ≤ y ∧ y ≤ hi)
    (hg : w.deltaG = some g) (h : wellDepth w = some d) :
    (0 ≤ g → depthOf g hi ≤ d ∧ d ≤ depthOf g lo) ∧
    (g ≤ 0 → depthOf g lo ≤ d ∧ d ≤ depthOf g hi) := by
  have hv := (wellDepth_eq_some_iff.1 h).1
  obtain ⟨g', y, hg', hm, hy, _, rfl⟩ := wellDepth_formula h
  cases hg.symm.trans hg'
  have ⟨h₁, h₂⟩ := meanYield_bounds hv.2 hb hm
  exact ⟨fun hs => ⟨depthOf_anti hy h₂ hs, depthOf_anti hlo h₁ hs⟩,
    fun hs => ⟨depthOf_mono hlo h₁ hs, depthOf_mono hy h₂ hs⟩⟩

/-- Twice the water gives twice the change, and so on for any factor. -/
theorem wellDepth_scale {w : Watershed} {g d : Rat} (c : Rat) (hg : w.deltaG = some g)
    (h : wellDepth w = some d) : wellDepth { w with deltaG := some (c * g) } = some (c * d) := by
  rw [wellDepth_eq_some_iff] at h ⊢
  obtain ⟨hv, hk, hy, g', hg', e⟩ := h
  cases hg.symm.trans hg'
  exact ⟨hv, hk, hy, _, rfl, by grind⟩

/-- Changes of successive years add up. -/
theorem wellDepth_add {w : Watershed} {g₁ g₂ d₁ d₂ : Rat}
    (h₁ : wellDepth { w with deltaG := some g₁ } = some d₁)
    (h₂ : wellDepth { w with deltaG := some g₂ } = some d₂) :
    wellDepth { w with deltaG := some (g₁ + g₂) } = some (d₁ + d₂) := by
  rw [wellDepth_eq_some_iff] at h₁ h₂ ⊢
  obtain ⟨hv, hk, hy, _, hg₁, e₁⟩ := h₁
  obtain ⟨_, _, _, _, hg₂, e₂⟩ := h₂
  cases hg₁; cases hg₂
  exact ⟨hv, hk, hy, _, rfl, by grind⟩

/-- The order of the pieces does not matter. -/
theorem wellDepth_perm {w : Watershed} {ps : List Piece} (h : w.pieces.Perm ps) :
    wellDepth { w with pieces := ps } = wellDepth w := by
  have hv : Watershed.Valid { w with pieces := ps } ↔ w.Valid := by
    simp [Watershed.Valid, h.mem_iff]
  simp only [wellDepth, hv, meanYield_perm h]

/-- One aquifer over any part of the watershed gives the formula with its own yield. -/
theorem wellDepth_single {A g a y : Rat} (hA : 0 < A) (ha : 0 < a) (hy : 0 < y) (hy1 : y ≤ 1) :
    wellDepth ⟨some A, some g, [⟨some a, some y⟩]⟩ = some (g / (y * 1000)) := by
  rw [wellDepth_eq_some_iff]
  refine ⟨?_, ?_, ?_, g, rfl, ?_⟩
  · simp [Watershed.Valid, Piece.Valid]; grind
  · simpa using ha
  · simpa using Rat.mul_pos ha hy
  · simp only [knownArea_known, yieldArea_known]; grind

/-- A valid piece with an unknown area or yield has no effect. -/
theorem wellDepth_unknown_piece {w : Watershed} {p : Piece} (hp : p.Valid)
    (hu : p.known? = none) : wellDepth { w with pieces := p :: w.pieces } = wellDepth w := by
  have hv : Watershed.Valid { w with pieces := p :: w.pieces } ↔ w.Valid := by
    simp [Watershed.Valid, hp]
  simp only [wellDepth, hv, meanYield, knownArea, yieldArea, List.filterMap_cons, hu]

/-- Leaving out the ground without a known yield is the same as giving it the average yield. -/
theorem wellDepth_fill {w : Watershed} {a m : Rat} (ha : 0 ≤ a)
    (hm : meanYield w.pieces = some m) :
    wellDepth { w with pieces := ⟨some a, some m⟩ :: w.pieces } = wellDepth w := by
  by_cases hw : w.Valid
  · have hb := meanYield_bounds (lo := 0) (hi := 1) hw.2 (fun p hp => (hw.2 p hp).2) hm
    have hv : Watershed.Valid { w with pieces := ⟨some a, some m⟩ :: w.pieces } := by
      refine ⟨hw.1, ?_⟩
      simp only [List.mem_cons, forall_eq_or_imp]
      refine ⟨⟨?_, ?_⟩, hw.2⟩ <;> simp_all
    simp only [wellDepth, hv, hw, meanYield_fill ha hm, hm]
  · have hv : ¬ Watershed.Valid { w with pieces := ⟨some a, some m⟩ :: w.pieces } :=
      fun h => hw ⟨h.1, fun p hp => h.2 p (by simp [hp])⟩
    simp [wellDepth, hv, hw]

/-- Cutting a piece in two does not change the answer. -/
theorem wellDepth_split {w : Watershed} {a b : Rat} {y : Option Rat} {ps : List Piece}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    wellDepth { w with pieces := ⟨some a, y⟩ :: ⟨some b, y⟩ :: ps } =
      wellDepth { w with pieces := ⟨some (a + b), y⟩ :: ps } := by
  have hab : 0 ≤ a + b := by grind
  have hv : Watershed.Valid { w with pieces := ⟨some a, y⟩ :: ⟨some b, y⟩ :: ps } ↔
      Watershed.Valid { w with pieces := ⟨some (a + b), y⟩ :: ps } := by
    simp [Watershed.Valid, Piece.Valid, ha, hb, hab]
  have h₁ : knownArea (⟨some a, y⟩ :: ⟨some b, y⟩ :: ps) = knownArea (⟨some (a + b), y⟩ :: ps) := by
    cases y <;> simp [knownArea, Piece.known?] <;> grind
  have h₂ : yieldArea (⟨some a, y⟩ :: ⟨some b, y⟩ :: ps) = yieldArea (⟨some (a + b), y⟩ :: ps) := by
    cases y <;> simp [yieldArea, Piece.known?] <;> grind
  simp only [wellDepth, hv, meanYield, h₁, h₂]

/-- The watershed's area does not affect the answer, as long as it is positive or missing. -/
theorem wellDepth_area {w : Watershed} {A B : Option Rat} (hA : ∀ a ∈ A, 0 < a)
    (hB : ∀ b ∈ B, 0 < b) : wellDepth { w with area := A } = wellDepth { w with area := B } := by
  have hv : Watershed.Valid { w with area := A } ↔ Watershed.Valid { w with area := B } :=
    ⟨fun h => ⟨hB, h.2⟩, fun h => ⟨hA, h.2⟩⟩
  simp only [wellDepth, hv]

end WellDepth
