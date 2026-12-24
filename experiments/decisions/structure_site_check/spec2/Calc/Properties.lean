import Calc.Check
/-! # Properties that someone who relies on the check would expect -/

namespace Calc

/-! ## Names -/

theorem Structure.ofName?_name (s : Structure) : ofName? s.name = some s := by
  cases s <;> decide +kernel

/-- No two classes share a name, up to capitals and outer spaces. -/
theorem LandCover.ofName?_name (c : LandCover) : ofName? c.name = some c := by
  cases c <;> decide +kernel

/-! ## Rules -/

/-- A value is accepted exactly when it is in the accepted range, ends included. -/
theorem BandRule.accepted_iff (r : BandRule) (x : Rat) :
    r.classify x = .inAccepted ↔ r.accepted.lo ≤ x ∧ x ≤ r.accepted.hi := by
  unfold BandRule.classify Range.Holds; grind

/-- A value is partially accepted exactly when it is in that range and not in the
accepted range. -/
theorem BandRule.partial_iff (r : BandRule) (x : Rat) :
    r.classify x = .inPartial ↔
      ¬ r.accepted.Holds x ∧ ∃ p, r.partially = some p ∧ p.lo ≤ x ∧ x ≤ p.hi := by
  unfold BandRule.classify Range.Holds; grind

theorem BandRule.notAccepted_iff (r : BandRule) (x : Rat) :
    r.classify x = .inNotAccepted ↔
      ¬ r.accepted.Holds x ∧ ∀ p, r.partially = some p → ¬ p.Holds x := by
  unfold BandRule.classify Range.Holds; grind

/-- The "Not accepted" column of the table for catchment area. -/
theorem catchment_notAccepted_iff (s : Structure) (x : Rat) :
    (rules s).catchment.classify x = .inNotAccepted ↔
      match s with
      | .checkDam => x < 10 ∨ 100 < x
      | .farmPond => x < 1 ∨ 2 < x
      | .model3040 => x < 1 ∨ 10 < x
      | .looseBoulder => x < 2 ∨ 10 < x
      | .contourTrenches => x < 2 ∨ 20 < x := by
  cases s <;> simp only [rules, BandRule.classify, Range.Holds] <;> grind

/-- The "Not accepted" column of the table for slope. For loose boulder structures the
table states only the upper limit; below 1% is in neither range. -/
theorem slope_notAccepted_iff (s : Structure) (x : Rat) (hx : 0 ≤ x) :
    (rules s).slope.classify x = .inNotAccepted ↔
      match s with
      | .checkDam => 15 < x
      | .farmPond => 6 < x
      | .model3040 => x < 3 ∨ 10 < x
      | .looseBoulder => x < 1 ∨ 20 < x
      | .contourTrenches => x < 1 ∨ 10 < x := by
  cases s <;> simp only [rules, BandRule.classify, Range.Holds] <;> grind

/-- Writing the loose boulder partial range as 10 to 20 classifies every slope as the
table's 6 to 20 does. -/
theorem looseBoulder_overlap (x : Rat) :
    (rules .looseBoulder).slope.classify x =
      BandRule.classify ⟨⟨1, 10⟩, some ⟨6, 20⟩⟩ x := by
  simp only [rules, BandRule.classify, Range.Holds]; grind

/-- The complete drainage rule, the same for every structure. -/
theorem drainage_category (s : Structure) (d : Rat) :
    ((rules s).classifyDrainage (.at d)).category =
      if d ≤ 10 then .notAccepted else if d ≤ 60 then .accepted
      else if d ≤ 150 then .partially else .notAccepted := by
  cases s <;>
    simp only [rules, drainageBand, Rules.classifyDrainage, BandRule.classify, Range.Holds] <;>
    grind [Reason.category]

/-- Every class has a category for every structure. -/
theorem cover_evaluated (s : Structure) (c : LandCover) :
    (rules s).cover c ≠ .notEvaluated := by
  cases s <;> cases c <;> simp [rules]

/-! ## The decision -/

theorem mem_inCategory {s m c k} : k ∈ inCategory s m c ↔ category s m k = c := by
  cases k <;> simp [inCategory, Measure.all]

theorem inCategory_ne_nil {s m c} : inCategory s m c ≠ [] ↔ ∃ k, category s m k = c := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil _ h
    exact ⟨k, mem_inCategory.1 hk⟩
  · intro ⟨k, hk⟩ h
    have := mem_inCategory.2 hk
    simp [h] at this

/-- Not recommended exactly when some measure is not accepted. -/
theorem notRecommended_iff (s : Structure) (m : Measures) :
    decide s m = .notRecommended ↔ ∃ k, category s m k = .notAccepted := by
  rw [← inCategory_ne_nil]; unfold decide; grind

/-- Recommended exactly when every measure has a value and is accepted, in full or in part. -/
theorem recommended_iff (s : Structure) (m : Measures) :
    decide s m = .recommended ↔
      ∀ k, category s m k = .accepted ∨ category s m k = .partially := by
  have h1 := @inCategory_ne_nil s m .notAccepted
  have h2 := @inCategory_ne_nil s m .notEvaluated
  unfold decide
  constructor
  · intro h k
    cases hk : category s m k <;> grind
  · intro h
    have a : ¬ inCategory s m .notAccepted ≠ [] := by
      rw [h1]; rintro ⟨k, hk⟩; have := h k; simp [hk] at this
    have b : ¬ inCategory s m .notEvaluated ≠ [] := by
      rw [h2]; rintro ⟨k, hk⟩; have := h k; simp [hk] at this
    simp [a, b]

theorem undetermined_iff (s : Structure) (m : Measures) :
    decide s m = .undetermined ↔
      (∀ k, category s m k ≠ .notAccepted) ∧ ∃ k, category s m k = .notEvaluated := by
  have h1 := @inCategory_ne_nil s m .notAccepted
  have h2 := @inCategory_ne_nil s m .notEvaluated
  unfold decide; grind

/-- `m'` agrees with `m` wherever `m` has a value, and may fill in what `m` lacks. -/
structure Completes (m m' : Measures) : Prop where
  slope : ∀ x, m.slope = some x → m'.slope = some x
  catchment : ∀ x, m.catchment = some x → m'.catchment = some x
  order : ∀ n, m.order = some n → m'.order = some n
  drainage : m.drainage ≠ .noData → m'.drainage = m.drainage
  cover : ∀ c, m.cover = some c → m'.cover = some c

theorem BandRule.classify_ne_noValue (r : BandRule) (x : Rat) : r.classify x ≠ .noValue := by
  unfold BandRule.classify; grind

theorem reason_completes {s m m'} (h : Completes m m') (k : Measure)
    (hk : category s m k ≠ .notEvaluated) : reason s m' k = reason s m k := by
  cases k with
  | slope =>
    cases e : m.slope with
    | none => simp [category, reason, e, Reason.category] at hk
    | some x => simp [reason, e, h.slope x e]
  | catchment =>
    cases e : m.catchment with
    | none => simp [category, reason, e, Reason.category] at hk
    | some x => simp [reason, e, h.catchment x e]
  | order =>
    cases e : m.order with
    | none => simp [category, reason, e, Reason.category] at hk
    | some x => simp [reason, e, h.order x e]
  | drainage =>
    by_cases e : m.drainage = .noData
    · simp [category, reason, e, Reason.category, Rules.classifyDrainage] at hk
    · simp [reason, h.drainage e]
  | cover =>
    cases e : m.cover with
    | none => simp [category, reason, e, Reason.category] at hk
    | some x => simp [reason, e, h.cover x e]

/-- A decision that has been given stands, whatever the missing values prove to be. -/
theorem decision_stands {s m m'} (h : Completes m m') (hd : decide s m ≠ .undetermined) :
    decide s m' = decide s m := by
  cases e : decide s m with
  | undetermined => exact absurd e hd
  | notRecommended =>
    obtain ⟨k, hk⟩ := (notRecommended_iff s m).1 e
    refine (notRecommended_iff s m').2 ⟨k, ?_⟩
    rw [category, reason_completes h k (by simp [hk])]; exact hk
  | recommended =>
    have a := (recommended_iff s m).1 e
    refine (recommended_iff s m').2 fun k => ?_
    have hk := a k
    rw [category, reason_completes h k (by rcases hk with hk | hk <;> simp [hk])]
    exact hk

/-- A site with a missing measure is never recommended. -/
theorem recommended_has_all {s m} (h : decide s m = .recommended) :
    m.slope ≠ none ∧ m.catchment ≠ none ∧ m.order ≠ none ∧ m.drainage ≠ .noData ∧
      m.cover ≠ none := by
  have a := (recommended_iff s m).1 h
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · simpa [category, reason, e, Reason.category] using a .slope
  · simpa [category, reason, e, Reason.category] using a .catchment
  · simpa [category, reason, e, Reason.category] using a .order
  · simpa [category, reason, e, Reason.category, Rules.classifyDrainage] using a .drainage
  · simpa [category, reason, e, Reason.category] using a .cover

/-- A recommended site has a drainage line more than 10 m and at most 150 m away. -/
theorem recommended_drainage {s m} (h : decide s m = .recommended) :
    ∃ d, m.drainage = .at d ∧ 10 < d ∧ d ≤ 150 := by
  have a := (recommended_iff s m).1 h .drainage
  cases e : m.drainage with
  | noData => simp [category, reason, e, Reason.category, Rules.classifyDrainage] at a
  | noneWithinLimit => simp [category, reason, e, Reason.category, Rules.classifyDrainage] at a
  | «at» d =>
    refine ⟨d, rfl, ?_⟩
    simp only [category, reason, e, drainage_category] at a
    grind

/-- No structure is recommended on built-up land or on water. -/
theorem never_on_builtUp_or_water (s : Structure) (m : Measures) (c : LandCover)
    (hc : m.cover = some c) (h : c = .builtUp ∨ c.isWater) :
    decide s m = .notRecommended := by
  refine (notRecommended_iff s m).2 ⟨.cover, ?_⟩
  cases s <;> cases c <;>
    simp_all [category, reason, rules, coverReason, Reason.category, LandCover.isWater]

/-! ## The comment and the true/false form -/

theorem comment_failed (s : Structure) (m : Measures) (k : Measure) :
    k ∈ (comment s m).failed ↔ category s m k = .notAccepted := mem_inCategory

/-- A site that is not recommended always has a failed measure listed, and no other site has. -/
theorem failed_iff_notRecommended (s : Structure) (m : Measures) :
    (comment s m).failed ≠ [] ↔ decide s m = .notRecommended := by
  rw [notRecommended_iff]; exact inCategory_ne_nil

theorem asBool_true (d : Decision) : d.asBool = some true ↔ d = .recommended := by
  cases d <;> simp [Decision.asBool]

theorem asBool_false (d : Decision) : d.asBool = some false ↔ d = .notRecommended := by
  cases d <;> simp [Decision.asBool]

/-! ## The measures -/

theorem mem_valuesWithin {valid cells x} :
    x ∈ valuesWithin valid cells ↔
      ∃ c ∈ cells, c.dist ≤ 30 ∧ c.value = some x ∧ valid x = true := by
  simp only [valuesWithin, radius, List.mem_filterMap, List.mem_filter, decide_eq_true_eq,
    Option.filter_eq_some_iff, and_assoc]

theorem largest?_spec {xs : List Rat} {m : Rat} (h : largest? xs = some m) :
    m ∈ xs ∧ ∀ x ∈ xs, x ≤ m := by
  induction xs generalizing m with
  | nil => simp [largest?] at h
  | cons a t ih =>
    cases e : largest? t with
    | none =>
      have : t = [] := by
        cases t with
        | nil => rfl
        | cons b u => simp only [largest?] at e; split at e <;> simp at e
      simp [largest?, this] at h ⊢; subst h; exact ⟨rfl, Rat.le_refl⟩
    | some b =>
      have := ih e
      simp only [largest?, e, Option.some.injEq] at h
      grind

theorem smallest?_spec {xs : List Rat} {m : Rat} (h : smallest? xs = some m) :
    m ∈ xs ∧ ∀ x ∈ xs, m ≤ x := by
  induction xs generalizing m with
  | nil => simp [smallest?] at h
  | cons a t ih =>
    cases e : smallest? t with
    | none =>
      have : t = [] := by
        cases t with
        | nil => rfl
        | cons b u => simp only [smallest?] at e; split at e <;> simp at e
      simp [smallest?, this] at h ⊢; subst h; exact ⟨rfl, Rat.le_refl⟩
    | some b =>
      have := ih e
      simp only [smallest?, e, Option.some.injEq] at h
      grind

theorem smallest?_eq_none {xs : List Rat} : smallest? xs = none ↔ xs = [] := by
  cases xs with
  | nil => simp [smallest?]
  | cons a t => simp only [smallest?]; split <;> simp

/-- The catchment area used is that of some cell within 30 m, and none there is larger. -/
theorem catchment_spec {l c x} (h : (measure l c).catchment = some x) :
    (∃ k ∈ l.catchment, k.dist ≤ 30 ∧ k.value = some x) ∧
      ∀ k ∈ l.catchment, k.dist ≤ 30 → ∀ y, k.value = some y → 0 ≤ y → y ≤ x := by
  have ⟨h1, h2⟩ := largest?_spec h
  constructor
  · obtain ⟨k, a, b, c, _⟩ := mem_valuesWithin.1 h1; exact ⟨k, a, b, c⟩
  · intro k hk hd y hy h0
    exact h2 y (mem_valuesWithin.2 ⟨k, hk, hd, hy, by simpa using h0⟩)

/-- The drainage distance is that of a line within the search limit, and no line is nearer. -/
theorem drainage_spec {l d} (h : nearestDrainage l = .at d) :
    ∃ ds, l.drainageLines = some ds ∧ d ∈ ds ∧ d ≤ 10000 ∧ ∀ e ∈ ds, d ≤ e := by
  unfold nearestDrainage at h
  split at h
  · simp at h
  · rename_i ds hds
    split at h
    · simp at h
    · rename_i d' hd
      cases h
      have ⟨h1, h2⟩ := smallest?_spec hd
      simp only [List.mem_filter, searchLimit, decide_eq_true_eq] at h1 h2
      refine ⟨ds, hds, h1.1, h1.2, fun e he => ?_⟩
      by_cases h3 : e ≤ 10000
      · exact h2 e ⟨he, h3⟩
      · grind

/-- "None within the limit" means that the layer has data and every line is farther. -/
theorem noDrainage_spec {l} :
    nearestDrainage l = .noneWithinLimit ↔
      ∃ ds, l.drainageLines = some ds ∧ ∀ e ∈ ds, 10000 < e := by
  unfold nearestDrainage
  cases l.drainageLines with
  | none => simp
  | some ds =>
    cases e : smallest? (ds.filter (· ≤ searchLimit)) with
    | none =>
      have := smallest?_eq_none.1 e
      simp only [Option.some.injEq, exists_eq_left', e, true_iff]
      simpa [searchLimit, List.filter_eq_nil_iff, Rat.not_le] using this
    | some d =>
      have h := (smallest?_spec e).1
      simp only [List.mem_filter, searchLimit, decide_eq_true_eq] at h
      simp only [Option.some.injEq, exists_eq_left', searchLimit] at e ⊢
      simp only [e, reduceCtorEq, false_iff]
      intro h'
      have := h' d h.1
      grind

theorem sum_bounds (xs : List Rat) (a b : Rat) (h : ∀ x ∈ xs, a ≤ x ∧ x ≤ b) :
    a * (xs.length : Nat) ≤ sum xs ∧ sum xs ≤ b * (xs.length : Nat) := by
  induction xs with
  | nil => simp [sum]
  | cons x t ih =>
    have h1 := h x (by simp)
    have h2 := ih fun y hy => h y (by simp [hy])
    have e : sum (x :: t) = x + sum t := rfl
    have l : (((x :: t).length : Nat) : Rat) = (t.length : Nat) + 1 := by
      simp [Rat.natCast_add]
    rw [e, l]; grind

/-- The mean lies between any bounds on the values. -/
theorem mean?_bounds {xs : List Rat} {m a b : Rat} (h : mean? xs = some m)
    (hb : ∀ x ∈ xs, a ≤ x ∧ x ≤ b) : a ≤ m ∧ m ≤ b := by
  cases xs with
  | nil => simp [mean?] at h
  | cons x t =>
    simp only [mean?, Option.some.injEq] at h
    have hs := sum_bounds _ a b hb
    have hp : (0 : Rat) < ((x :: t).length : Nat) := by
      have : 0 < (x :: t).length := by simp
      exact_mod_cast this
    generalize (((x :: t).length : Nat) : Rat) = n at *
    generalize sum (x :: t) = q at *
    have hm : m * n = q := by rw [← h]; exact Rat.div_mul_cancel (by grind)
    rw [← hm] at hs
    exact ⟨Rat.le_of_mul_le_mul_right hs.1 hp, Rat.le_of_mul_le_mul_right hs.2 hp⟩

/-- If every cell within 30 m has the same slope, that slope in percent is the result. -/
theorem slope_uniform {l c d x} (h : (measure l c).slope = some x)
    (hu : ∀ k ∈ l.slopeDegrees, k.dist ≤ 30 → k.value = some d) :
    x = percentOfDegrees d := by
  have := @mean?_bounds _ x (percentOfDegrees d) (percentOfDegrees d) h (by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    obtain ⟨k, a, b, e, _⟩ := mem_valuesWithin.1 hz
    have := hu k a b
    rw [e] at this; cases this
    exact ⟨Rat.le_refl, Rat.le_refl⟩)
  exact Rat.le_antisymm this.2 this.1

/-- A displayed value is within 0.005 of the measured one. -/
theorem round2_error (x : Rat) : x - 1 / 200 < round2 x ∧ round2 x ≤ x + 1 / 200 := by
  have h1 := Rat.floor_le (x * 100 + 1 / 2)
  have h2 := Rat.lt_floor (x := x * 100 + 1 / 2)
  unfold round2 hundredths
  generalize (((x * 100 + 1 / 2).floor : Int) : Rat) = f at *
  grind

/-! ## The whole check -/

/-- Results are given exactly when the coordinates are valid numbers, the structure has
rules and the maps are available; they are then the report for that point and structure. -/
theorem check_ok_iff (sv : Services) (r : Request) (rep : Report) :
    check sv r = .ok rep ↔
      ∃ lat lon s l, r.latitude = .number lat ∧ r.longitude = .number lon ∧
        validPoint lat lon ∧ (∃ n, r.structureType = some n ∧ Structure.ofName? n = some s) ∧
        sv.layers lat lon = some l ∧
        rep = report lat lon s l r.landCover (sv.derivedCover lat lon s) (sv.coverMethod s) := by
  obtain ⟨la, lo, st, lc⟩ := r
  constructor
  · intro h
    cases la <;> cases lo <;> simp only [check, readPoint] at h <;> try (simp at h; done)
    rename_i lat lon
    by_cases hv : validPoint lat lon
    · cases st with
      | none => simp [hv, readStructure] at h
      | some n =>
        cases hs : Structure.ofName? n with
        | none => simp [hv, readStructure, hs] at h
        | some s =>
          cases hl : sv.layers lat lon with
          | none => simp [hv, readStructure, hs, hl] at h
          | some l =>
            simp [hv, readStructure, hs, hl] at h
            exact ⟨lat, lon, s, l, rfl, rfl, hv, ⟨n, rfl, hs⟩, hl, h.symm⟩
    · simp [hv] at h
  · rintro ⟨lat, lon, s, l, rfl, rfl, hv, ⟨n, rfl, hs⟩, hl, rfl⟩
    simp [check, readPoint, hv, readStructure, hs, hl]

/-- A report assesses each of the five measures once, in reporting order. -/
theorem report_measures (lat lon s l sup der meth) :
    (report lat lon s l sup der meth).assessments.map (·.measure) = Measure.all := by
  simp [report, assess, Measure.all]

/-- The reported decision follows from the reported categories. -/
theorem report_consistent (lat lon s l sup der meth) :
    let rep := report lat lon s l sup der meth
    rep.decision = .notRecommended ↔ ∃ a ∈ rep.assessments, a.category = .notAccepted := by
  simp only [report, notRecommended_iff, List.mem_map]
  constructor
  · rintro ⟨k, hk⟩; exact ⟨_, ⟨k, by cases k <;> simp [Measure.all], rfl⟩, hk⟩
  · rintro ⟨_, ⟨k, _, rfl⟩, hk⟩; exact ⟨k, hk⟩

end Calc
