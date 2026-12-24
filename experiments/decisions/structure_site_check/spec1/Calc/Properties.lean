import Calc.Check

/-! # Properties of the check

Statements over an arbitrary `p : Policy` hold for both the description and the proposal. -/

namespace SiteCheck

/-! ## Measured values -/

theorem mem_valuesNear {cells : List Cell} {q : Rat} :
    q ∈ valuesNear cells ↔ ∃ c ∈ cells, c.distance ≤ 30 ∧ c.value = some q := by
  simp [valuesNear, radius, and_assoc]

theorem total_ge {l : Rat} : ∀ {xs : List Rat}, (∀ x ∈ xs, l ≤ x) →
    l * (xs.length : Rat) ≤ total xs
  | [], _ => by simp [total]
  | x :: xs, h => by
    have h1 := h x (by simp)
    have h2 := total_ge (l := l) (xs := xs) (fun y hy => h y (by simp [hy]))
    simp only [total, List.length_cons, Rat.natCast_add]
    grind

theorem total_le {u : Rat} : ∀ {xs : List Rat}, (∀ x ∈ xs, x ≤ u) →
    total xs ≤ u * (xs.length : Rat)
  | [], _ => by simp [total]
  | x :: xs, h => by
    have h1 := h x (by simp)
    have h2 := total_le (u := u) (xs := xs) (fun y hy => h y (by simp [hy]))
    simp only [total, List.length_cons, Rat.natCast_add]
    grind

/-- A mean lies between any bounds on the values. -/
theorem mean_between {xs : List Rat} {l u q : Rat} (hl : ∀ x ∈ xs, l ≤ x)
    (hu : ∀ x ∈ xs, x ≤ u) (h : mean xs = some q) : l ≤ q ∧ q ≤ u := by
  unfold mean at h
  split at h
  · simp at h
  · rename_i hne
    have hpos : (0 : Rat) < (xs.length : Rat) := by
      have : 0 < xs.length := List.length_pos_iff.mpr hne
      exact_mod_cast this
    have h1 := total_ge hl
    have h2 := total_le hu
    have hq : q * (xs.length : Rat) = total xs := by
      have := Option.some.inj h
      subst this
      exact Rat.div_mul_cancel (by grind)
    constructor
    · exact Rat.le_of_mul_le_mul_right (by rw [hq]; exact h1) hpos
    · exact Rat.le_of_mul_le_mul_right (by rw [hq]; exact h2) hpos

/-- There is a mean exactly when there is a value. -/
theorem mean_eq_none {xs : List Rat} : mean xs = none ↔ xs = [] := by
  unfold mean; split <;> simp_all

theorem largest_spec : ∀ {xs : List Rat} {q : Rat}, largest xs = some q →
    q ∈ xs ∧ ∀ x ∈ xs, x ≤ q
  | [], _, h => by simp [largest] at h
  | x :: xs, q, h => by
    unfold largest at h
    split at h
    · rename_i hn
      cases xs with
      | nil => simp at h; subst h; simp
      | cons y ys => unfold largest at hn; split at hn <;> simp at hn
    · rename_i y hy
      have ih := largest_spec hy
      have h := Option.some.inj h
      split at h <;> subst h <;> refine ⟨by simp [ih.1], ?_⟩ <;>
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · grind
          · have := ih.2 z hz; grind

theorem smallest_spec : ∀ {xs : List Rat} {q : Rat}, smallest xs = some q →
    q ∈ xs ∧ ∀ x ∈ xs, q ≤ x
  | [], _, h => by simp [smallest] at h
  | x :: xs, q, h => by
    unfold smallest at h
    split at h
    · rename_i hn
      cases xs with
      | nil => simp at h; subst h; simp
      | cons y ys => unfold smallest at hn; split at hn <;> simp at hn
    · rename_i y hy
      have ih := smallest_spec hy
      have h := Option.some.inj h
      split at h <;> subst h <;> refine ⟨by simp [ih.1], ?_⟩ <;>
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · grind
          · have := ih.2 z hz; grind

theorem smallest_eq_none {xs : List Rat} : smallest xs = none ↔ xs = [] := by
  cases xs with
  | nil => simp [smallest]
  | cons x xs => unfold smallest; split <;> simp

theorem nearestCell_spec : ∀ {cs : List Cell} {c : Cell}, nearestCell cs = some c →
    c ∈ cs ∧ ∀ d ∈ cs, c.distance ≤ d.distance
  | [], _, h => by simp [nearestCell] at h
  | x :: xs, q, h => by
    unfold nearestCell at h
    split at h
    · rename_i hn
      cases xs with
      | nil => simp at h; subst h; simp
      | cons y ys => unfold nearestCell at hn; split at hn <;> simp at hn
    · rename_i y hy
      have ih := nearestCell_spec hy
      have h := Option.some.inj h
      split at h <;> subst h <;> refine ⟨by simp [ih.1], ?_⟩ <;>
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · grind
          · have := ih.2 z hz; grind

/-- A reported distance is that of a line within the search limit, and no line is nearer. -/
theorem nearestLine_value {ds : List Rat} {d : Rat} (h : nearestLine (some ds) = .value d) :
    d ∈ ds ∧ d ≤ 10000 ∧ ∀ e ∈ ds, d ≤ e := by
  unfold nearestLine at h
  dsimp only at h
  split at h
  · simp at h
  · rename_i x hx
    injection h with h; subst h
    have hs := smallest_spec hx
    have hm := List.mem_filter.mp hs.1
    have hle : x ≤ searchLimit := by simpa using hm.2
    refine ⟨hm.1, hle, fun e he => ?_⟩
    by_cases hc : e ≤ searchLimit
    · exact hs.2 e (List.mem_filter.mpr ⟨he, by simpa using hc⟩)
    · grind

/-- "No line found" means that every line is farther than the search limit. -/
theorem nearestLine_beyond {ds : List Rat} :
    nearestLine (some ds) = .beyondSearch ↔ ∀ e ∈ ds, 10000 < e := by
  have : nearestLine (some ds) = .beyondSearch ↔
      smallest (ds.filter (· ≤ searchLimit)) = none := by
    unfold nearestLine; dsimp only; split <;> simp_all
  rw [this, smallest_eq_none, List.filter_eq_nil_iff]
  simp [searchLimit, Rat.not_le]

/-- Rounding moves a value by at most 0.005. -/
theorem round2_close (q : Rat) : round2 q - 1 / 200 ≤ q ∧ q < round2 q + 1 / 200 := by
  have h1 := Rat.floor_le (q * 100 + 1 / 2)
  have h2 := Rat.lt_floor_add_one (q * 100 + 1 / 2)
  rw [Rat.intCast_add] at h2
  unfold round2
  grind

/-! ## One measure -/

theorem accepted_iff {r : NumRule} {q : Rat} :
    classifyNumber r q = .inAccepted ↔ r.accepted.Contains q := by
  unfold classifyNumber; (repeat' split) <;> simp_all

theorem partly_iff {r : NumRule} {q : Rat} : classifyNumber r q = .inPartly ↔
    ¬ r.accepted.Contains q ∧ ∃ p ∈ r.partly, p.Contains q := by
  unfold classifyNumber; (repeat' split) <;> simp_all

theorem neither_iff {r : NumRule} {q : Rat} : classifyNumber r q = .inNeither ↔
    ¬ r.accepted.Contains q ∧ ¬ ∃ p ∈ r.partly, p.Contains q := by
  unfold classifyNumber; (repeat' split) <;> simp_all

/-- Every entry of the "Not accepted" column is respected: outside its bounds, a value is in
neither range. -/
def NumRule.Respects (r : NumRule) : Prop :=
  ∀ q : Rat, ((∃ b ∈ r.below, q < b) ∨ (∃ a ∈ r.above, a < q)) →
    classifyNumber r q = .inNeither

theorem written_column_respected (s : Structure) :
    (tableAsWritten s).slope.Respects ∧ (tableAsWritten s).catchment.Respects ∧
      (tableAsWritten s).distance.Respects := by
  refine ⟨?_, ?_, ?_⟩ <;> intro q h <;> rw [neither_iff] <;> cases s <;>
    simp [tableAsWritten, distanceRule, upTo, Range.Contains] at h ⊢ <;> grind

theorem proposed_column_respected (s : Structure) :
    (tableProposed s).slope.Respects ∧ (tableProposed s).catchment.Respects ∧
      (tableProposed s).distance.Respects := by
  refine ⟨?_, ?_, ?_⟩ <;> intro q h <;> rw [neither_iff] <;> cases s <;>
    simp [tableProposed, tableAsWritten, distanceRule, upTo, Range.Contains] at h ⊢ <;> grind

theorem order_column_respected (s : Structure) (n a : Nat)
    (ha : (tableAsWritten s).order.above = some a) (h : a < n) :
    classifyOrder (tableAsWritten s).order n = .inNeither := by
  unfold classifyOrder
  cases s <;> simp [tableAsWritten] at ha <;> subst ha <;>
    rw [if_neg (by simp [tableAsWritten]; omega), if_neg (by simp [tableAsWritten]; omega)]

/-- In the proposed table, the two ranges of a rule share at most an end point. -/
theorem proposed_ranges_meet_at_end (s : Structure) (r : NumRule)
    (hr : r = (tableProposed s).slope ∨ r = (tableProposed s).catchment ∨
      r = (tableProposed s).distance)
    (p : Range) (hp : r.partly = some p) (q : Rat) (ha : r.accepted.Contains q)
    (hq : p.Contains q) : q = r.accepted.hi := by
  rcases hr with rfl | rfl | rfl <;> cases s <;>
    simp [tableProposed, tableAsWritten, distanceRule, upTo] at hp <;> subst hp <;>
    simp [tableProposed, tableAsWritten, distanceRule, upTo, Range.Contains] at ha hq ⊢ <;>
    grind

/-- That fails for the table as written: a 7% slope is in both loose boulder ranges. -/
theorem written_ranges_overlap :
    let r := (tableAsWritten .looseBoulder).slope
    r.accepted.Contains 7 ∧ ∃ p ∈ r.partly, p.Contains 7 := by decide +kernel

/-- No class is in two land cover lists of the same structure, in either table. -/
theorem cover_lists_disjoint (s : Structure) (c : LandCover) :
    ∀ r ∈ [(tableAsWritten s).cover, (tableProposed s).cover],
      ¬ (c ∈ r.accepted ∧ c ∈ r.partly) ∧ ¬ (c ∈ r.accepted ∧ c ∈ r.rejected) ∧
        ¬ (c ∈ r.partly ∧ c ∈ r.rejected) := by
  cases s <;> cases c <;> decide

/-- As written, exactly one structure and class pair has no rule. -/
theorem written_cover_gap (s : Structure) (c : LandCover) :
    classifyCover (tableAsWritten s).cover c = .unlisted ↔
      s = .model3040 ∧ c = .croplands := by
  cases s <;> cases c <;> decide

theorem proposed_cover_complete (s : Structure) (c : LandCover) :
    classifyCover (tableProposed s).cover c ≠ .unlisted := by
  cases s <;> cases c <;> decide

/-- Every class is recognised by its own name. -/
theorem ofName_name (c : LandCover) : LandCover.ofName c.name = some c := by
  cases c <;> decide +kernel

/-- Recognition depends only on the name without outer spaces and capitals. -/
theorem ofName_congr {a b : String} (h : normalise a.toList = normalise b.toList) :
    LandCover.ofName a = LandCover.ofName b := by
  simp [LandCover.ofName, LandCover.ofChars, h]

/-- Within the limit, a site is too near drainage, whatever the ranges say. -/
theorem near_drainage {p : Policy} {s : Structure} {m : Measured} {l d : Rat}
    (hl : p.nearLimit s = some l) (hm : p.prepare m.distance = .value d) (h : d ≤ l) :
    p.reason s m .distance = .tooNearDrainage := by
  simp [Policy.reason, hm, classifyReading, classifyDistance, hl, h]

/-! ## The decision -/

theorem Policy.some_iff {p : Policy} {s : Structure} {m : Measured} {c : Category} :
    p.Some s m c ↔ ∃ k, p.category s m k = c := by
  constructor
  · rintro ⟨k, _, h⟩; exact ⟨k, h⟩
  · rintro ⟨k, h⟩; exact ⟨k, by cases k <;> simp [Measure.all], h⟩

/-- A site is not recommended exactly when some measure is not accepted. -/
theorem notRecommended_iff {p : Policy} {s : Structure} {m : Measured} :
    p.decide s m = .notRecommended ↔ ∃ k, p.category s m k = .notAccepted := by
  rw [← Policy.some_iff]
  unfold Policy.decide
  (repeat' split) <;> simp_all

/-- The failed measures, and only those, are listed. -/
theorem mem_having {p : Policy} {s : Structure} {m : Measured} {c : Category} {k : Measure} :
    k ∈ p.having s m c ↔ p.category s m k = c := by
  cases k <;> simp [Policy.having, Measure.all]

/-- The proposed comment leaves no failed measure out. -/
theorem proposed_comment_complete (s : Structure) (m : Measured) (c : Category) :
    (proposed.having s m c).take proposed.commentLimit = proposed.having s m c := by
  apply List.take_of_length_le
  exact List.length_filter_le _ Measure.all

/-- As written, there are only two decisions. -/
theorem written_two_decisions (s : Structure) (m : Measured) :
    asWritten.decide s m = .recommended ∨ asWritten.decide s m = .notRecommended := by
  unfold Policy.decide
  split <;> simp [asWritten]

/-- As written, a site within 10 m of drainage is never recommended. -/
theorem written_near_drainage (s : Structure) (m : Measured) (d : Rat)
    (hm : m.distance = .value d) (h : d ≤ 10) : asWritten.decide s m = .notRecommended := by
  rw [notRecommended_iff]
  refine ⟨.distance, ?_⟩
  have : round2 d ≤ 10 := by
    unfold round2
    have h1 : (d * 100 + 1 / 2).floor < 1001 := by
      rw [Rat.floor_lt_iff]; grind
    have h2 : (((d * 100 + 1 / 2).floor : Int) : Rat) ≤ ((1000 : Int) : Rat) :=
      Rat.intCast_le_intCast.mpr (by omega)
    grind
  have hp : asWritten.prepare m.distance = .value (round2 d) := by
    simp [hm, Policy.prepare, asWritten]
  rw [Policy.category, near_drainage (l := 10) rfl hp this]; rfl

/-- In the proposal, that holds for structures that are not built on a channel. -/
theorem proposed_near_drainage (s : Structure) (hs : s.onChannel = false) (m : Measured)
    (d : Rat) (hm : m.distance = .value d) (h : d ≤ 10) :
    proposed.decide s m = .notRecommended := by
  rw [notRecommended_iff]
  refine ⟨.distance, ?_⟩
  have hp : proposed.prepare m.distance = .value d := by
    simp [hm, Policy.prepare, proposed]
  rw [Policy.category, near_drainage (l := 10) (by simp [proposed, hs]) hp h]; rfl

/-- The proposal says "yes" exactly when all five measures are accepted or partially
accepted. In particular, each was evaluated. -/
theorem proposed_yes_iff (s : Structure) (m : Measured) :
    (proposed.decide s m).isRecommended = true ↔
      ∀ k, proposed.category s m k = .accepted ∨ proposed.category s m k = .partlyAccepted := by
  have key : (proposed.decide s m).isRecommended = true ↔
      ¬ proposed.Some s m .notAccepted ∧ ¬ proposed.Some s m .notEvaluated := by
    unfold Policy.decide
    (repeat' split) <;>
      simp_all [Decision.isRecommended, proposed]
  rw [key, Policy.some_iff, Policy.some_iff]
  constructor
  · rintro ⟨h1, h2⟩ k
    cases h : proposed.category s m k
    · simp
    · simp
    · exact absurd ⟨k, h⟩ h1
    · exact absurd ⟨k, h⟩ h2
  · intro h
    constructor <;> rintro ⟨k, hk⟩ <;> have := h k <;> simp_all

/-- Unqualified "Recommended" means that all five measures are fully accepted. -/
theorem proposed_recommended_iff (s : Structure) (m : Measured) :
    proposed.decide s m = .recommended ↔ ∀ k, proposed.category s m k = .accepted := by
  have key : proposed.decide s m = .recommended ↔ ¬ proposed.Some s m .notAccepted ∧
      ¬ proposed.Some s m .notEvaluated ∧ ¬ proposed.Some s m .partlyAccepted := by
    unfold Policy.decide
    (repeat' split) <;> simp_all [proposed]
  rw [key, Policy.some_iff, Policy.some_iff, Policy.some_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩ k
    cases h : proposed.category s m k
    · rfl
    · exact absurd ⟨k, h⟩ h3
    · exact absurd ⟨k, h⟩ h1
    · exact absurd ⟨k, h⟩ h2
  · intro h
    refine ⟨?_, ?_, ?_⟩ <;> rintro ⟨k, hk⟩ <;> have := h k <;> simp_all

/-! ## Missing data -/

/-- `m'` agrees with `m` wherever `m` has a value. -/
structure Fills (m m' : Measured) : Prop where
  slope : m.slope = .missing ∨ m'.slope = m.slope
  catchment : m.catchment = .missing ∨ m'.catchment = m.catchment
  order : m.order = none ∨ m'.order = m.order
  distance : m.distance = .missing ∨ m'.distance = m.distance
  cover : m.cover = none ∨ m'.cover = m.cover

theorem proposed_reason_stable {s : Structure} {m m' : Measured} (h : Fills m m')
    (k : Measure) (hk : proposed.category s m k ≠ .notEvaluated) :
    proposed.category s m' k = proposed.category s m k := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  unfold Policy.category at *
  cases k
  · rcases h1 with e | e
    · simp [Policy.reason, e, Policy.prepare, proposed, classifyReading, Reason.category] at hk
    · simp only [Policy.reason, e]
  · rcases h2 with e | e
    · simp [Policy.reason, e, Policy.prepare, proposed, classifyReading, Reason.category] at hk
    · simp only [Policy.reason, e]
  · rcases h3 with e | e
    · simp [Policy.reason, e, Policy.prepareOrder, proposed, Reason.category] at hk
    · simp only [Policy.reason, e]
  · rcases h4 with e | e
    · simp [Policy.reason, e, Policy.prepare, proposed, classifyReading, Reason.category] at hk
    · simp only [Policy.reason, e]
  · rcases h5 with e | e
    · simp [Policy.reason, e, Reason.category] at hk
    · simp only [Policy.reason, e]

/-- In the proposal, a decision once given stands: supplying missing values never changes it.
`written_overturned` in `Calc.Examples` shows that this fails for the description. -/
theorem proposed_decision_stable {s : Structure} {m m' : Measured} (h : Fills m m')
    (hd : proposed.decide s m ≠ .cannotDecide) :
    proposed.decide s m' = proposed.decide s m := by
  by_cases hn : ∃ k, proposed.category s m k = .notAccepted
  · obtain ⟨k, hk⟩ := hn
    rw [notRecommended_iff.mpr ⟨k, hk⟩, notRecommended_iff]
    exact ⟨k, by rw [proposed_reason_stable h k (by simp [hk]), hk]⟩
  · have he : ∀ k, proposed.category s m k ≠ .notEvaluated := by
      intro k hk
      apply hd
      have a : ¬ proposed.Some s m .notAccepted := by rwa [Policy.some_iff]
      have b : proposed.Some s m .notEvaluated := Policy.some_iff.mpr ⟨k, hk⟩
      unfold Policy.decide
      rw [if_neg a, if_pos ⟨rfl, b⟩]
    have hc : proposed.category s m' = proposed.category s m :=
      funext fun k => proposed_reason_stable h k (he k)
    have hs : ∀ c, proposed.Some s m' c ↔ proposed.Some s m c := fun c => by
      unfold Policy.Some; rw [hc]
    unfold Policy.decide
    simp only [hs]

/-! ## The whole calculation -/

/-- A structure name is known exactly when it is the name of that structure. -/
theorem structure_ofName {t : String} {s : Structure} :
    Structure.ofName t = some s ↔ s.name = t := by
  constructor
  · intro h
    simpa using List.find?_some h
  · rintro rfl
    cases s <;> decide +kernel

/-- A report is given exactly when the input is complete and valid, the structure has rules
and the maps are available; its content is then `Policy.report`. -/
theorem check_ok_iff {p : Policy} {r : Request} {maps : Option Maps} {rep : Report} :
    check p r maps = .ok rep ↔ ∃ lat lon s ms, r.latitude = .degrees lat ∧
      r.longitude = .degrees lon ∧ r.structureType = some s.name ∧ maps = some ms ∧
      (p.checksCoordinates = true → OnEarth lat lon) ∧
      rep = p.report lat lon s r.landCover ms := by
  constructor
  · intro h
    unfold check at h
    split at h <;> try (simp at h; done)
    rename_i lat lon t h1 h2 h3
    split at h
    · simp at h
    · rename_i hc
      split at h
      · simp at h
      · simp at h
      · rename_i s ms hs
        injection h with h
        refine ⟨lat, lon, s, ms, h1, h2, ?_, rfl, ?_, h.symm⟩
        · rw [h3, structure_ofName.mp hs]
        · intro hp
          exact Classical.byContradiction fun hn => hc ⟨hp, hn⟩
  · rintro ⟨lat, lon, s, ms, h1, h2, h3, rfl, h4, rfl⟩
    unfold check
    rw [h1, h2, h3]
    have : ¬ (p.checksCoordinates = true ∧ ¬ OnEarth lat lon) := fun ⟨a, b⟩ => b (h4 a)
    simp only [if_neg this, structure_ofName.mpr rfl]

/-- The yes/no answer of a report agrees with its assessments. -/
theorem report_no_of_failure {p : Policy} {r : Request} {maps : Option Maps} {rep : Report}
    (h : check p r maps = .ok rep) (a : Assessment) (ha : a ∈ rep.assessments)
    (hc : a.category = .notAccepted) :
    rep.decision = .notRecommended ∧ rep.isRecommended = false := by
  obtain ⟨lat, lon, s, ms, _, _, _, _, _, rfl⟩ := check_ok_iff.mp h
  simp only [Policy.report, List.mem_map] at ha ⊢
  obtain ⟨k, _, rfl⟩ := ha
  have := notRecommended_iff.mpr ⟨k, hc⟩
  rw [this]; exact ⟨rfl, rfl⟩

end SiteCheck
