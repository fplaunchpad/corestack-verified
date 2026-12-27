import Envspec.ClassArea
import Envspec.Cropping
import Envspec.Water

/-! # Change of land cover between two periods of three years

Each pixel has a class of land for each year of a record, or none. A theme such
as loss of trees sorts the classes into groups, takes one group for the first
three years and one for the last three, and names the change from one to the
other. The first part states this without code numbers. The second repeats
`native/change/change_spec.ml`, compared by `native/change/copies.py`, and proves that both say the
same. The third asks what the areas mean. -/

namespace Envspec.Change

/-! ## The rule -/

/-- Classes of the land cover map. `unsureCrop` is cropland whose season is not known. -/
inductive Cover
  | builtUp | kharifWater | rabiWater | zaidWater | unsureCrop | trees | barren
  | kharifCrop | otherCrop | doubleCrop | tripleCrop | shrub | plantation
deriving DecidableEq, Repr

inductive Theme | urbanisation | farmlandLoss | treeLoss | treeGain | cropsPerYear | shrubChange
deriving DecidableEq, Repr

/-- The kinds of land that the themes tell apart. `green` is trees or crops, `open_` is
    barren or shrub. -/
inductive Group
  | builtUp | water | green | open_ | trees | crops | barren | shrub | oneCrop | twoCrops | threeCrops
deriving DecidableEq, Repr

/-- The group of a class. No theme has a group for `unsureCrop`. -/
def group : Theme → Cover → Option Group
  | _, .builtUp => some .builtUp
  | _, .kharifWater | _, .rabiWater | _, .zaidWater => some .water
  | _, .unsureCrop => none
  | .urbanisation, .barren | .urbanisation, .shrub => some .open_
  | .urbanisation, _ => some .green
  | _, .trees | _, .plantation => some .trees
  | _, .barren => some .barren
  | _, .shrub => some .shrub
  | .cropsPerYear, .kharifCrop | .cropsPerYear, .otherCrop => some .oneCrop
  | .cropsPerYear, .doubleCrop => some .twoCrops
  | .cropsPerYear, .tripleCrop => some .threeCrops
  | _, _ => some .crops

/-- The groups of a theme. When the years do not agree, an earlier one wins. -/
def order : Theme → List Group
  | .urbanisation => [.builtUp, .water, .green, .open_]
  | .farmlandLoss => [.builtUp, .water, .crops, .trees, .barren, .shrub]
  | .treeLoss | .treeGain => [.builtUp, .water, .trees, .crops, .barren, .shrub]
  | .cropsPerYear => [.builtUp, .water, .trees, .barren, .oneCrop, .twoCrops, .threeCrops, .shrub]
  | .shrubChange => [.builtUp, .water, .trees, .barren, .crops, .shrub]

/-- The value of at least two years. If there is none, the first in the order that
    occurs in any year. Missing when no year has data. -/
def usualBy [DecidableEq α] (order : List α) (years : List (Option α)) : Option α :=
  (order.find? fun g => 2 ≤ years.count (some g)).or (order.find? fun g => 1 ≤ years.count (some g))

/-- A class for each year, or none. -/
abbrev Years := List (Option Cover)

def groups (t : Theme) (h : Years) : List (Option Group) := h.map (·.bind (group t))

/-- The one group that stands for a period. -/
def usual (t : Theme) (h : Years) : Option Group := usualBy (order t) (groups t h)

def early (h : Years) : Years := h.take 3
def late (h : Years) : Years := h.drop (h.length - 3)

structure Transition where
  before : Group
  after : Group
deriving DecidableEq, Repr

infix:50 " ⟶ " => Transition.mk

/-- The transitions that a theme counts. -/
def listed : Theme → List Transition
  | .urbanisation => [.builtUp ⟶ .builtUp, .water ⟶ .builtUp, .green ⟶ .builtUp, .open_ ⟶ .builtUp]
  | .farmlandLoss => [.crops ⟶ .crops, .crops ⟶ .builtUp, .crops ⟶ .barren, .crops ⟶ .shrub]
  | .treeLoss => [.trees ⟶ .trees, .trees ⟶ .builtUp, .trees ⟶ .crops, .trees ⟶ .barren, .trees ⟶ .shrub]
  | .treeGain => [.trees ⟶ .trees, .builtUp ⟶ .trees, .crops ⟶ .trees, .barren ⟶ .trees, .shrub ⟶ .trees]
  | .cropsPerYear => [.twoCrops ⟶ .oneCrop, .threeCrops ⟶ .oneCrop, .threeCrops ⟶ .twoCrops,
      .oneCrop ⟶ .twoCrops, .oneCrop ⟶ .threeCrops, .twoCrops ⟶ .threeCrops,
      .oneCrop ⟶ .oneCrop, .twoCrops ⟶ .twoCrops, .threeCrops ⟶ .threeCrops]
  | .shrubChange => [.shrub ⟶ .shrub, .shrub ⟶ .crops, .shrub ⟶ .trees, .shrub ⟶ .builtUp,
      .shrub ⟶ .water, .shrub ⟶ .barren]

inductive Outcome
  | outside
  | noData
  | notCounted
  | counted (c : Transition)
deriving DecidableEq, Repr

/-- What a theme says about one group before and one after. -/
def judge (t : Theme) : Option Group → Option Group → Outcome
  | some b, some a => if (b ⟶ a) ∈ listed t then .counted (b ⟶ a) else .notCounted
  | _, _ => .noData

/-- What a theme says about a pixel. -/
def outcome (t : Theme) (inside : Bool) (h : Years) : Outcome :=
  if inside then judge t (usual t (early h)) (usual t (late h)) else .outside

/-! ## The rule in numbers -/

namespace Numbers

/-! The text of `change_spec.ml`. -/

def group (theme kind : Int) : Int :=
  let trees : Bool := kind = 6 || kind = 13
  let crops : Bool := 8 ≤ kind && kind ≤ 11
  if kind = 1 then 1
  else if 2 ≤ kind && kind ≤ 4 then 2
  else if theme = 0 then
    (if trees || crops then 3 else if kind = 7 || kind = 12 then 4 else 0)
  else if theme = 1 then
    (if crops then 3 else if trees then 4 else if kind = 7 then 5 else if kind = 12 then 6 else 0)
  else if theme = 2 || theme = 3 then
    (if trees then 3 else if crops then 4 else if kind = 7 then 5 else if kind = 12 then 6 else 0)
  else if theme = 4 then
    (if trees then 3 else if kind = 7 then 4 else if kind = 8 || kind = 9 then 5
     else if kind = 10 then 6 else if kind = 11 then 7 else if kind = 12 then 8 else 0)
  else if theme = 5 then
    (if trees then 3 else if kind = 7 then 4 else if crops then 5 else if kind = 12 then 6 else 0)
  else 0

def lower (a b : Int) : Int :=
  if a ≤ 0 then b else if b ≤ 0 then a else if a ≤ b then a else b

def usual (a b c : Int) : Int :=
  if 0 < a && (a = b || a = c) then a
  else if 0 < b && b = c then b
  else lower (lower a b) c

def change (theme before after : Int) : Int :=
  if theme = 0 then (if after = 1 && 1 ≤ before && before ≤ 4 then before else 0)
  else if theme = 1 then
    (if before ≠ 3 then 0
     else if after = 3 then 1 else if after = 1 then 2 else if after = 5 then 3
     else if after = 6 then 4 else 0)
  else if theme = 2 then
    (if before ≠ 3 then 0
     else if after = 3 then 1 else if after = 1 then 2 else if after = 4 then 3
     else if after = 5 then 4 else if after = 6 then 5 else 0)
  else if theme = 3 then
    (if after ≠ 3 then 0
     else if before = 3 then 1 else if before = 1 then 2 else if before = 4 then 3
     else if before = 5 then 4 else if before = 6 then 5 else 0)
  else if theme = 4 then
    (if before = 6 && after = 5 then 1 else if before = 7 && after = 5 then 2
     else if before = 7 && after = 6 then 3 else if before = 5 && after = 6 then 4
     else if before = 5 && after = 7 then 5 else if before = 6 && after = 7 then 6
     else if before = 5 && after = 5 then 7 else if before = 6 && after = 6 then 8
     else if before = 7 && after = 7 then 9 else 0)
  else if theme = 5 then
    (if before ≠ 6 then 0
     else if after = 6 then 1 else if after = 5 then 2 else if after = 3 then 3
     else if after = 1 then 4 else if after = 2 then 5 else if after = 4 then 6 else 0)
  else 0

def code (theme : Int) (inside : Bool) (a b c d e f : Int) : Int :=
  if inside then
    let before := usual (group theme a) (group theme b) (group theme c)
    let after := usual (group theme d) (group theme e) (group theme f)
    if before = 0 || after = 0 then 14
    else if change theme before after = 0 then 10
    else change theme before after
  else 15

end Numbers

/-! ## Both say the same -/

def Theme.number : Theme → Int
  | urbanisation => 0 | farmlandLoss => 1 | treeLoss => 2 | treeGain => 3 | cropsPerYear => 4 | shrubChange => 5

def Cover.number : Cover → Nat
  | builtUp => 1 | kharifWater => 2 | rabiWater => 3 | zaidWater => 4 | unsureCrop => 5 | trees => 6
  | barren => 7 | kharifCrop => 8 | otherCrop => 9 | doubleCrop => 10 | tripleCrop => 11 | shrub => 12
  | plantation => 13

def covers : List Cover := [.builtUp, .kharifWater, .rabiWater, .zaidWater, .unsureCrop, .trees, .barren,
  .kharifCrop, .otherCrop, .doubleCrop, .tripleCrop, .shrub, .plantation]

/-- The class with this number, if there is one. -/
def read (k : Int) : Option Cover := covers.find? fun c => (c.number : Int) = k

/-- The number of a group is its place in the order. 0 is no data. -/
def place (t : Theme) : Option Group → Int
  | none => 0
  | some g => (order t).idxOf g + 1

/-- The number of an outcome, on the map and in the areas. -/
def Outcome.number (t : Theme) : Outcome → Nat
  | outside => 15
  | noData => 14
  | notCounted => 10
  | counted c => (listed t).idxOf c + 1

/-- Water is what the library calls water. -/
theorem group_water (t : Theme) (c : Cover) :
    group t c = some .water ↔ Water.wet c.number = true := by
  cases t <;> cases c <;> decide

/-- Crops a year are those of the cropping intensity. -/
theorem group_crops (c : Cover) :
    (group .cropsPerYear c = some .oneCrop ↔ Cropping.crops c.number = 1) ∧
    (group .cropsPerYear c = some .twoCrops ↔ Cropping.crops c.number = 2) ∧
    (group .cropsPerYear c = some .threeCrops ↔ Cropping.crops c.number = 3) ∧
    (group .farmlandLoss c = some .crops ↔ 0 < Cropping.crops c.number) := by
  cases c <;> decide

theorem group_mem (t : Theme) (c : Option Cover) :
    c.bind (group t) ∈ none :: (order t).map some := by
  cases c with
  | none => simp
  | some c => cases t <;> cases c <;> decide

theorem group_eq (t : Theme) (k : Int) :
    Numbers.group t.number k = place t ((read k).bind (group t)) := by
  by_cases h : 1 ≤ k ∧ k ≤ 13
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ k)
    have : ∀ t, ∀ n : Fin 14, Numbers.group t.number (n.val : Int) = place t ((read n.val).bind (group t)) := by
      intro t; cases t <;> decide +kernel
    exact this t ⟨n, by omega⟩
  · have hr : read k = none := by
      simp only [read, List.find?_eq_none, decide_eq_true_eq]
      intro c _; cases c <;> simp only [Cover.number] <;> omega
    rw [hr]
    have h1 : k ≠ 1 := by omega
    have h6 : k ≠ 6 := by omega
    have h7 : k ≠ 7 := by omega
    have h8 : k ≠ 8 := by omega
    have h9 : k ≠ 9 := by omega
    have h10 : k ≠ 10 := by omega
    have h11 : k ≠ 11 := by omega
    have h12 : k ≠ 12 := by omega
    have h13 : k ≠ 13 := by omega
    have hw : ¬(2 ≤ k ∧ k ≤ 4) := by omega
    have hc : ¬(8 ≤ k ∧ k ≤ 11) := by omega
    simp [Numbers.group, place, h1, h6, h7, h8, h9, h10, h11, h12, h13, hw, hc]

theorem usual_eq (t : Theme) (x y z : Option Cover) :
    Numbers.usual (place t (x.bind (group t))) (place t (y.bind (group t))) (place t (z.bind (group t)))
      = place t (usual t [x, y, z]) := by
  have key : ∀ t, ∀ a ∈ none :: (order t).map some, ∀ b ∈ none :: (order t).map some,
      ∀ c ∈ none :: (order t).map some,
      Numbers.usual (place t a) (place t b) (place t c) = place t (usualBy (order t) [a, b, c]) := by
    intro t; cases t <;> decide +kernel
  exact key t _ (group_mem t x) _ (group_mem t y) _ (group_mem t z)

theorem usualBy_mem [DecidableEq α] (order : List α) (ys : List (Option α)) (g : α)
    (h : usualBy order ys = some g) : g ∈ order := by
  unfold usualBy at h
  rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩ <;> exact List.mem_of_find?_eq_some h

theorem usual_mem (t : Theme) (h : Years) : usual t h ∈ none :: (order t).map some := by
  cases e : usual t h with
  | none => simp
  | some g => simpa using usualBy_mem _ _ g e

/-- The numbers of the two rules agree on every pixel, for any whole numbers as classes. -/
theorem code_eq (t : Theme) (inside : Bool) (a b c d e f : Int) :
    Numbers.code t.number inside a b c d e f
      = (outcome t inside [read a, read b, read c, read d, read e, read f]).number t := by
  have key : ∀ t, ∀ x ∈ none :: (order t).map some, ∀ y ∈ none :: (order t).map some,
      (if place t x = 0 || place t y = 0 then 14
       else if Numbers.change t.number (place t x) (place t y) = 0 then 10
       else Numbers.change t.number (place t x) (place t y)) = (((judge t x y).number t : Nat) : Int) := by
    intro t; cases t <;> decide +kernel
  cases inside with
  | false => rfl
  | true =>
    simp only [Numbers.code, group_eq, usual_eq]
    exact key t _ (usual_mem t _) _ (usual_mem t _)

/-- The same for the codes 0 to 15 that a map can hold. -/
theorem code_eq_on_map (t : Theme) (inside : Bool) (a b c d e f : Fin 16) :
    Numbers.code t.number inside a.val b.val c.val d.val e.val f.val
      = (outcome t inside [read a.val, read b.val, read c.val, read d.val, read e.val, read f.val]).number t :=
  code_eq t inside _ _ _ _ _ _

/-! ## Years that agree -/

theorem count_two [BEq β] [LawfulBEq β] (x y : β) (h : x ≠ y) (l : List β) : l.count x + l.count y ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.count_cons, List.length_cons, beq_iff_eq]
    split <;> split <;> first | omega | (exfalso; apply h; simp_all)

/-- A value that at least two of three years have is the usual one, whatever the order. -/
theorem usualBy_of_two [DecidableEq α] (order : List α) (ys : List (Option α)) (g : α)
    (hl : ys.length ≤ 3) (hg : g ∈ order) (h : 2 ≤ ys.count (some g)) : usualBy order ys = some g := by
  have hs : (order.find? fun g => 2 ≤ ys.count (some g)) = some g := by
    cases e : order.find? fun g => decide (2 ≤ ys.count (some g)) with
    | none =>
      have := List.find?_eq_none.mp e g hg
      simp [h] at this
    | some g' =>
      have h' := List.find?_some e
      simp only [decide_eq_true_eq] at h'
      by_cases hne : g' = g
      · rw [hne]
      · have := count_two (some g') (some g) (by simpa using hne) ys
        omega
  simp [usualBy, hs]

/-- The order of the years inside a period does not matter. -/
theorem usual_perm (t : Theme) (h k : Years) (p : h.Perm k) : usual t h = usual t k := by
  have q : (groups t h).Perm (groups t k) := p.map _
  simp only [usual, usualBy, q.count_eq]

/-- One wrong year among three equal ones changes nothing. -/
theorem one_wrong_year (t : Theme) (c : Cover) (y : Option Cover) (i : Nat) (hc : group t c ≠ none) :
    usual t ([some c, some c, some c].set i y) = usual t [some c, some c, some c] := by
  cases e : group t c with
  | none => exact absurd e hc
  | some g =>
    have hg : g ∈ order t := by
      have := group_mem t (some c); simpa [e] using this
    have h3 : usual t [some c, some c, some c] = some g :=
      usualBy_of_two _ _ g (by simp [groups]) hg (by simp [groups, e])
    rw [h3]
    refine usualBy_of_two _ _ g (by simp [groups]) hg ?_
    match i with
    | 0 => simp [groups, e, List.count_cons]
    | 1 => simp [groups, e, List.count_cons]
    | 2 => simp [groups, e, List.count_cons]
    | n + 3 => simp [groups, e]

/-! ## Years that do not agree -/

/-- With three different values, each of them wins under some order. -/
theorem tie_is_the_order [DecidableEq α] (order : List α) (x y z g : α)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hg : g = x ∨ g = y ∨ g = z) :
    usualBy (g :: order) [some x, some y, some z] = some g := by
  have none2 : ((g :: order).find? fun v => decide (2 ≤ [some x, some y, some z].count (some v))) = none := by
    rw [List.find?_eq_none]
    intro v _
    simp only [List.count_cons, List.count_nil, beq_iff_eq, Option.some.injEq, decide_eq_true_eq]
    split <;> split <;> split <;> first | omega | (exfalso; simp_all)
  have one : 1 ≤ [some x, some y, some z].count (some g) :=
    List.one_le_count_iff.mpr (by rcases hg with h | h | h <;> simp [h])
  rw [usualBy, none2, Option.none_or]
  exact List.find?_cons_of_pos (by simpa using one)

/-- Refuted: the numbers of the groups are only names. Crops, trees and barren land in
    three years are crops when crops have the lower number and trees when trees have. -/
theorem numbering_matters :
    usualBy [.builtUp, .water, .crops, .trees, .barren, .shrub] [some .crops, some .trees, some .barren]
        = some Group.crops ∧
    usualBy [.builtUp, .water, .trees, .crops, .barren, .shrub] [some .crops, some .trees, some .barren]
        = some Group.trees := by decide

/-- Four themes sort the classes in the same way. Only their orders differ. -/
theorem same_groups (c : Cover) : group .farmlandLoss c = group .treeLoss c ∧
    group .treeGain c = group .treeLoss c ∧ group .shrubChange c = group .treeLoss c := by
  cases c <;> decide

/-- So these four agree on a period in which two years have the same group. -/
theorem themes_agree (h : Years) (g : Group) (hl : h.length ≤ 3)
    (h2 : 2 ≤ (groups .treeLoss h).count (some g)) :
    usual .treeLoss h = some g ∧ usual .treeGain h = some g ∧
    usual .farmlandLoss h = some g ∧ usual .shrubChange h = some g := by
  have eq : ∀ t, (∀ c, group t c = group .treeLoss c) → groups t h = groups .treeLoss h := by
    intro t ht; simp only [groups, funext ht]
  have e1 := eq .farmlandLoss fun c => (same_groups c).1
  have e2 := eq .treeGain fun c => (same_groups c).2.1
  have e3 := eq .shrubChange fun c => (same_groups c).2.2
  have mem : g ∈ order .treeLoss := by
    have : some g ∈ groups .treeLoss h := List.one_le_count_iff.mp (by omega)
    obtain ⟨c, _, hc⟩ := List.mem_map.mp this
    have := group_mem .treeLoss c
    rw [hc] at this; simpa using this
  have all : ∀ g ∈ order .treeLoss, g ∈ order .treeGain ∧ g ∈ order .farmlandLoss ∧ g ∈ order .shrubChange := by
    decide
  have hl' : ∀ t, (groups t h).length ≤ 3 := by intro t; simpa [groups] using hl
  exact ⟨usualBy_of_two _ _ g (hl' _) mem h2,
    usualBy_of_two _ _ g (hl' _) (all g mem).1 (by rw [e2]; exact h2),
    usualBy_of_two _ _ g (hl' _) (all g mem).2.1 (by rw [e1]; exact h2),
    usualBy_of_two _ _ g (hl' _) (all g mem).2.2 (by rw [e3]; exact h2)⟩

/-! ## Two themes about one pixel -/

/-- Refuted: the themes agree about a pixel. One crop, trees and barren land in the first
    three years and one crop in the last three: farmland that stayed, and also trees that
    became farmland. -/
theorem stayed_and_cleared :
    let h : Years := [some .kharifCrop, some .trees, some .barren, some .kharifCrop, some .kharifCrop, some .kharifCrop]
    outcome .farmlandLoss true h = .counted (.crops ⟶ .crops) ∧
    outcome .treeLoss true h = .counted (.trees ⟶ .crops) := by decide

/-- Refuted: a pixel is lost at most once. With barren land in the last three years the
    same start is a loss of farmland and a loss of trees. -/
theorem lost_twice :
    let h : Years := [some .kharifCrop, some .trees, some .barren, some .barren, some .barren, some .barren]
    outcome .farmlandLoss true h = .counted (.crops ⟶ .barren) ∧
    outcome .treeLoss true h = .counted (.trees ⟶ .barren) := by decide

/-- Refuted: the themes agree on what the land was. Barren land, shrub and one crop in three
    years: farmland for the theme on trees, barren for those on shrub and on crops a year,
    and open land for the one on built-up land. -/
theorem three_befores :
    let h : Years := [some .barren, some .shrub, some .kharifCrop]
    usual .treeLoss h = some .crops ∧ usual .shrubChange h = some .barren ∧
    usual .urbanisation h = some .open_ ∧ usual .cropsPerYear h = some .barren := by decide

theorem judge_counted (t : Theme) (b a : Option Group) (c : Transition) :
    judge t b a = .counted c ↔ b = some c.before ∧ a = some c.after ∧ c ∈ listed t := by
  obtain ⟨x, y⟩ := c
  cases b <;> cases a <;> simp only [judge, reduceCtorEq, false_and, and_false, Option.some.injEq]
  split
  · simp only [Outcome.counted.injEq, Transition.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl, by assumption⟩
    · rintro ⟨rfl, rfl, _⟩; exact ⟨rfl, rfl⟩
  · simp only [reduceCtorEq, false_iff]
    rintro ⟨rfl, rfl, _⟩; contradiction

theorem outcome_counted (t : Theme) (inside : Bool) (h : Years) (c : Transition) :
    outcome t inside h = .counted c ↔
      inside = true ∧ usual t (early h) = some c.before ∧ usual t (late h) = some c.after ∧ c ∈ listed t := by
  cases inside <;> simp [outcome, judge_counted]

/-- If two of the first three years agree, no pixel is a loss of farmland and of trees. -/
theorem lost_once (h : Years) (g x y : Group) (h2 : 2 ≤ (groups .treeLoss (early h)).count (some g))
    (hf : outcome .farmlandLoss true h = .counted (.crops ⟶ x)) :
    outcome .treeLoss true h ≠ .counted (.trees ⟶ y) := by
  intro ht
  have a := themes_agree (early h) g (by simp only [early, List.length_take]; omega) h2
  have f := ((outcome_counted _ _ _ _).mp hf).2.1
  have t := ((outcome_counted _ _ _ _).mp ht).2.1
  rw [a.2.2.1] at f; rw [a.1] at t
  simp only [Option.some.injEq] at f t
  rw [f] at t; exact absurd t (by decide)

theorem usual_gain (h : Years) : usual .treeGain h = usual .treeLoss h := by
  have : group .treeGain = group .treeLoss := funext fun c => (same_groups c).2.1
  simp only [usual, groups, this, order]

/-- No pixel has both lost and gained trees. -/
theorem lost_or_gained (h : Years) (x y : Group) (hx : x ≠ .trees)
    (hl : outcome .treeLoss true h = .counted (.trees ⟶ x)) :
    outcome .treeGain true h ≠ .counted (y ⟶ .trees) := by
  intro hg
  have a := ((outcome_counted _ _ _ _).mp hl).2.2.1
  have b := ((outcome_counted _ _ _ _).mp hg).2.2.1
  rw [usual_gain, a] at b
  exact hx (Option.some.inj b)

/-- Trees that stayed are the same pixels in both themes. -/
theorem stayed_in_both (inside : Bool) (h : Years) :
    outcome .treeLoss inside h = .counted (.trees ⟶ .trees) ↔
    outcome .treeGain inside h = .counted (.trees ⟶ .trees) := by
  rw [outcome_counted, outcome_counted, usual_gain, usual_gain]
  simp [listed]

/-- Gain is loss with the two periods exchanged. -/
theorem gain_is_loss_reversed (a b c d e f : Option Cover) (g : Group) :
    outcome .treeGain true [d, e, f, a, b, c] = .counted (g ⟶ .trees) ↔
    outcome .treeLoss true [a, b, c, d, e, f] = .counted (.trees ⟶ g) := by
  have m : (g ⟶ .trees) ∈ listed .treeGain ↔ (Group.trees ⟶ g) ∈ listed .treeLoss := by
    cases g <;> decide
  rw [outcome_counted, outcome_counted, usual_gain, usual_gain, m]
  simp only [early, late, List.take, List.drop, List.length_cons, List.length_nil]
  constructor
  · rintro ⟨h, p, q, r⟩; exact ⟨h, q, p, r⟩
  · rintro ⟨h, p, q, r⟩; exact ⟨h, q, p, r⟩

/-! ## One doubtful year -/

/-- Refuted: one year cannot make a change. Two years of trees and one of shrub, then trees:
    if the second year is read as shrub, trees that stayed become a gain from shrub. -/
theorem one_year_makes_a_change :
    outcome .treeGain true [some .trees, some .trees, some .shrub, some .trees, some .trees, some .trees]
      = .counted (.trees ⟶ .trees) ∧
    outcome .treeGain true [some .trees, some .shrub, some .shrub, some .trees, some .trees, some .trees]
      = .counted (.shrub ⟶ .trees) := by decide

/-- Refuted: a period without two clear years is left out. Trees in every year that was
    seen, except one doubtful year of barren land with two years missing beside it. -/
theorem one_year_alone_makes_a_change :
    outcome .treeLoss true [some .trees, some .trees, some .trees, none, none, some .barren]
      = .counted (.trees ⟶ .barren) := by decide

/-- Refuted: a missing year only makes the answer missing. Two years of trees and one of
    crops are trees. Without one year of trees they are crops for the theme on farmland. -/
theorem missing_year_turns_trees_to_crops :
    usual .farmlandLoss [some .trees, some .trees, some .kharifCrop] = some .trees ∧
    usual .farmlandLoss [some .trees, none, some .kharifCrop] = some .crops := by decide

/-- Refuted: farmland is never left out for want of data. Six years of cropland with an
    unknown season have no data in any theme. -/
theorem unsure_crop_is_no_data (t : Theme) :
    outcome t true (List.replicate 6 (some .unsureCrop)) = .noData := by cases t <;> decide

/-! ## Groups first or classes first -/

/-- The other way round: one class for the period, then its group. -/
def classFirst (t : Theme) (order : List Cover) (h : Years) : Option Group := (usualBy order h).bind (group t)

/-- Both ways agree when two years have the same class. -/
theorem class_first_same (t : Theme) (ord : List Cover) (h : Years) (c : Cover) (hl : h.length ≤ 3)
    (hc : c ∈ ord) (hg : group t c ≠ none) (h2 : 2 ≤ h.count (some c)) :
    classFirst t ord h = usual t h := by
  rw [classFirst, usualBy_of_two ord h c hl hc h2]
  cases e : group t c with
  | none => exact absurd e hg
  | some g =>
    have hm : g ∈ order t := by have := group_mem t (some c); simpa [e] using this
    have hn : 2 ≤ (groups t h).count (some g) := by
      have : h.count (some c) ≤ (h.map (·.bind (group t))).count ((some c).bind (group t)) :=
        List.count_le_count_map (f := fun y : Option Cover => y.bind (group t)) (x := some c)
      simp only [Option.bind_some, e] at this
      exact Nat.le_trans h2 this
    rw [usual, usualBy_of_two _ _ g (by simpa [groups] using hl) hm hn, Option.bind_some, e]

theorem find_narrow (p q : α → Bool) (l : List α) (x : α) (h : l.find? p = some x) (hq : q x = true)
    (hpq : ∀ a, q a = true → p a = true) : l.find? q = some x := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases ha : p a = true
    · rw [List.find?_cons_of_pos ha] at h
      obtain rfl := Option.some.inj h
      exact List.find?_cons_of_pos hq
    · rw [List.find?_cons_of_neg ha] at h
      rw [List.find?_cons_of_neg fun h => ha (hpq a h)]
      exact ih h

/-- Refuted: the way round does not matter. No order of the classes gives the group rule
    for trees. Two kinds of crops beside trees or plantation, and trees and plantation
    beside crops, ask for opposite orders. -/
theorem no_class_order (ord : List Cover) : ∃ h : Years, h.length = 3 ∧ classFirst .treeLoss ord h ≠ usual .treeLoss h := by
  let four : Cover → Bool := fun c => c = .trees || c = .plantation || c = .kharifCrop || c = .doubleCrop
  -- the class that wins a tie of three is the first of the four in the order, if it takes part
  have tie : ∀ (h : Years) (x : Cover), ord.find? four = some x →
      (∀ c, ¬ 2 ≤ h.count (some c)) → 1 ≤ h.count (some x) →
      (∀ c, 1 ≤ h.count (some c) → four c = true) → usualBy ord h = some x := by
    intro h x hx n2 h1 h4
    have : (ord.find? fun g => decide (2 ≤ h.count (some g))) = none :=
      List.find?_eq_none.mpr fun c _ => by simpa using n2 c
    rw [usualBy, this, Option.none_or]
    exact find_narrow four _ ord x hx (by simpa using h1) fun a ha => h4 a (by simpa using ha)
  cases e : ord.find? four with
  | none =>
    refine ⟨[some .trees, some .kharifCrop, some .doubleCrop], rfl, ?_⟩
    have no := List.find?_eq_none.mp e
    have : usualBy ord [some .trees, some .kharifCrop, some .doubleCrop] = none := by
      cases u : usualBy ord [some Cover.trees, some .kharifCrop, some .doubleCrop] with
      | none => rfl
      | some c =>
        have hm := no c (usualBy_mem _ _ c u)
        unfold usualBy at u
        rcases Option.or_eq_some_iff.mp u with u | ⟨_, u⟩ <;> have := List.find?_some u <;>
          revert this hm <;> cases c <;> decide
    rw [classFirst, this]; decide
  | some x =>
    have hx := List.find?_some e
    have cases4 : x = .trees ∨ x = .plantation ∨ x = .kharifCrop ∨ x = .doubleCrop := by
      revert hx; cases x <;> decide
    rcases cases4 with rfl | rfl | rfl | rfl
    · refine ⟨[some .trees, some .kharifCrop, some .doubleCrop], rfl, ?_⟩
      rw [classFirst, tie _ _ e (by intro c; cases c <;> decide) (by decide) (by intro c; cases c <;> decide)]; decide
    · refine ⟨[some .plantation, some .kharifCrop, some .doubleCrop], rfl, ?_⟩
      rw [classFirst, tie _ _ e (by intro c; cases c <;> decide) (by decide) (by intro c; cases c <;> decide)]; decide
    · refine ⟨[some .trees, some .plantation, some .kharifCrop], rfl, ?_⟩
      rw [classFirst, tie _ _ e (by intro c; cases c <;> decide) (by decide) (by intro c; cases c <;> decide)]; decide
    · refine ⟨[some .trees, some .plantation, some .doubleCrop], rfl, ?_⟩
      rw [classFirst, tie _ _ e (by intro c; cases c <;> decide) (by decide) (by intro c; cases c <;> decide)]; decide

/-! ## What the themes leave out -/

/-- The transitions between groups of the theme that meet `p` and are not counted. -/
def leftOut (t : Theme) (p : Transition → Bool) : List Transition :=
  ((order t).flatMap fun b => (order t).map fun a => b ⟶ a).filter fun c => p c && c ∉ listed t

/-- Loss of trees leaves out trees that became water, and loss of farmland also farmland
    that became trees. Gain of trees leaves out water that became trees. Change of shrub
    and new built-up land leave out nothing. Of land with crops before, or crops after,
    the theme on crops a year counts only land with crops both times. -/
theorem left_out :
    leftOut .treeLoss (·.before = .trees) = [.trees ⟶ .water] ∧
    leftOut .farmlandLoss (·.before = .crops) = [.crops ⟶ .water, .crops ⟶ .trees] ∧
    leftOut .treeGain (·.after = .trees) = [.water ⟶ .trees] ∧
    leftOut .shrubChange (·.before = .shrub) = [] ∧
    leftOut .urbanisation (·.after = .builtUp) = [] ∧
    leftOut .cropsPerYear (·.before = .oneCrop) = [.oneCrop ⟶ .builtUp, .oneCrop ⟶ .water,
      .oneCrop ⟶ .trees, .oneCrop ⟶ .barren, .oneCrop ⟶ .shrub] := by decide

/-- The two groups that new built-up land is told apart by. -/
def coarse : Group → Group
  | .trees | .crops => .green
  | .barren | .shrub => .open_
  | g => g

/-- Some theme counts this change between two of the six plain groups. -/
def someTheme (c : Transition) : Bool :=
  c ∈ listed .farmlandLoss || c ∈ listed .treeLoss || c ∈ listed .treeGain || c ∈ listed .shrubChange ||
  (coarse c.before ⟶ coarse c.after) ∈ listed .urbanisation

/-- Of the 30 changes between two of the six plain groups, 13 are in no theme: built-up
    land that became water, crops, barren or shrub, water that became anything but
    built-up, trees and crops that became water, and barren land that became water, crops
    or shrub. -/
theorem never_counted :
    (((order .treeLoss).flatMap fun b => (order .treeLoss).map fun a => b ⟶ a).filter
      fun c => c.before ≠ c.after && !someTheme c)
      = [.builtUp ⟶ .water, .builtUp ⟶ .crops, .builtUp ⟶ .barren, .builtUp ⟶ .shrub,
         .water ⟶ .trees, .water ⟶ .crops, .water ⟶ .barren, .water ⟶ .shrub,
         .trees ⟶ .water, .crops ⟶ .water,
         .barren ⟶ .water, .barren ⟶ .crops, .barren ⟶ .shrub] := by decide

/-! ## Areas -/

/-- Values that differ have areas that add up. -/
theorem areaOf_any [DecidableEq β] (f : α → β) (vs : List β) (h : vs.Nodup) (z : List (Pixel α)) :
    areaOf (fun a => vs.any fun v => decide (f a = v)) z = (vs.map fun v => areaOf (fun a => decide (f a = v)) z).sum := by
  induction vs with
  | nil =>
    simp only [List.any_nil, List.map_nil, List.sum_nil]
    induction z with
    | nil => rfl
    | cons x z ih => simp only [areaOf, ih]; grind
  | cons v vs ih =>
    have hv := List.nodup_cons.mp h
    simp only [List.any_cons, List.map_cons, List.sum_cons]
    rw [areaOf_or, ih hv.2]
    intro a ⟨h1, h2⟩
    simp only [decide_eq_true_eq, List.any_eq_true] at h1 h2
    obtain ⟨w, hw, e⟩ := h2
    exact hv.1 (h1 ▸ e ▸ hw)

/-- The land of a group before is the sum over what it was after, no data included. -/
theorem before_balance (t : Theme) (g : Group) (z : List (Pixel Years)) :
    areaOf (fun h => decide (usual t (early h) = some g)) z
      = ((none :: (order t).map some).map fun a =>
          areaOf (fun h => decide ((usual t (early h), usual t (late h)) = (some g, a))) z).sum := by
  have nd : ((none :: (order t).map some).map fun a => (some g, a)).Nodup := by
    cases t <;> cases g <;> decide
  have := areaOf_any (fun h => (usual t (early h), usual t (late h))) _ nd z
  rw [List.map_map] at this
  refine Eq.trans ?_ this
  congr 1; funext h
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, List.any_eq_true, List.mem_map]
  constructor
  · intro e; exact ⟨_, ⟨_, usual_mem t (late h), rfl⟩, by rw [e]⟩
  · rintro ⟨_, ⟨a, _, rfl⟩, e⟩; exact congrArg Prod.fst e

def countedArea (t : Theme) (c : Transition) (z : List (Pixel Years)) : Rat :=
  areaOf (fun h => decide (outcome t true h = .counted c)) z

theorem countedArea_eq (t : Theme) (c : Transition) (hc : c ∈ listed t) (z : List (Pixel Years)) :
    countedArea t c z = areaOf (fun h => decide ((usual t (early h), usual t (late h)) = (some c.before, some c.after))) z := by
  unfold countedArea; congr 1; funext h
  rw [Bool.eq_iff_iff]
  simp [outcome_counted, hc]

/-- The land with trees before is what the theme counts, and two areas that it does not
    report: trees that became water and trees with no data after. -/
theorem trees_before (z : List (Pixel Years)) :
    areaOf (fun h => decide (usual .treeLoss (early h) = some .trees)) z
      = countedArea .treeLoss (.trees ⟶ .trees) z + countedArea .treeLoss (.trees ⟶ .builtUp) z
        + countedArea .treeLoss (.trees ⟶ .crops) z + countedArea .treeLoss (.trees ⟶ .barren) z
        + countedArea .treeLoss (.trees ⟶ .shrub) z
        + areaOf (fun h => decide ((usual .treeLoss (early h), usual .treeLoss (late h)) = (some .trees, some .water))) z
        + areaOf (fun h => decide ((usual .treeLoss (early h), usual .treeLoss (late h)) = (some .trees, none))) z := by
  rw [before_balance]
  repeat rw [countedArea_eq _ _ (by decide)]
  simp only [order, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  grind

/-- Refuted: the counted areas add up to the land with trees before. Trees that a new lake
    covered are in none of them. -/
theorem drowned_trees :
    ∃ z : List (Pixel Years), Valid z ∧
      areaOf (fun h => decide (usual .treeLoss (early h) = some .trees)) z = 1 ∧
      ∀ c, countedArea .treeLoss c z = 0 := by
  refine ⟨[⟨1, [some .trees, some .trees, some .trees, some .zaidWater, some .zaidWater, some .zaidWater]⟩],
    by intro x hx; simp at hx; subst hx; decide, by decide +kernel, ?_⟩
  rintro ⟨b, a⟩; cases b <;> cases a <;> decide +kernel

/-! ## Areas on the map -/

/-- Six class numbers of a pixel, and whether it is in the watershed. -/
structure Raw where
  inside : Bool
  (a b c d e f : Int)

def Raw.years (r : Raw) : Years := [read r.a, read r.b, read r.c, read r.d, read r.e, read r.f]

def Raw.outcome (t : Theme) (r : Raw) : Outcome := Change.outcome t r.inside r.years

/-- Rows of pixels. All pixels of a row have the same area. -/
structure Map where
  width : Nat → Nat
  pixel : Nat → Nat → Raw
  area : Nat → Int

/-- The map of codes of a theme, as `ClassArea` takes it. -/
def codes (t : Theme) (m : Map) : ClassArea.Zone where
  width := m.width
  area := m.area
  code r i := let p := m.pixel r i; (Numbers.code t.number p.inside p.a p.b p.c p.d p.e p.f).toNat

def rowOf (value : Nat → α) (p : Rat) : Nat → List (Pixel α)
  | 0 => []
  | n + 1 => rowOf value p n ++ [⟨p, value n⟩]

/-- The pixels of the first `n` rows. -/
def ground (m : Map) : Nat → List (Pixel Raw)
  | 0 => []
  | r + 1 => ground m r ++ rowOf (m.pixel r) (m.area r) (m.width r)

theorem areaOf_row (q : β → Bool) (p : α → Bool) (v : Nat → β) (w : Nat → α) (h : ∀ i, q (v i) = p (w i))
    (a : Rat) (n : Nat) : areaOf q (rowOf v a n) = areaOf p (rowOf w a n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rowOf, areaOf_append, areaOf, ih, h]

theorem rowPixels_eq (code : Nat → Nat) (p : Rat) (n : Nat) : ClassArea.rowPixels code p n = rowOf code p n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [ClassArea.rowPixels, rowOf, ih]

theorem code_nat (t : Theme) (m : Map) (r i : Nat) :
    (codes t m).code r i = ((m.pixel r i).outcome t).number t := by
  simp only [codes, code_eq, Int.toNat_natCast]; rfl

/-- The whole number that the program gives for a code is the area of the pixels whose
    outcome has that number. -/
theorem area_of_code (t : Theme) (m : Map) (g n : Nat) :
    ((ClassArea.areaTo (codes t m) g n : Int) : Rat)
      = areaOf (fun r => decide ((r.outcome t).number t = g)) (ground m n) := by
  rw [ClassArea.areaTo_eq]
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [ClassArea.pixels, ground, areaOf_append, ih, rowPixels_eq]
    congr 1
    exact areaOf_row _ _ _ _ (fun i => by rw [code_nat]; rfl) _ _

theorem number_counted (t : Theme) (inside : Bool) (h : Years) (c : Transition) (hc : c ∈ listed t) :
    (outcome t inside h).number t = (Outcome.counted c).number t ↔ outcome t inside h = .counted c := by
  have small : ∀ t, ∀ c ∈ listed t, (Outcome.counted c).number t < 10 := by intro t; cases t <;> decide
  have inj : ∀ t, ∀ c ∈ listed t, ∀ d ∈ listed t, (Outcome.counted c).number t = (Outcome.counted d).number t → c = d := by
    intro t; cases t <;> decide
  have hs := small t c hc
  constructor
  · intro e
    cases o : outcome t inside h with
    | counted d =>
      rw [o] at e
      rw [inj t d ((outcome_counted _ _ _ _).mp o).2.2.2 c hc e]
    | _ => rw [o] at e; simp only [Outcome.number] at e hs; omega
  · intro e; rw [e]

/-- The area under the code of a transition is the area of exactly the pixels with it. -/
theorem area_of_transition (t : Theme) (c : Transition) (hc : c ∈ listed t) (m : Map) (n : Nat) :
    ((ClassArea.areaTo (codes t m) ((Outcome.counted c).number t) n : Int) : Rat)
      = areaOf (fun r => decide (r.outcome t = .counted c)) (ground m n) := by
  rw [area_of_code]
  congr 1; funext r
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  exact number_counted t r.inside r.years c hc

/-- The transitions that the program adds up as the total change: all but land that stayed. -/
def changes (t : Theme) : List Transition := (listed t).filter fun c => c.before ≠ c.after

/-- They have the codes 2 to 4 or 2 to 5 or 2 to 6, and 1 to 6 for crops a year. -/
theorem change_codes : ∀ t, (changes t).map (fun c => (Outcome.counted c).number t) =
    match t with
    | .urbanisation | .farmlandLoss => [2, 3, 4]
    | .treeLoss | .treeGain => [2, 3, 4, 5]
    | .cropsPerYear => [1, 2, 3, 4, 5, 6]
    | .shrubChange => [2, 3, 4, 5, 6] := by intro t; cases t <;> decide

/-- The sum of the codes of change is the area of the pixels with a listed change. -/
theorem total_change (t : Theme) (m : Map) (n : Nat) :
    ((changes t).map fun c => ((ClassArea.areaTo (codes t m) ((Outcome.counted c).number t) n : Int) : Rat)).sum
      = areaOf (fun r => (changes t).any fun c => decide (r.outcome t = .counted c)) (ground m n) := by
  have nd : ((changes t).map Outcome.counted).Nodup := by cases t <;> decide
  have := areaOf_any (fun r : Raw => r.outcome t) _ nd (ground m n)
  simp only [List.any_map, List.map_map, Function.comp_def] at this
  rw [this]
  congr 1
  apply List.map_congr_left
  intro c hc
  exact area_of_transition t c (List.mem_filter.mp hc).1 m n

/-- Every pixel is in one of the areas: the codes with a meaning cover the whole map. -/
theorem all_codes (t : Theme) (m : Map) (n : Nat) :
    (([10, 14, 15] ++ (listed t).map fun c => (Outcome.counted c).number t).map fun g =>
        ((ClassArea.areaTo (codes t m) g n : Int) : Rat)).sum = areaOf (fun _ => true) (ground m n) := by
  have nd : ([10, 14, 15] ++ (listed t).map fun c => (Outcome.counted c).number t).Nodup := by cases t <;> decide
  have := areaOf_any (fun r : Raw => (r.outcome t).number t) _ nd (ground m n)
  simp only [area_of_code]
  rw [← this]
  congr 1; funext r
  simp only [List.any_eq_true, decide_eq_true_eq]
  cases o : r.outcome t with
  | outside => exact ⟨15, by simp, rfl⟩
  | noData => exact ⟨14, by simp, rfl⟩
  | notCounted => exact ⟨10, by simp, rfl⟩
  | counted c =>
    exact ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨c, ((outcome_counted _ _ _ _).mp o).2.2.2, rfl⟩), rfl⟩

#print axioms group_water
#print axioms group_crops
#print axioms code_eq
#print axioms code_eq_on_map
#print axioms usualBy_of_two
#print axioms usual_perm
#print axioms one_wrong_year
#print axioms tie_is_the_order
#print axioms numbering_matters
#print axioms themes_agree
#print axioms stayed_and_cleared
#print axioms lost_twice
#print axioms lost_once
#print axioms three_befores
#print axioms lost_or_gained
#print axioms stayed_in_both
#print axioms gain_is_loss_reversed
#print axioms one_year_makes_a_change
#print axioms one_year_alone_makes_a_change
#print axioms missing_year_turns_trees_to_crops
#print axioms unsure_crop_is_no_data
#print axioms class_first_same
#print axioms no_class_order
#print axioms left_out
#print axioms never_counted
#print axioms before_balance
#print axioms trees_before
#print axioms drowned_trees
#print axioms area_of_code
#print axioms area_of_transition
#print axioms total_change
#print axioms all_codes

end Envspec.Change
