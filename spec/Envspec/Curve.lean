import Envspec.Exp
import Envspec.Runoff
import Envspec.Water

/-! # Curve numbers and retentions

A curve number between 0 and 100 says how much of the rain runs off. Land cover
and soil group give the number for average ground on a 5% slope. The slope
corrects it, and the corrected number gives those for dry and wet ground. A
number `c` stands for a retention of 25400/c - 254 mm.

Slope is a gradient: metres of rise per metre, not degrees. `E` is the
exponential (see `Growth`). -/

namespace Envspec.Curve

/-! ## Land cover and soil -/

/-- Hydrologic soil groups, from the most to the least permeable. -/
inductive Soil | A | B | C | D
deriving DecidableEq, Repr

inductive Cover | trees | grass | shrub | bare | crops | built | flooded | water
deriving DecidableEq, Repr

def Soil.rank : Soil → Nat | A => 0 | B => 1 | C => 2 | D => 3

/-- The curve number for average ground. Open water and flooded vegetation hold
    nothing, so all rain on them runs off. -/
def number : Cover → Soil → Rat
  | .trees, .A => 30 | .trees, .B => 55 | .trees, .C => 70 | .trees, .D => 77
  | .grass, .A => 39 | .grass, .B => 61 | .grass, .C => 74 | .grass, .D => 80
  | .shrub, .A => 39 | .shrub, .B => 61 | .shrub, .C => 74 | .shrub, .D => 80
  | .bare,  .A => 49 | .bare,  .B => 69 | .bare,  .C => 79 | .bare,  .D => 84
  | .crops, .A => 64 | .crops, .B => 75 | .crops, .C => 82 | .crops, .D => 85
  | .built, .A => 82 | .built, .B => 88 | .built, .C => 91 | .built, .D => 93
  | .flooded, _ => 100
  | .water, _ => 100

/-- Soil codes of the HYSOGs250m map. Codes 11 to 14 are soils of group A to D
    with ground water near the surface: they keep their group only where the land
    is drained. Code 0 is land without a group, taken as D. -/
def Soil.ofCode (drained : Bool) : Nat → Option Soil
  | 0 => some D
  | 1 => some A | 2 => some B | 3 => some C | 4 => some D
  | 11 => some (if drained then A else D)
  | 12 => some (if drained then B else D)
  | 13 => some (if drained then C else D)
  | 14 => some D
  | _ => none

/-- Dynamic World classes. Class 8, snow and ice, has no curve number here. -/
def Cover.ofDynamicWorld : Nat → Option Cover
  | 0 => some water | 1 => some trees | 2 => some grass | 3 => some flooded
  | 4 => some crops | 5 => some shrub | 6 => some built | 7 => some bare
  | _ => none

/-- The season of a calendar month, January being 1. -/
def seasonOf (month : Nat) : Water.Season :=
  let m : Int := ((month + 5) % 12 : Nat)
  if m ∈ Water.Season.kharif.months.days 0 then .kharif
  else if m ∈ Water.Season.rabi.months.days 0 then .rabi else .zaid

/-- IndiaSAT classes in a season. Cropland counts as crops in the seasons with a
    crop and as shrub in the others. Class 13 is plantation. -/
def Cover.ofIndiaSat (s : Water.Season) : Nat → Option Cover
  | 1 => some built
  | 2 | 3 | 4 => some water
  | 6 | 13 => some trees
  | 7 => some bare
  | 8 => some (if s = .kharif then crops else shrub)
  | 9 => some (if s = .rabi then crops else shrub)
  | 10 => some (if s = .zaid then shrub else crops)
  | 11 => some crops
  | 0 | 5 | 12 => some shrub
  | _ => none

/-! ## Slope and wetness -/

/-- The number for wet ground that the slope correction uses. -/
def wetForSlope (E : Rat → Rat) (c : Rat) : Rat := c * E (673/100000 * (100 - c))

/-- From -1 on flat land to almost 1 on steep land. -/
def slopeFactor (E : Rat → Rat) (slope : Rat) : Rat := 1 - 2 * E (-(1386/100 * slope))

def sloped (E : Rat → Rat) (c slope : Rat) : Rat :=
  (wetForSlope E c - c) / 3 * slopeFactor E slope + c

def dry (c : Rat) : Rat := 42/10 * c / (10 - 58/1000 * c)
def wet (c : Rat) : Rat := 23 * c / (10 + 13/100 * c)

/-- The retention in mm that a curve number stands for. -/
def storage (c : Rat) : Rat := 25400 / c - 254

/-- The number raised to a least value. -/
def floored (least c : Rat) : Rat := if c < least then least else c

structure Retentions where
  dry : Rat
  average : Rat
  wet : Rat

def retentions (E : Rat → Rat) (k : Cover) (g : Soil) (slope : Rat) : Retentions :=
  let c := sloped E (number k g) slope
  ⟨storage (Curve.dry c), storage c, storage (Curve.wet c)⟩

/-- Runoff from the rain of the day and of the five days before. -/
def runoff (r : Retentions) (P P5 : Rat) : Rat :=
  Runoff.scs P (Runoff.retention P5 r.dry r.average r.wet)

/-! ## The table -/

theorem number_range (k : Cover) (g : Soil) : 0 < number k g ∧ number k g ≤ 100 := by
  cases k <;> cases g <;> decide +kernel

/-- A less permeable soil never has a lower number. -/
theorem number_soil (k : Cover) (g h : Soil) (r : g.rank ≤ h.rank) : number k g ≤ number k h := by
  revert r; cases k <;> cases g <;> cases h <;> decide +kernel

/-- On every soil the order is trees, grass and shrub, bare, crops, built. Bare
    ground comes before crops, so the table gives it less runoff. -/
theorem number_cover (g : Soil) :
    number .trees g < number .grass g ∧ number .grass g = number .shrub g ∧
    number .shrub g < number .bare g ∧ number .bare g < number .crops g ∧
    number .crops g < number .built g ∧ number .built g < number .water g := by
  cases g <;> decide +kernel

/-- Reading the soils with near ground water as drained never raises the number. -/
theorem number_drained (k : Cover) (code : Nat) (g h : Soil) (hg : Soil.ofCode true code = some g)
    (hh : Soil.ofCode false code = some h) : number k g ≤ number k h := by
  apply number_soil
  unfold Soil.ofCode at hg hh
  split at hg <;> simp_all <;> subst_vars <;> decide

/-! ## Wetness -/

theorem dry_le (c : Rat) (h0 : 0 < c) (h1 : c ≤ 100) : 0 < dry c ∧ dry c ≤ c := by
  constructor
  · exact (Rat.lt_div_iff (by grind)).mpr (by grind)
  · refine (div_le_iff (by grind)).mpr ?_
    have := Rat.mul_nonneg (Rat.le_of_lt h0) (show 0 ≤ 100 - c by grind); grind

theorem le_wet (c : Rat) (h0 : 0 < c) (h1 : c ≤ 100) : c ≤ wet c ∧ wet c ≤ 100 := by
  constructor
  · refine (le_div_iff (by grind)).mpr ?_
    have := Rat.mul_nonneg (Rat.le_of_lt h0) (show 0 ≤ 100 - c by grind); grind
  · exact (div_le_iff (by grind)).mpr (by grind)

theorem dry_mono (c d : Rat) (h : c ≤ d) (h1 : d ≤ 100) : dry c ≤ dry d := by
  unfold dry; exact (div_le_div_iff (by grind) (by grind)).mpr (by grind)

theorem wet_mono (c d : Rat) (h0 : 0 < c) (h : c ≤ d) : wet c ≤ wet d := by
  unfold wet; exact (div_le_div_iff (by grind) (by grind)).mpr (by grind)

/-- A higher number never stands for a larger retention. -/
theorem storage_antitone (c d : Rat) (h0 : 0 < c) (h : c ≤ d) : storage d ≤ storage c := by
  have : 25400 / d ≤ 25400 / c := (div_le_div_iff (by grind) h0).mpr (by grind)
  unfold storage; grind

theorem storage_nonneg (c : Rat) (h0 : 0 < c) (h1 : c ≤ 100) : 0 ≤ storage c := by
  have := storage_antitone c 100 h0 h1
  rwa [show storage 100 = 0 by decide +kernel] at this

theorem storage_wetness (c : Rat) (h0 : 0 < c) (h1 : c ≤ 100) :
    0 ≤ storage (wet c) ∧ storage (wet c) ≤ storage c ∧ storage c ≤ storage (dry c) := by
  have a := dry_le c h0 h1; have b := le_wet c h0 h1
  exact ⟨storage_nonneg _ (by grind) b.2, storage_antitone _ _ h0 b.1, storage_antitone _ _ a.1 a.2⟩

/-- Zero is not a curve number. With division by zero giving zero, as here and
    in Earth Engine, it stands for a negative retention. -/
theorem storage_zero : storage 0 = -254 := by decide +kernel

/-- A least number of 30 can make dry and average ground the same. -/
theorem floor_merges_classes :
    let c := sloped expo (number .trees .A) (1/20)
    storage (floored 30 (dry c)) = storage (floored 30 c) ∧ storage c + 800 < storage (dry c) := by
  decide +kernel

/-! ## Slope -/

section
variable {E : Rat → Rat} (hE : Growth E)
include hE

theorem gain_bounds (c : Rat) (h0 : 0 < c) (h1 : c ≤ 100) :
    1 ≤ E (673/100000 * (100 - c)) ∧ E (673/100000 * (100 - c)) ≤ 7/2 ∧
      c * E (673/100000 * (100 - c)) ≤ 100 := by
  have a := hE.mono 0 (673/100000 * (100 - c)) (by grind)
  have b := hE.slow 0 (673/100000 * (100 - c)) (by grind) (by grind)
  rw [hE.zero] at a b; rw [Rat.zero_add] at b
  generalize E (673/100000 * (100 - c)) = g at *
  have p := Rat.mul_nonneg (show 0 ≤ g by grind) (Rat.le_of_lt h0)
  have q := Rat.mul_nonneg (show 0 ≤ g by grind) (show 0 ≤ 100 - c by grind)
  refine ⟨a, by grind, by grind⟩

theorem wetForSlope_mono (c d : Rat) (h0 : 0 < c) (h : c ≤ d) (h1 : d ≤ 100) :
    wetForSlope E c ≤ wetForSlope E d ∧ wetForSlope E d - wetForSlope E c ≤ 4 * (d - c) := by
  have a := gain_bounds hE c h0 (by grind)
  have b := gain_bounds hE d (by grind) h1
  have m := hE.mono (673/100000 * (100 - d)) (673/100000 * (100 - c)) (by grind)
  have s := hE.slow (673/100000 * (100 - d)) (673/100000 * (d - c)) (by grind) (by grind)
  rw [show 673/100000 * (100 - d) + 673/100000 * (d - c) = 673/100000 * (100 - c) by grind] at s
  unfold wetForSlope
  generalize E (673/100000 * (100 - c)) = gc at *
  generalize E (673/100000 * (100 - d)) = gd at *
  constructor
  · have p := Rat.mul_le_mul_of_nonneg_left s (show 0 ≤ d by grind)
    have k : c ≤ d * (1 - 673/100000 * (d - c)) := by
      have := Rat.mul_nonneg (show 0 ≤ d - c by grind) (show 0 ≤ 1 - 673/100000 * d by grind); grind
    have q := Rat.mul_le_mul_of_nonneg_right k (show 0 ≤ gc by grind)
    rw [Rat.mul_assoc] at q; exact Rat.le_trans q p
  · have p := Rat.mul_le_mul_of_nonneg_left m (show 0 ≤ d by grind)
    have q := Rat.mul_le_mul_of_nonneg_left a.2.1 (show 0 ≤ d - c by grind)
    grind

theorem slopeFactor_bounds (s : Rat) (h : 0 ≤ s) : -1 ≤ slopeFactor E s ∧ slopeFactor E s < 1 := by
  have a := hE.mono (-(1386/100 * s)) 0 (by grind); have b := hE.pos (-(1386/100 * s))
  rw [hE.zero] at a; unfold slopeFactor; grind

theorem slopeFactor_mono (s t : Rat) (h : s ≤ t) : slopeFactor E s ≤ slopeFactor E t := by
  have := hE.mono (-(1386/100 * t)) (-(1386/100 * s)) (by grind); unfold slopeFactor; grind

theorem slopeFactor_flat : slopeFactor E 0 = -1 := by
  unfold slopeFactor; rw [show -(1386/100 * (0:Rat)) = 0 by decide +kernel, hE.zero]; decide +kernel

/-- The corrected number stays above 0 and at most 100. -/
theorem sloped_range (c s : Rat) (h0 : 0 < c) (h1 : c ≤ 100) (hs : 0 ≤ s) :
    0 < sloped E c s ∧ sloped E c s ≤ 100 := by
  have a := gain_bounds hE c h0 h1; have f := slopeFactor_bounds hE s hs
  unfold sloped wetForSlope
  generalize E (673/100000 * (100 - c)) = g at *
  generalize slopeFactor E s = t at *
  have m := Rat.mul_nonneg (Rat.le_of_lt h0) (show 0 ≤ g - 1 by grind)
  have u := Rat.mul_le_mul_of_nonneg_left (show t ≤ 1 by grind) m
  have l := Rat.mul_le_mul_of_nonneg_left f.1 m
  have w := Rat.mul_le_mul_of_nonneg_left a.2.1 (Rat.le_of_lt h0)
  have e : (c * g - c) / 3 * t + c = c * (g - 1) * t / 3 + c := by grind
  rw [e]; grind

/-- Steeper land never has a lower number. -/
theorem sloped_steeper (c s t : Rat) (h0 : 0 < c) (h1 : c ≤ 100) (h : s ≤ t) :
    sloped E c s ≤ sloped E c t := by
  have a := gain_bounds hE c h0 h1; have f := slopeFactor_mono hE s t h
  unfold sloped wetForSlope
  have m := Rat.mul_nonneg (Rat.le_of_lt h0) (show 0 ≤ E (673/100000 * (100 - c)) - 1 by grind)
  have := Rat.mul_le_mul_of_nonneg_left f (show 0 ≤ (c * E (673/100000 * (100 - c)) - c) / 3 by grind)
  grind

/-- The correction keeps the order of the table. -/
theorem sloped_mono (c d s : Rat) (h0 : 0 < c) (h : c ≤ d) (h1 : d ≤ 100) (hs : 0 ≤ s) :
    sloped E c s ≤ sloped E d s := by
  have w := wetForSlope_mono hE c d h0 h h1; have f := slopeFactor_bounds hE s hs
  unfold sloped
  generalize wetForSlope E c = x at *
  generalize wetForSlope E d = y at *
  generalize slopeFactor E s = t at *
  have e : (y - d) / 3 * t + d - ((x - c) / 3 * t + c) = ((y - x - (d - c)) * t + 3 * (d - c)) / 3 := by
    grind
  have k : 0 ≤ (y - x - (d - c)) * t + 3 * (d - c) := by
    by_cases ht : 0 ≤ t
    · have p := Rat.mul_nonneg (show 0 ≤ y - x by grind) ht
      have q := Rat.mul_nonneg (show 0 ≤ d - c by grind) (show 0 ≤ 1 - t by grind); grind
    · have p := Rat.mul_nonneg (show 0 ≤ 4 * (d - c) - (y - x) by grind) (show 0 ≤ -t by grind)
      have q := Rat.mul_nonneg (show 0 ≤ d - c by grind) (show 0 ≤ 1 + t by grind); grind
  rw [Rat.le_iff_sub_nonneg, e]; grind

/-- For every cover, soil and slope, wetter ground never holds more. -/
theorem retentions_wetness (k : Cover) (g : Soil) (s : Rat) (hs : 0 ≤ s) :
    0 ≤ (retentions E k g s).wet ∧ (retentions E k g s).wet ≤ (retentions E k g s).average ∧
      (retentions E k g s).average ≤ (retentions E k g s).dry := by
  have r := number_range k g; have q := sloped_range hE _ s r.1 r.2 hs
  exact storage_wetness _ q.1 q.2

/-- Runoff follows the curve number: a higher one never gives less. -/
theorem runoff_mono (k k' : Cover) (g g' : Soil) (s s' P P5 P5' : Rat) (hs : 0 ≤ s) (hs' : 0 ≤ s')
    (hP : 0 ≤ P) (h5 : P5 ≤ P5') (h : sloped E (number k g) s ≤ sloped E (number k' g') s') :
    runoff (retentions E k g s) P P5 ≤ runoff (retentions E k' g' s') P P5' := by
  have w := retentions_wetness hE k' g' s' hs'
  have r := number_range k g; have q := sloped_range hE _ s r.1 r.2 hs
  have r' := number_range k' g'; have q' := sloped_range hE _ s' r'.1 r'.2 hs'
  have x := Runoff.retention_antitone P5 P5' _ _ _ h5 w.2.2 w.2.1
  have a := storage_antitone _ _ (dry_le _ q.1 q.2).1 (dry_mono _ _ h q'.2)
  have b := storage_antitone _ _ q.1 h
  have c := storage_antitone _ _ (show 0 < wet _ by have := (le_wet _ q.1 q.2).1; grind) (wet_mono _ _ q.1 h)
  refine Runoff.scs_antitone P _ _ hP ?_ (Rat.le_trans x ?_)
  · unfold Runoff.retention; split <;> (try split) <;> grind
  · simp only [retentions]; unfold Runoff.retention; split <;> (try split) <;> assumption

/-- More rain on the days before never gives less runoff. -/
theorem runoff_wetter (k : Cover) (g : Soil) (s P P5 P5' : Rat) (hs : 0 ≤ s) (hP : 0 ≤ P) (h : P5 ≤ P5') :
    runoff (retentions E k g s) P P5 ≤ runoff (retentions E k g s) P P5' :=
  runoff_mono hE k k g g s s P P5 P5' hs hs hP h Rat.le_refl

theorem runoff_steeper (k : Cover) (g : Soil) (s t P P5 : Rat) (hs : 0 ≤ s) (hP : 0 ≤ P) (h : s ≤ t) :
    runoff (retentions E k g s) P P5 ≤ runoff (retentions E k g t) P P5 :=
  runoff_mono hE k k g g s t P P5 P5 hs (by grind) hP Rat.le_refl
    (sloped_steeper hE _ s t (number_range k g).1 (number_range k g).2 h)

theorem runoff_less_permeable (k : Cover) (g h : Soil) (s P P5 : Rat) (hs : 0 ≤ s) (hP : 0 ≤ P)
    (r : g.rank ≤ h.rank) :
    runoff (retentions E k g s) P P5 ≤ runoff (retentions E k h s) P P5 :=
  runoff_mono hE k k g h s s P P5 P5 hs hs hP Rat.le_refl
    (sloped_mono hE _ _ s (number_range k g).1 (number_soil k g h r) (number_range k h).2 hs)

end

/-- A 5% slope leaves the table as it is, to within a thousandth of the correction. -/
theorem five_percent : -1/1000 < slopeFactor expo (1/20) ∧ slopeFactor expo (1/20) < 1/1000 := by
  decide +kernel

/-- Any slope input of 1 or more gives almost the full steep correction. This is
    a slope of 45 degrees, but also 1 degree or a class label read as a gradient. -/
theorem slope_saturates (s : Rat) (h : 1 ≤ s) : 999/1000 < slopeFactor expo s := by
  have := slopeFactor_mono expo_growth 1 s h
  have : 999/1000 < slopeFactor expo 1 := by decide +kernel
  grind

/-- Crops on soil C on a slope of 0.01: the number is lower than in the table,
    and more than 5 higher when 1 is read in place of 0.01. -/
theorem unit_matters :
    sloped expo (number .crops .C) (1/100) + 5 < sloped expo (number .crops .C) 1 := by decide +kernel

end Envspec.Curve

#print axioms Envspec.Curve.number_soil
#print axioms Envspec.Curve.sloped_range
#print axioms Envspec.Curve.retentions_wetness
#print axioms Envspec.Curve.runoff_wetter
#print axioms Envspec.Curve.runoff_steeper
#print axioms Envspec.Curve.runoff_less_permeable
#print axioms Envspec.Curve.floor_merges_classes
#print axioms Envspec.Curve.slope_saturates
#print axioms Envspec.Curve.unit_matters
