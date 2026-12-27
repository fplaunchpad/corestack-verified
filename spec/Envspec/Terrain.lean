import Envspec.Change
import Envspec.CropFigures

/-! # Terrain of a watershed, and the land cover on its plains and slopes

A watershed is labelled by the nearest of some fixed centres: first its terrain, from
the shares of five kinds of landform, then the land cover on its plains and on its
slopes, from the shares of groups of land. The first part states this without code
numbers. The second gives the rule in whole numbers, as `native/terrain/terrain_spec.ml`
defines it for the program, and proves that both parts say the same about pixels, areas and
the nearest centre. The third asks when a label is safe from rounding, and which sensible
laws fail.

That the second part and `terrain_spec.ml` say the same is tested, by
`native/terrain/lean/compare.sh`, and not proved. In Lean whole numbers have no
largest one. That the program stays within its numbers is proved in Vox.

The landforms are taken as given. A share is in hundredths of a percent, and a gap
between squared distances in the squares of those. -/

namespace Envspec.Terrain

open Change (Cover Years covers)

/-! ## The rule -/

/-- The landforms, by how high a place is in its near and in its wide surroundings.
    `uplandDrain` is a channel high on the hills, `lowHill` a hill down in a valley. -/
inductive Landform
  | canyon | drain | uplandDrain | valley | plain | openSlope | flatRidge | steepSlope | lowHill
  | ridge | peak
deriving DecidableEq, Repr

inductive Kind | slopes | plains | ridges | valleys | hillSlopes
deriving DecidableEq, Repr

/-- A channel high on the hills counts as a ridge and a hill down in a valley as valley. -/
def kind : Landform → Kind
  | .openSlope => .slopes
  | .plain => .plains
  | .uplandDrain | .flatRidge | .ridge | .peak => .ridges
  | .canyon | .drain | .valley | .lowHill => .valleys
  | .steepSlope => .hillSlopes

/-- What to do when no two of the years have the same class: take the class with the
    lowest number, take the latest year with data, or give no class. -/
inductive Tie | lowest | latest | noClass
deriving DecidableEq, Repr

/-- The classes of the years with data. -/
def seen (h : Years) : List Cover := h.filterMap id

/-- One class for a few years: that of at least two of them, or what `tie` says. A single
    year with data gives its class under every `tie`. -/
def usual (tie : Tie) (h : Years) : Option Cover :=
  (covers.find? fun c => 2 ≤ h.count (some c)).or <|
    match tie with
    | .lowest => covers.find? fun c => 1 ≤ h.count (some c)
    | .latest => (seen h).getLast?
    | .noClass => if (seen h).length ≤ 1 then (seen h).getLast? else none

/-- Groups of land. `rest` is built-up land, water and cropland of unknown season. It is
    part of the whole and has no share of its own. -/
inductive Land | barren | twoCrops | shrub | kharifCrop | otherCrop | trees | threeCrops | rest
deriving DecidableEq, Repr

def group : Cover → Land
  | .barren => .barren
  | .doubleCrop => .twoCrops
  | .shrub => .shrub
  | .kharifCrop => .kharifCrop
  | .otherCrop => .otherCrop
  | .trees | .plantation => .trees
  | .tripleCrop => .threeCrops
  | .builtUp | .kharifWater | .rabiWater | .zaidWater | .unsureCrop => .rest

inductive Side | plains | slopes
deriving DecidableEq, Repr

def Side.kind : Side → Kind
  | plains => .plains
  | slopes => .slopes

def Side.other : Side → Side
  | plains => .slopes
  | slopes => .plains

structure Ground where
  inside : Bool
  form : Option Landform
  years : Years

/-- What a pixel is, for the land cover on one side. `here none` is a tie without a class.
    `bare` is land on this side without a class in any year, and `otherBare` the same on the
    other side. -/
inductive Spot
  | here (l : Option Land)
  | otherSide
  | bare
  | otherBare
  | otherTerrain
  | noLandform
  | outside
deriving DecidableEq, Repr

/-- Some year has a class. -/
def mapped (h : Years) : Bool := h.any Option.isSome

def spot (side : Side) (tie : Tie) (g : Ground) : Spot :=
  if g.inside then
    match g.form with
    | none => .noLandform
    | some f =>
      if kind f = side.kind then if mapped g.years then .here ((usual tie g.years).map group) else .bare
      else if kind f = side.other.kind then if mapped g.years then .otherSide else .otherBare
      else .otherTerrain
  else .outside

/-- The land that shares are taken of. `own`: one side alone, and otherwise plains and slopes
    together. `empty`: also land without a class in any year. CoRE Stack takes both sides and
    leaves that land out. -/
def inWhole (own empty : Bool) : Spot → Bool
  | .here _ => true
  | .otherSide => !own
  | .bare => empty
  | .otherBare => empty && !own
  | _ => false

/-- A part of a whole in hundredths of a percent. -/
def percent (part whole : Rat) : Option Rat := (share part whole).map (10000 * ·)

/-- The share of a group of land on a side. -/
def landShare (own empty : Bool) (side : Side) (tie : Tie) (z : List (Pixel Ground)) (l : Land) : Option Rat :=
  percent (areaOf (fun g => decide (spot side tie g = .here (some l))) z)
    (areaOf (fun g => inWhole own empty (spot side tie g)) z)

/-- The share of a kind of terrain in the land that has a landform. -/
def kindShare (z : List (Pixel Ground)) (k : Kind) : Option Rat :=
  percent (areaOf (fun g => g.inside && decide (g.form.map kind = some k)) z)
    (areaOf (fun g => g.inside && g.form.isSome) z)

/-! ### The nearest centre -/

abbrev Point := List Rat

/-- The squared distance of two points. -/
def dist2 : Point → Point → Rat
  | x :: xs, c :: cs => (x - c) * (x - c) + dist2 xs cs
  | _, _ => 0

structure Centre (ι : Type) where
  name : ι
  place : Point
deriving DecidableEq

/-- The first centre that no other is nearer than. -/
def nearest (cs : List (Centre ι)) (x : Point) : Option (Centre ι) :=
  cs.find? fun c => cs.all fun d => decide (dist2 x c.place ≤ dist2 x d.place)

inductive TerrainLabel | slopesAndHills | mostlyPlains | hillsAndValleys | plainsAndSlopes
deriving DecidableEq, Repr

/-- Slopes, plains, ridges, valleys, hill slopes. -/
def terrainCentres : List (Centre TerrainLabel) :=
  [⟨.slopesAndHills, [3626, 2104, 1216, 1739, 1315]⟩,
   ⟨.mostlyPlains, [917, 8430, 352, 217, 83]⟩,
   ⟨.hillsAndValleys, [850, 105, 2376, 3799, 2869]⟩,
   ⟨.plainsAndSlopes, [2230, 5612, 851, 731, 575]⟩]

inductive PlainLabel | oneCropAndTrees | mostlyTrees | twoCropsAndTrees
deriving DecidableEq, Repr

/-- Barren, two crops, shrub, one crop in kharif, one other crop, trees, three crops. -/
def plainCentres : List (Centre PlainLabel) :=
  [⟨.oneCropAndTrees, [214, 754, 947, 3572, 939, 2153, 411]⟩,
   ⟨.mostlyTrees, [69, 1416, 254, 673, 90, 4746, 867]⟩,
   ⟨.twoCropsAndTrees, [79, 3987, 244, 758, 44, 2431, 1148]⟩]

inductive SlopeLabel | fewTrees | manyTrees
deriving DecidableEq, Repr

/-- Barren, shrub, trees. -/
def slopeCentres : List (Centre SlopeLabel) :=
  [⟨.fewTrees, [17, 78, 1824]⟩, ⟨.manyTrees, [0, 0, 5614]⟩]

/-- Whether the land cover on a side gets a label: in watersheds of more than 400 ha,
    on plains unless the terrain is hills and valleys, on slopes also not when it is
    mostly plains. -/
def labelled (side : Side) (ha : Rat) (t : TerrainLabel) : Bool :=
  decide (400 < ha) &&
    match side, t with
    | _, .slopesAndHills | _, .plainsAndSlopes | .plains, .mostlyPlains => true
    | _, _ => false

/-! ### From pixels to labels -/

def kinds : List Kind := [.slopes, .plains, .ridges, .valleys, .hillSlopes]

/-- The groups with a share. -/
def lands : List Land := [.barren, .twoCrops, .shrub, .kharifCrop, .otherCrop, .trees, .threeCrops]

/-- The groups whose shares count on a side. -/
def landsOf : Side → List Land
  | .plains => lands
  | .slopes => [.barren, .shrub, .trees]

def terrainLabel (cs : List (Centre κ)) (forms : List (Pixel Ground)) : Option (Centre κ) :=
  (kinds.mapM (kindShare forms)).bind (nearest cs)

def coverLabel (own empty : Bool) (side : Side) (tie : Tie) (cs : List (Centre ι)) (z : List (Pixel Ground)) :
    Option (Centre ι) :=
  ((landsOf side).mapM (landShare own empty side tie z)).bind (nearest cs)

/-- The label of a side. `asks` says with which terrain labels the side gets one. The
    terrain can be on a map of its own, `forms`. -/
def sideLabel (asks : κ → Bool) (own empty : Bool) (side : Side) (tie : Tie) (terrain : List (Centre κ))
    (cs : List (Centre ι)) (forms z : List (Pixel Ground)) : Option (Centre ι) :=
  match terrainLabel terrain forms with
  | none => none
  | some t => if asks t.name then coverLabel own empty side tie cs z else none

/-! ## The rule in numbers -/

namespace Numbers

/-! The definitions of `terrain_spec.ml`, with those that it uses from `native/library`,
under the same names. `asked`, `figured` and `Figures` are in `terrain_labels.ml`. Lists
stand for arrays, and an area is a function of the code. `Tie.noClass` is `Nothing`. -/

def item (a : List Int) (i : Int) : Int := if 0 ≤ i then a.getD i.toNat 0 else 0

/-! ### Blocks of the library -/

/-- Answer `i` belongs to code `first + i`, and `other` to every other code. -/
structure Table where
  first : Int
  answers : List Int
  other : Int

def answer (t : Table) (c : Int) : Int :=
  if t.first ≤ c ∧ c - t.first < t.answers.length then item t.answers (c - t.first) else t.other

/-- How the best of some scores is chosen. A score below `low` is missing. Of equal ones the
    smallest key wins, and of those the first. -/
structure Best where
  largest : Bool
  low : Int

def better (u : Best) (score key : Int → Int) (i k : Int) : Bool :=
  if score i = score k then key i < key k || (key i = key k && i < k)
  else if u.largest then score k < score i
  else score i < score k

/-- The best of the first places, or -1 when none has a score. -/
def best (u : Best) (score key : Int → Int) : Nat → Int
  | 0 => -1
  | n + 1 =>
    let b := best u score key n
    if ¬ u.low ≤ score n then b else if b < 0 || better u score key n b then n else b

def no_key (_ : Int) : Int := 0

/-- How many of the first places hold `c`. -/
def votes (a : List Int) (c : Int) : Nat → Int
  | 0 => 0
  | n + 1 => votes a c n + if item a n = c then 1 else 0

/-- The most frequent code of a list, and of equally frequent ones the first in `order`. -/
def mode (a order : List Int) (missing : Int) : Int :=
  let w := best ⟨true, 1⟩ (fun k => votes a (item order k) a.length) no_key order.length
  if w < 0 then missing else item order w

/-- The place of the most frequent class, and of equally frequent ones that with the smallest
    key. -/
def mode_place (a keys : List Int) : Int :=
  best ⟨true, 1⟩ (fun i => if 0 ≤ i ∧ i < a.length ∧ 1 ≤ item a i ∧ item a i ≤ 13
    then votes a (item a i) a.length else 0) (item keys) a.length

/-! ### Pixels -/

def terrain (landform : Int) : Int := answer ⟨1, [3, 3, 2, 3, 1, 0, 2, 4, 3, 2, 2], -1⟩ landform

def upward : List Int := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]
def downward : List Int := [13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1]
def recent : List Int := [2, 1, 0]

def usual (tie : Tie) (a b c : Int) : Int :=
  let y := [a, b, c]
  match tie with
  | .lowest => mode y upward 0
  | .latest =>
    let i := mode_place y recent
    if i < 0 then 0 else item y i
  | .noClass =>
    let m := mode y upward 0
    if mode y downward 0 = m then m else 0

def group (kind : Int) : Int := answer ⟨1, [8, 8, 8, 8, 8, 6, 1, 4, 5, 2, 7, 3, 6], 11⟩ kind

def is_class (v : Int) : Bool := 1 ≤ v && v ≤ 13

def code (side : Side) (tie : Tie) (inside : Bool) (landform a b c : Int) : Int :=
  if inside then
    let t := terrain landform
    let here : Int := match side with | .plains => 1 | .slopes => 0
    let mapped := is_class a || is_class b || is_class c
    if t < 0 then 14
    else if t = here then (if mapped then group (usual tie a b c) else 12)
    else if t = 1 - here then (if mapped then 9 else 13)
    else 10
  else 15

/-! ### Areas and shares -/

/-- The area of the landforms below `g` that are of kind `k`. -/
def kind_area (area : Int → Int) (k : Int) : Nat → Int
  | 0 => 0
  | g + 1 => kind_area area k g + if terrain g = k then area g else 0

def terrain_parts (area : Int → Int) : List Int × Int :=
  let p := [kind_area area 0 15, kind_area area 1 15, kind_area area 2 15, kind_area area 3 15, kind_area area 4 15]
  (p, item p 0 + item p 1 + item p 2 + item p 3 + item p 4)

def side_parts (own empty : Bool) (area : Int → Int) : List Int × Int :=
  let p := [area 1, area 2, area 3, area 4, area 5, area 6, area 7]
  (p, item p 0 + item p 1 + item p 2 + item p 3 + item p 4 + item p 5 + item p 6
    + area 8 + area 11 + (if own then 0 else area 9)
    + (if empty then area 12 + (if own then 0 else area 13) else 0))

def share (part whole : Int) : Int := if 0 ≤ part ∧ 0 < whole then CropFigures.share10000 part whole else -1

def all_shares (p : List Int) (whole : Int) : List Int := p.map (share · whole)

/-! ### The nearest centre -/

def square (x : Int) : Int := x * x

def place (slopes : Bool) (j : Int) : Int := if slopes then (if j = 0 then 0 else if j = 1 then 2 else 5) else j

def distance (slopes : Bool) (x c : List Int) : Nat → Int
  | 0 => 0
  | n + 1 => distance slopes x c n + square (item x (place slopes n) - item c n)

def centre (cs : List (List Int)) (i : Int) : List Int := cs.getD i.toNat []

def far (slopes : Bool) (x : List Int) (cs : List (List Int)) (i : Int) : Int :=
  if 0 ≤ i ∧ i < cs.length then distance slopes x (centre cs i) (centre cs i).length else -1

def others (slopes : Bool) (x : List Int) (cs : List (List Int)) (k i : Int) : Int :=
  if i = k then -1 else far slopes x cs i

def nearest (slopes : Bool) (x : List Int) (cs : List (List Int)) : Int :=
  best ⟨false, 0⟩ (far slopes x cs) no_key cs.length

def second (slopes : Bool) (x : List Int) (cs : List (List Int)) (k : Int) : Int :=
  best ⟨false, 0⟩ (others slopes x cs k) no_key cs.length

def gap (slopes : Bool) (x : List Int) (cs : List (List Int)) (k : Int) : Int :=
  let s := second slopes x cs k
  if s < 0 then -1 else far slopes x cs s - far slopes x cs k

def slack (slopes : Bool) (x c d : List Int) : Nat → Int
  | 0 => 0
  | n + 1 =>
    let y := item x (place slopes n)
    let a := item c n
    let b := item d n
    slack slopes x c d n
      + (2 * (if a ≤ b then b - a else 0) + (if y ≤ a then a - y else y - a) + (if y ≤ b then b - y else y - b) + 2)

def slack_to (slopes : Bool) (x : List Int) (cs : List (List Int)) (k i : Int) : Int :=
  if 0 ≤ k ∧ k < cs.length ∧ 0 ≤ i ∧ i < cs.length then
    slack slopes x (centre cs k) (centre cs i) (centre cs k).length
  else -1

def safe (slopes : Bool) (x : List Int) (cs : List (List Int)) (k : Int) : Nat → Bool
  | 0 => true
  | n + 1 => ((n : Int) = k || slack_to slopes x cs k n < far slopes x cs n - far slopes x cs k)
      && safe slopes x cs k n

/-! ### Labels -/

structure Figures where
  whole : Int
  shares : List Int
  label : Int
  gap : Int
  slack : Int
  safe : Bool

def figured (slopes : Bool) (cs : List (List Int)) (asked : Bool) (parts : List Int × Int) : Figures :=
  let x := all_shares parts.1 parts.2
  if asked && 0 < parts.2 then
    let k := nearest slopes x cs
    ⟨parts.2, x, k, gap slopes x cs k, slack_to slopes x cs k (second slopes x cs k), safe slopes x cs k cs.length⟩
  else ⟨parts.2, x, -1, -1, -1, false⟩

def asked (least size label : Int) (list : List Int) : Bool :=
  least < size && 0 ≤ label && list.contains label

end Numbers

/-! ## Both say the same -/

def Landform.number : Landform → Int
  | canyon => 1 | drain => 2 | uplandDrain => 3 | valley => 4 | plain => 5 | openSlope => 6
  | flatRidge => 7 | steepSlope => 8 | lowHill => 9 | ridge => 10 | peak => 11

def landforms : List Landform := [.canyon, .drain, .uplandDrain, .valley, .plain, .openSlope,
  .flatRidge, .steepSlope, .lowHill, .ridge, .peak]

/-- The landform with this number, if there is one. -/
def readForm (k : Int) : Option Landform := landforms.find? fun f => f.number = k

/-- The number of a kind is its place among the shares. -1 is no landform. -/
def Kind.number : Option Kind → Int
  | none => -1
  | some .slopes => 0 | some .plains => 1 | some .ridges => 2 | some .valleys => 3 | some .hillSlopes => 4

def Land.number : Option Land → Int
  | some .barren => 1 | some .twoCrops => 2 | some .shrub => 3 | some .kharifCrop => 4
  | some .otherCrop => 5 | some .trees => 6 | some .threeCrops => 7 | some .rest => 8 | none => 11

def Spot.number : Spot → Int
  | here l => Land.number l | otherSide => 9 | otherTerrain => 10 | bare => 12 | otherBare => 13
  | noLandform => 14 | outside => 15

theorem terrain_eq (k : Int) : Numbers.terrain k = Kind.number ((readForm k).map kind) := by
  by_cases h : 1 ≤ k ∧ k ≤ 11
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ k)
    have : ∀ n : Fin 12, Numbers.terrain (n.val : Int) = Kind.number ((readForm n.val).map kind) := by
      decide +kernel
    exact this ⟨n, by omega⟩
  · have hr : readForm k = none := by
      simp only [readForm, List.find?_eq_none, decide_eq_true_eq]
      intro f _; cases f <;> simp only [Landform.number] <;> omega
    rw [hr, Numbers.terrain, Numbers.answer, if_neg (by simp only [List.length_cons, List.length_nil]; omega)]
    rfl

theorem read_none (k : Int) (h : k ≤ 0 ∨ 13 < k) : Change.read k = none := by
  simp only [Change.read, List.find?_eq_none, decide_eq_true_eq]
  intro c _; cases c <;> simp only [Cover.number] <;> omega

theorem group_eq (k : Int) : Numbers.group k = Land.number ((Change.read k).map group) := by
  by_cases h : 1 ≤ k ∧ k ≤ 13
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ k)
    have : ∀ n : Fin 14, Numbers.group (n.val : Int) = Land.number ((Change.read n.val).map group) := by
      decide +kernel
    exact this ⟨n, by omega⟩
  · rw [read_none k (by omega), Numbers.group, Numbers.answer,
      if_neg (by simp only [List.length_cons, List.length_nil]; omega)]
    rfl

/-- 0 for every number that is not a class. -/
def cut (k : Int) : Int := if 1 ≤ k ∧ k ≤ 13 then k else 0

theorem read_cut (k : Int) : Change.read (cut k) = Change.read k := by
  unfold cut; split
  · rfl
  · rw [read_none 0 (by omega), read_none k (by omega)]

theorem best_range (u : Numbers.Best) (score key : Int → Int) (n : Nat) :
    -1 ≤ Numbers.best u score key n ∧ Numbers.best u score key n < n := by
  induction n with
  | zero => simp [Numbers.best]
  | succ n ih => simp only [Numbers.best]; repeat' split
                 all_goals omega

/-- The largest score, and the first of equal ones, or -1 when no score is above 0. -/
theorem best_largest (score : Int → Int) (n : Nat) :
    (Numbers.best ⟨true, 1⟩ score Numbers.no_key n = -1 ∧ ∀ i : Nat, i < n → score i < 1) ∨
    ∃ k : Nat, k < n ∧ Numbers.best ⟨true, 1⟩ score Numbers.no_key n = k ∧ 1 ≤ score k ∧
      ∀ i : Nat, i < n → score i ≤ score k ∧ (i < k → score i < score k) := by
  induction n with
  | zero => left; exact ⟨rfl, by omega⟩
  | succ n ih =>
    have less : ∀ i : Nat, i < n + 1 → i < n ∨ i = n := by omega
    rcases ih with ⟨e, m⟩ | ⟨k, hk, e, h1, m⟩
    · by_cases b : 1 ≤ score n
      · refine .inr ⟨n, by omega, by simp [Numbers.best, e, b], b, fun i hi => ?_⟩
        rcases less i hi with q | rfl
        · have := m i q; omega
        · omega
      · refine .inl ⟨by simp only [Numbers.best, e]; simp [b], fun i hi => ?_⟩
        rcases less i hi with q | rfl
        · exact m i q
        · omega
    · have k0 : ¬ (k : Int) < 0 := by omega
      by_cases b : score k < score n
      · refine .inr ⟨n, by omega, ?_, by omega, fun i hi => ?_⟩
        · have : 1 ≤ score n := by omega
          have : score n ≠ score k := by omega
          simp only [Numbers.best, e, Numbers.better]; simp [*]
        · rcases less i hi with q | rfl
          · have := m i q; omega
          · omega
      · refine .inr ⟨k, by omega, ?_, h1, fun i hi => ?_⟩
        · have : ¬ (n : Int) < k := by omega
          simp only [Numbers.best, e, Numbers.better, Numbers.no_key]; simp [*]
        · rcases less i hi with q | rfl
          · exact m i q
          · omega

/-- The class of two of the years, or the one that the tie takes. -/
def byCases (tie : Tie) (a b c : Int) : Int :=
  let lower := fun a b : Int => if a = 0 then b else if b = 0 then a else if a ≤ b then a else b
  let latest := if 0 < c then c else if 0 < b then b else a
  if 0 < a ∧ (a = b ∨ a = c) then a
  else if 0 < b ∧ b = c then b
  else match tie with
    | .lowest => lower (lower a b) c
    | .latest => latest
    | .noClass => if (a = 0 ∧ b = 0) ∨ (a = 0 ∧ c = 0) ∨ (b = 0 ∧ c = 0) then latest else 0

theorem votes_three (a b c v : Int) : Numbers.votes [a, b, c] v 3
    = (if a = v then 1 else 0) + (if b = v then 1 else 0) + (if c = v then 1 else 0) := by
  simp [Numbers.votes, Numbers.item]

/-- What the most frequent class is, for a list that has each class at `back v`. -/
theorem mode_three (a b c : Int) (order : List Int) (back : Int → Int) (ho : order.length = 13)
    (h1 : ∀ i : Nat, i < 13 → 1 ≤ Numbers.item order i ∧ Numbers.item order i ≤ 13)
    (h2 : ∀ v : Int, 1 ≤ v → v ≤ 13 → 0 ≤ back v ∧ back v < 13 ∧ Numbers.item order (back v) = v)
    (h3 : ∀ i : Nat, i < 13 → back (Numbers.item order i) = i) :
    let m := Numbers.mode [a, b, c] order 0
    let n := fun v : Int => (if a = v then 1 else 0) + (if b = v then 1 else 0) + (if c = v then (1 : Int) else 0)
    (m = 0 ∧ ∀ v, 1 ≤ v → v ≤ 13 → n v < 1) ∨
    (1 ≤ m ∧ m ≤ 13 ∧ 1 ≤ n m ∧ ∀ v, 1 ≤ v → v ≤ 13 → n v ≤ n m ∧ (back v < back m → n v < n m)) := by
  have top := best_largest (fun k => Numbers.votes [a, b, c] (Numbers.item order k) 3) 13
  simp only [votes_three] at top
  have e : Numbers.mode [a, b, c] order 0 = (let w := Numbers.best ⟨true, 1⟩ (fun k => (if a = Numbers.item order k then 1 else 0) + (if b = Numbers.item order k then 1 else 0)
      + (if c = Numbers.item order k then 1 else 0)) Numbers.no_key 13; if w < 0 then 0 else Numbers.item order w) := by
    have : ([a, b, c] : List Int).length = 3 := rfl
    simp only [Numbers.mode, ho, this, votes_three]
  simp only [e]
  rcases top with ⟨w, m⟩ | ⟨k, hk, w, p, m⟩
  · refine .inl ⟨by simp [w], fun v l r => ?_⟩
    have q := h2 v l r
    have := m (back v).toNat (by omega)
    rwa [Int.toNat_of_nonneg q.1, q.2.2] at this
  · refine .inr ?_
    simp only [w, if_neg (by omega : ¬ (k : Int) < 0)]
    refine ⟨(h1 k hk).1, (h1 k hk).2, p, fun v l r => ?_⟩
    have q := h2 v l r
    have := m (back v).toNat (by omega)
    rw [Int.toNat_of_nonneg q.1, q.2.2] at this
    refine ⟨this.1, fun z => this.2 ?_⟩
    rw [h3 k hk] at z; omega

/-- How many of three years have a class. -/
def times (a b c v : Int) : Int := (if a = v then 1 else 0) + (if b = v then 1 else 0) + (if c = v then 1 else 0)

theorem mode_up (a b c : Int) : let m := Numbers.mode [a, b, c] Numbers.upward 0
    (m = 0 ∧ ∀ v, 1 ≤ v → v ≤ 13 → times a b c v < 1) ∨
    (1 ≤ m ∧ m ≤ 13 ∧ 1 ≤ times a b c m ∧ ∀ v, 1 ≤ v → v ≤ 13 → times a b c v ≤ times a b c m ∧ (v < m → times a b c v < times a b c m)) := by
  have := mode_three a b c Numbers.upward (· - 1) rfl
    (by intro i hi
        have : ∀ i : Fin 13, 1 ≤ Numbers.item Numbers.upward i.val ∧ Numbers.item Numbers.upward i.val ≤ 13 := by decide
        exact this ⟨i, hi⟩)
    (by intro v l r
        have : ∀ i : Fin 13, Numbers.item Numbers.upward (i.val : Int) = i.val + 1 := by decide
        have := this ⟨(v - 1).toNat, by omega⟩
        simp only [Int.toNat_of_nonneg (by omega : 0 ≤ v - 1)] at this
        exact ⟨by omega, by omega, by omega⟩)
    (by intro i hi
        have : ∀ i : Fin 13, Numbers.item Numbers.upward i.val - 1 = i.val := by decide
        exact this ⟨i, hi⟩)
  refine this.imp id fun h => ⟨h.1, h.2.1, h.2.2.1, fun v l r => ⟨(h.2.2.2 v l r).1, fun q => (h.2.2.2 v l r).2 (by omega)⟩⟩

theorem mode_down (a b c : Int) : let m := Numbers.mode [a, b, c] Numbers.downward 0
    (m = 0 ∧ ∀ v, 1 ≤ v → v ≤ 13 → times a b c v < 1) ∨
    (1 ≤ m ∧ m ≤ 13 ∧ 1 ≤ times a b c m ∧ ∀ v, 1 ≤ v → v ≤ 13 → times a b c v ≤ times a b c m ∧ (m < v → times a b c v < times a b c m)) := by
  have := mode_three a b c Numbers.downward (13 - ·) rfl
    (by intro i hi
        have : ∀ i : Fin 13, 1 ≤ Numbers.item Numbers.downward i.val ∧ Numbers.item Numbers.downward i.val ≤ 13 := by decide
        exact this ⟨i, hi⟩)
    (by intro v l r
        have : ∀ i : Fin 13, Numbers.item Numbers.downward (i.val : Int) = 13 - i.val := by decide
        have := this ⟨(13 - v).toNat, by omega⟩
        simp only [Int.toNat_of_nonneg (by omega : 0 ≤ 13 - v)] at this
        exact ⟨by omega, by omega, by omega⟩)
    (by intro i hi
        have : ∀ i : Fin 13, 13 - Numbers.item Numbers.downward i.val = i.val := by decide
        exact this ⟨i, hi⟩)
  refine this.imp id fun h => ⟨h.1, h.2.1, h.2.2.1, fun v l r => ⟨(h.2.2.2 v l r).1, fun q => (h.2.2.2 v l r).2 (by omega)⟩⟩

/-- The latest of three places with the largest score. -/
theorem best_recent (s : Int → Int) : Numbers.best ⟨true, 1⟩ s (Numbers.item Numbers.recent) 3
    = if 1 ≤ s 2 ∧ s 1 ≤ s 2 ∧ s 0 ≤ s 2 then 2 else if 1 ≤ s 1 ∧ s 0 ≤ s 1 then 1 else if 1 ≤ s 0 then 0 else -1 := by
  have k0 : Numbers.item Numbers.recent 0 = 2 := rfl
  have k1 : Numbers.item Numbers.recent 1 = 1 := rfl
  have k2 : Numbers.item Numbers.recent 2 = 0 := rfl
  have b1 : Numbers.best ⟨true, 1⟩ s (Numbers.item Numbers.recent) 1 = if 1 ≤ s 0 then 0 else -1 := by
    simp [Numbers.best]; grind
  have b2 : Numbers.best ⟨true, 1⟩ s (Numbers.item Numbers.recent) 2
      = if 1 ≤ s 1 ∧ s 0 ≤ s 1 then 1 else if 1 ≤ s 0 then 0 else -1 := by
    rw [Numbers.best, b1]
    by_cases h : 1 ≤ s 0 <;> simp [h, Numbers.better, k0, k1] <;> grind
  rw [Numbers.best, b2]
  by_cases h : 1 ≤ s 1 ∧ s 0 ≤ s 1
  · simp [h, Numbers.better, k1, k2]; grind
  · by_cases g : 1 ≤ s 0 <;> simp [h, g, Numbers.better, k0, k2] <;> grind

/-- Counting votes and the rule by cases give the same class, and a number that is no class
    has no vote. -/
theorem usual_cases (t : Tie) (a b c : Int) :
    Numbers.usual t a b c = byCases t (cut a) (cut b) (cut c) := by
  cases t with
  | lowest =>
    have u := mode_up a b c
    simp only [Numbers.usual, byCases] at *
    generalize Numbers.mode [a, b, c] Numbers.upward 0 = m at *
    simp only [times] at u
    unfold cut
    rcases u with ⟨rfl, u⟩ | ⟨l, r, o, u⟩ <;> have ua := u a <;> have ub := u b <;> have uc := u c <;> clear u <;> grind (splits := 40)
  | noClass =>
    have u := mode_up a b c
    have d := mode_down a b c
    simp only [Numbers.usual, byCases] at *
    generalize Numbers.mode [a, b, c] Numbers.upward 0 = m at *
    generalize Numbers.mode [a, b, c] Numbers.downward 0 = k at *
    simp only [times] at u d
    unfold cut
    rcases u with ⟨rfl, u⟩ | ⟨l, r, o, u⟩ <;> rcases d with ⟨rfl, d⟩ | ⟨l', r', o', d⟩ <;>
      have ua := u a <;> have ub := u b <;> have uc := u c <;> have da := d a <;> have db := d b <;> have dc := d c <;>
      clear u d <;> grind (splits := 40)
  | latest =>
    have i0 : Numbers.item [a, b, c] 0 = a := rfl
    have i1 : Numbers.item [a, b, c] 1 = b := rfl
    have i2 : Numbers.item [a, b, c] 2 = c := rfl
    have l3 : ([a, b, c] : List Int).length = 3 := rfl
    simp only [Numbers.usual, byCases, Numbers.mode_place, l3, votes_three]
    rw [best_recent]
    simp only [i0, i1, i2]
    unfold cut
    by_cases ha : 1 ≤ a ∧ a ≤ 13 <;> by_cases hb : 1 ≤ b ∧ b ≤ 13 <;> by_cases hc : 1 ≤ c ∧ c ≤ 13 <;>
      simp only [ha, hb, hc, if_true, if_false, and_self, and_true] <;>
      grind (splits := 40)
/-- The class for three years, for any whole numbers. -/
theorem usual_eq (t : Tie) (a b c : Int) :
    Change.read (Numbers.usual t a b c) = usual t [Change.read a, Change.read b, Change.read c] := by
  have key : ∀ t : Tie, ∀ x y z : Fin 14,
      Change.read (byCases t (x.val : Int) y.val z.val) = usual t [Change.read x.val, Change.read y.val, Change.read z.val] := by
    intro t; cases t <;> decide +kernel
  have fin : ∀ k : Int, ∃ n : Fin 14, cut k = (n.val : Int) := by
    intro k
    have : 0 ≤ cut k ∧ cut k ≤ 13 := by unfold cut; split <;> omega
    exact ⟨⟨(cut k).toNat, by omega⟩, by simp only; omega⟩
  obtain ⟨x, hx⟩ := fin a
  obtain ⟨y, hy⟩ := fin b
  obtain ⟨z, hz⟩ := fin c
  rw [usual_cases, ← read_cut a, ← read_cut b, ← read_cut c, hx, hy, hz]
  exact key t x y z

/-- Two years of 14 and one of trees are trees. -/
theorem above_13 (t : Tie) : Numbers.group (Numbers.usual t 14 14 6) = 6 := by cases t <;> decide +kernel

theorem is_class_eq (k : Int) : Numbers.is_class k = (Change.read k).isSome := by
  by_cases h : 1 ≤ k ∧ k ≤ 13
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ k)
    have : ∀ n : Fin 14, Numbers.is_class (n.val : Int) = (Change.read n.val).isSome := by decide +kernel
    exact this ⟨n, by omega⟩
  · rw [read_none k (by omega)]
    simp only [Numbers.is_class, Option.isSome_none, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega

/-- The code of a pixel says what the pixel is, for any whole numbers. -/
theorem code_eq (side : Side) (t : Tie) (inside : Bool) (f a b c : Int) :
    Numbers.code side t inside f a b c
      = (spot side t ⟨inside, readForm f, [Change.read a, Change.read b, Change.read c]⟩).number := by
  cases inside with
  | false => rfl
  | true =>
    have m : (Numbers.is_class a || Numbers.is_class b || Numbers.is_class c)
        = mapped [Change.read a, Change.read b, Change.read c] := by
      simp [is_class_eq, mapped, Bool.or_assoc]
    simp only [Numbers.code, spot, terrain_eq, group_eq, usual_eq, m]
    generalize mapped [Change.read a, Change.read b, Change.read c] = q
    cases readForm f with
    | none => cases side <;> rfl
    | some f => cases side <;> cases f <;> cases q <;> rfl

/-! ### Areas -/

/-- The area of the pixels with a code. -/
def codeArea (side : Side) (t : Tie) (z : List (Pixel Ground)) (k : Int) : Rat :=
  areaOf (fun g => decide ((spot side t g).number = k)) z

/-- What a pixel is on the map of landforms: its landform, 14 without one, 15 outside. -/
def formNumber (g : Ground) : Int := if g.inside then ((g.form.map Landform.number).getD 14) else 15

def formArea (z : List (Pixel Ground)) (k : Int) : Rat := areaOf (fun g => decide (formNumber g = k)) z

/-- The areas of the groups are those of the pixels of the groups, and the divisor is the area
    of the land that shares are taken of. -/
theorem side_parts_eq (own empty : Bool) (side : Side) (t : Tie) (z : List (Pixel Ground)) (area : Int → Int)
    (h : ∀ g, (area g : Rat) = codeArea side t z g) :
    ((Numbers.side_parts own empty area).1.map fun a : Int => (a : Rat))
      = lands.map (fun l => areaOf (fun g => decide (spot side t g = .here (some l))) z) ∧
    ((Numbers.side_parts own empty area).2 : Rat) = areaOf (fun g => inWhole own empty (spot side t g)) z := by
  constructor
  · have one : ∀ l : Land, areaOf (fun g => decide (spot side t g = .here (some l))) z = codeArea side t z (Land.number (some l)) := by
      intro l; unfold codeArea; congr 1; funext g
      rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
      generalize spot side t g = s
      constructor
      · rintro rfl; rfl
      · intro e
        cases s with
        | here m => cases m with
          | none => cases l <;> simp [Spot.number, Land.number] at e
          | some m => cases l <;> cases m <;> first | rfl | simp [Spot.number, Land.number] at e
        | _ => cases l <;> simp [Spot.number, Land.number] at e
    simp only [Numbers.side_parts, List.map_cons, List.map_nil, lands, one, h]; rfl
  · have sum : ∀ vs : List Int, vs.Nodup → (∀ s : Spot, (vs.any fun v => decide (s.number = v)) = inWhole own empty s) →
        (vs.map (codeArea side t z)).sum = areaOf (fun g => inWhole own empty (spot side t g)) z := by
      intro vs nd hv
      rw [← funext fun g => hv (spot side t g)]
      exact (Change.areaOf_any (fun g => (spot side t g).number) vs nd z).symm
    have all : ∀ s : Spot, ((([1, 2, 3, 4, 5, 6, 7, 8, 11] : List Int) ++ (if own then [] else [9]) ++ (if empty then 12 :: (if own then [] else [13]) else [])).any
        fun v => decide (s.number = v)) = inWhole own empty s := by
      intro s
      cases s with
      | here l => cases l with
        | none => cases own <;> cases empty <;> rfl
        | some l => cases l <;> cases own <;> cases empty <;> rfl
      | _ => cases own <;> cases empty <;> rfl
    rw [← sum (([1, 2, 3, 4, 5, 6, 7, 8, 11] : List Int) ++ (if own then [] else [9]) ++ (if empty then 12 :: (if own then [] else [13]) else []))
      (by cases own <;> cases empty <;> decide) all]
    cases own <;> cases empty <;>
      simp only [Numbers.side_parts, Numbers.item, if_true, if_false, Bool.false_eq_true, List.cons_append, List.nil_append,
        List.append_nil, Rat.intCast_add, ← h, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;>
      simp <;> grind

theorem terrain_parts_eq (z : List (Pixel Ground)) (area : Int → Int) (h : ∀ g, (area g : Rat) = formArea z g) :
    ((Numbers.terrain_parts area).1.map fun a : Int => (a : Rat))
      = kinds.map (fun k => areaOf (fun g => g.inside && decide (g.form.map kind = some k)) z) ∧
    ((Numbers.terrain_parts area).2 : Rat) = areaOf (fun g => g.inside && g.form.isSome) z := by
  have k0 : Numbers.kind_area area 0 15 = area 6 := by
    simp [Numbers.kind_area, Numbers.terrain, Numbers.answer, Numbers.item]
  have k1 : Numbers.kind_area area 1 15 = area 5 := by
    simp [Numbers.kind_area, Numbers.terrain, Numbers.answer, Numbers.item]
  have k2 : Numbers.kind_area area 2 15 = area 3 + area 7 + area 10 + area 11 := by
    simp [Numbers.kind_area, Numbers.terrain, Numbers.answer, Numbers.item]
  have k3 : Numbers.kind_area area 3 15 = area 1 + area 2 + area 4 + area 9 := by
    simp [Numbers.kind_area, Numbers.terrain, Numbers.answer, Numbers.item]
  have k4 : Numbers.kind_area area 4 15 = area 8 := by
    simp [Numbers.kind_area, Numbers.terrain, Numbers.answer, Numbers.item]
  have sum : ∀ (vs : List Int) (p : Ground → Bool), vs.Nodup → (∀ g, (vs.any fun v => decide (formNumber g = v)) = p g) →
      areaOf p z = (vs.map (formArea z)).sum := by
    intro vs p nd hv
    rw [← funext hv]
    exact Change.areaOf_any formNumber vs nd z
  have pw : ∀ (vs : List Int) (p : Option Landform → Bool), 15 ∉ vs → p none = false → 14 ∉ vs →
      (∀ f : Landform, (vs.any fun v => decide (f.number = v)) = p (some f)) →
      ∀ g : Ground, (vs.any fun v => decide (formNumber g = v)) = (g.inside && p g.form) := by
    intro vs p h15 hn h14 hf g
    obtain ⟨i, f, y⟩ := g
    cases i with
    | false => simpa [formNumber] using fun v hv (e : 15 = v) => h15 (by rw [e]; exact hv)
    | true => cases f with
      | none => simpa [formNumber, hn] using fun v hv (e : 14 = v) => h14 (by rw [e]; exact hv)
      | some f => simpa [formNumber] using hf f
  have s0 := sum [6] _ (by decide) (pw [6] (fun f => decide (f.map kind = some .slopes)) (by decide) (by decide) (by decide) (by intro f; cases f <;> decide))
  have s1 := sum [5] _ (by decide) (pw [5] (fun f => decide (f.map kind = some .plains)) (by decide) (by decide) (by decide) (by intro f; cases f <;> decide))
  have s2 := sum [3, 7, 10, 11] _ (by decide) (pw [3, 7, 10, 11] (fun f => decide (f.map kind = some .ridges)) (by decide) (by decide) (by decide) (by intro f; cases f <;> decide))
  have s3 := sum [1, 2, 4, 9] _ (by decide) (pw [1, 2, 4, 9] (fun f => decide (f.map kind = some .valleys)) (by decide) (by decide) (by decide) (by intro f; cases f <;> decide))
  have s4 := sum [8] _ (by decide) (pw [8] (fun f => decide (f.map kind = some .hillSlopes)) (by decide) (by decide) (by decide) (by intro f; cases f <;> decide))
  have sw := sum [6, 5, 3, 7, 10, 11, 1, 2, 4, 9, 8] _ (by decide) (pw [6, 5, 3, 7, 10, 11, 1, 2, 4, 9, 8] Option.isSome (by decide) (by decide) (by decide) (by intro f; cases f <;> decide))
  constructor
  · simp only [Numbers.terrain_parts, k0, k1, k2, k3, k4, kinds, List.map_cons, List.map_nil, s0, s1, s2, s3, s4,
      Rat.intCast_add, h, List.sum_cons, List.sum_nil, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind
  · rw [sw]
    simp only [Numbers.terrain_parts, k0, k1, k2, k3, k4, Numbers.item]
    simp
    simp only [h]
    grind

/-! ### The nearest centre -/

def point (v : List Int) : Point := v.map fun n : Int => (n : Rat)

/-- The squared distance of whole numbers. -/
def far (y c : List Int) : Int :=
  match y, c with
  | y :: ys, c :: cs => (y - c) * (y - c) + far ys cs
  | _, _ => 0

theorem far_eq (y c : List Int) : (far y c : Rat) = dist2 (point y) (point c) := by
  induction y generalizing c with
  | nil => simp only [far, point, List.map_nil, dist2]; rfl
  | cons y ys ih =>
    cases c with
    | nil => simp only [far, point, List.map_nil, List.map_cons, dist2]; rfl
    | cons c cs =>
      have := ih cs
      simp only [point] at this
      simp only [far, point, List.map_cons, dist2, Rat.intCast_add, Rat.intCast_mul, Rat.intCast_sub, this]

/-- The shares that count: on slopes three of the seven. -/
def used (slopes : Bool) (x : List α) : List α :=
  match slopes, x with
  | true, [a, _, c, _, _, f, _] => [a, c, f]
  | _, x => x

/-- Five shares for the terrain, seven for plains, and three of seven for slopes. -/
def Fits (slopes : Bool) (n size : Nat) : Prop :=
  (slopes = false ∧ n = 5 ∧ size = 5) ∨ (slopes = false ∧ n = 7 ∧ size = 7) ∨ (slopes = true ∧ n = 7 ∧ size = 3)

theorem distance_eq (slopes : Bool) (x c : List Int) (h : Fits slopes x.length c.length) :
    Numbers.distance slopes x c c.length = far (used slopes x) c := by
  rcases h with ⟨rfl, hx, hc⟩ | ⟨rfl, hx, hc⟩ | ⟨rfl, hx, hc⟩
  · match x, hx, c, hc with
    | [_, _, _, _, _], _, [_, _, _, _, _], _ =>
      simp [Numbers.distance, Numbers.item, Numbers.place, Numbers.square, used, far, Int.add_assoc]
  · match x, hx, c, hc with
    | [_, _, _, _, _, _, _], _, [_, _, _, _, _, _, _], _ =>
      simp [Numbers.distance, Numbers.item, Numbers.place, Numbers.square, used, far, Int.add_assoc]
  · match x, hx, c, hc with
    | [_, _, _, _, _, _, _], _, [_, _, _], _ =>
      simp [Numbers.distance, Numbers.item, Numbers.place, Numbers.square, used, far, Int.add_assoc]

theorem far_nonneg (y c : List Int) : 0 ≤ far y c := by
  have square : ∀ d : Int, 0 ≤ d * d := by
    intro d
    rcases Int.le_total 0 d with h | h
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
  induction y generalizing c with
  | nil => simp [far]
  | cons y ys ih => cases c with
    | nil => simp [far]
    | cons c cs => have := ih cs; have := square (y - c); simp only [far]; omega

/-- The smallest score, and the first of equal ones. -/
theorem best_smallest (score : Int → Int) (n : Nat) (h : ∀ i : Nat, i < n → 0 ≤ score i) (h0 : 0 < n) :
    ∃ k : Nat, k < n ∧ Numbers.best ⟨false, 0⟩ score Numbers.no_key n = k ∧
      ∀ i : Nat, i < n → score k ≤ score i ∧ (i < k → score k < score i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hn := h n (by omega)
    by_cases z : n = 0
    · subst z
      exact ⟨0, by omega, by simp only [Numbers.best]; simp_all, fun i hi => by
        have : i = 0 := by omega
        subst this; exact ⟨Int.le_refl _, by omega⟩⟩
    obtain ⟨k, hk, e, m⟩ := ih (fun i hi => h i (by omega)) (by omega)
    have mk := m k hk
    by_cases b : score n < score k
    · refine ⟨n, by omega, ?_, fun i hi => ?_⟩
      · simp only [Numbers.best, e, Numbers.better, Numbers.no_key]
        simp [hn, b, Int.ne_of_lt b]
      · by_cases q : i = n
        · subst q; exact ⟨Int.le_refl _, by omega⟩
        · have := m i (by omega); constructor <;> omega
    · refine ⟨k, by omega, ?_, fun i hi => ?_⟩
      · simp only [Numbers.best, e, Numbers.better, Numbers.no_key]
        have : ¬ (k : Int) < 0 := by omega
        have : ¬ (n : Int) < k := by omega
        simp [*]
      · by_cases q : i = n
        · subst q; exact ⟨by omega, by omega⟩
        · exact m i (by omega)

/-- The centre with a number. There is none for -1. -/
def numbered (cs : List α) (k : Int) : Option α := if k < 0 then none else cs[k.toNat]?

/-- A table of whole numbers, with `size` numbers for each centre. -/
def Sized (slopes : Bool) (n : Nat) (T : List (List Int)) : Prop := ∀ c ∈ T, Fits slopes n c.length

theorem far_at (slopes : Bool) (x : List Int) (T : List (List Int)) (hT : Sized slopes x.length T) (i : Nat)
    (hi : i < T.length) : Numbers.far slopes x T i = far (used slopes x) T[i] := by
  have e : Numbers.centre T i = T[i] := by simp [Numbers.centre, hi]
  rw [Numbers.far, if_pos (by omega), e, distance_eq _ _ _ (hT _ (List.getElem_mem hi))]

/-- For the same shares and centres in whole numbers, both parts have the same label. -/
theorem nearest_eq (slopes : Bool) (x : List Int) (T : List (List Int)) (cs : List (Centre ι))
    (hT : Sized slopes x.length T) (h : cs.map (·.place) = T.map point) :
    nearest cs (point (used slopes x)) = numbered cs (Numbers.nearest slopes x T) := by
  have len : cs.length = T.length := by simpa using congrArg List.length h
  have at_ : ∀ i (hi : i < cs.length), dist2 (point (used slopes x)) cs[i].place
      = ((Numbers.far slopes x T i : Int) : Rat) := by
    intro i hi
    have : (cs.map (·.place))[i]'(by simpa using hi) = (T.map point)[i]'(by simp; omega) := by simp only [h]
    simp only [List.getElem_map] at this
    rw [this, far_at slopes x T hT i (by omega), far_eq]
  by_cases z : T.length = 0
  · have : cs = [] := List.length_eq_zero_iff.mp (by omega)
    subst this
    simp [nearest, numbered, Numbers.nearest, z, Numbers.best]
  obtain ⟨k, hk, e, m⟩ := best_smallest (Numbers.far slopes x T) T.length (fun i hi => by
    rw [far_at slopes x T hT i hi]; exact far_nonneg _ _) (by omega)
  rw [Numbers.nearest, e, numbered, if_neg (by omega), Int.toNat_natCast, List.getElem?_eq_getElem (by omega), nearest,
    List.find?_eq_some_iff_getElem]
  constructor
  · simp only [List.all_eq_true, decide_eq_true_eq]
    intro d hd
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
    rw [at_, at_, Rat.intCast_le_intCast]
    exact (m i (by omega)).1
  · refine ⟨k, by omega, rfl, fun j hj => ?_⟩
    simp only [Bool.not_eq_true', List.all_eq_false, decide_eq_true_eq]
    refine ⟨cs[k], List.getElem_mem _, ?_⟩
    rw [at_, at_, Rat.intCast_le_intCast]
    have := (m j (by omega)).2 hj
    omega

/-! ### The published choices -/

def terrainTable : List (List Int) := [[3626, 2104, 1216, 1739, 1315], [917, 8430, 352, 217, 83],
  [850, 105, 2376, 3799, 2869], [2230, 5612, 851, 731, 575]]

/-- Zone 8. -/
def plainTable : List (List Int) := [[214, 754, 947, 3572, 939, 2153, 411], [69, 1416, 254, 673, 90, 4746, 867],
  [79, 3987, 244, 758, 44, 2431, 1148]]
def slopeTable : List (List Int) := [[17, 78, 1824], [0, 0, 5614]]

theorem tables_eq : terrainCentres.map (·.place) = terrainTable.map point ∧
    plainCentres.map (·.place) = plainTable.map point ∧ slopeCentres.map (·.place) = slopeTable.map point := by
  decide +kernel

/-- The terrain labels with a label on a side. -/
def withLabel : Side → List Int
  | .plains => [0, 1, 3]
  | .slopes => [0, 3]

/-- Areas in square centimetres and the limit in hectares. -/
theorem asked_eq (side : Side) (size : Int) (i : Nat) (hi : i < terrainCentres.length) :
    Numbers.asked 40_000_000_000 size i (withLabel side)
      = labelled side (hectares (size / 10000)) terrainCentres[i].name := by
  have h : (400 < hectares ((size : Rat) / 10000)) ↔ 40_000_000_000 < size := by
    rw [hectares, Rat.lt_div_iff (by decide), Rat.lt_div_iff (by decide),
      show (400 * 10000 * 10000 : Rat) = ((40000000000 : Int) : Rat) by decide +kernel, Rat.intCast_lt_intCast]
  simp only [Numbers.asked, labelled, h, Bool.and_assoc]
  congr 1
  have : ∀ side, ∀ i : Fin 4, (decide (0 ≤ (i.val : Int)) && (withLabel side).contains (i.val : Int))
      = match (motive := Side → TerrainLabel → Bool) side, terrainCentres[i.val].name with
        | _, .slopesAndHills | _, .plainsAndSlopes | .plains, .mostlyPlains => true
        | _, _ => false := by
    intro side; cases side <;> decide +kernel
  exact this side ⟨i, hi⟩

/-! ## Rounding

The program knows the shares rounded down and the centres rounded to the nearest. -/

/-- Each share `x` is rounded down to `y`, by less than `u`. -/
def Down (u : Rat) : Point → Point → Prop
  | x :: xs, y :: ys => (y ≤ x ∧ x < y + u) ∧ Down u xs ys
  | [], [] => True
  | _, _ => False

/-- No coordinate differs by more than `h`. -/
def Close (h : Rat) : Point → Point → Prop
  | x :: xs, y :: ys => (y - h ≤ x ∧ x ≤ y + h) ∧ Close h xs ys
  | [], [] => True
  | _, _ => False

/-- How far `q` is above `p`, and 0 if it is not. -/
def over (p q : Rat) : Rat := if p ≤ q then q - p else 0

def apart (p q : Rat) : Rat := if p ≤ q then q - p else p - q

/-- How much closer `x` is to `a` than to `b`, in squared distance. -/
def lead (x a b : Point) : Rat := dist2 x b - dist2 x a

/-- What rounding can take from the lead of `a` over `b`, for shares rounded down to `y`
    with step `u` and centres rounded by at most `h`. -/
def margin (u h : Rat) : Point → Point → Point → Rat
  | y :: ys, a :: as, b :: bs =>
    2 * u * over a b + 2 * h * (apart y a + apart y b) + 4 * u * h + margin u h ys as bs
  | _, _, _ => 0

theorem coordinate_margin (u h x y a b a' b' : Rat) (hh : 0 ≤ h) (hu : h ≤ u) (hx : y ≤ x ∧ x < y + u)
    (ha : a - h ≤ a' ∧ a' ≤ a + h) (hb : b - h ≤ b' ∧ b' ≤ b + h) :
    (y - b) * (y - b) - (y - a) * (y - a) - (2 * u * over a b + 2 * h * (apart y a + apart y b) + 4 * u * h)
      ≤ (x - b') * (x - b') - (x - a') * (x - a') := by
  -- e, p, q: what was rounded away
  obtain ⟨e, rfl⟩ : ∃ e, x = y + e := ⟨x - y, by grind⟩
  obtain ⟨p, rfl⟩ : ∃ p, a' = a + p := ⟨a' - a, by grind⟩
  obtain ⟨q, rfl⟩ : ∃ q, b' = b + q := ⟨b' - b, by grind⟩
  have e0 : 0 ≤ e := by grind
  have e1 : 0 ≤ u - e := by grind
  have p0 : 0 ≤ h + p := by grind
  have p1 : 0 ≤ h - p := by grind
  have q0 : 0 ≤ h + q := by grind
  have q1 : 0 ≤ h - q := by grind
  have shares : -(u * over a b) ≤ e * (a - b) := by
    unfold over; split
    · have := Rat.mul_nonneg e1 (by grind : 0 ≤ b - a); grind
    · have := Rat.mul_nonneg e0 (by grind : 0 ≤ a - b); grind
  have near : -(h * apart y a) ≤ p * (y - a) := by
    unfold apart; split
    · have := Rat.mul_nonneg p1 (by grind : 0 ≤ a - y); grind
    · have := Rat.mul_nonneg p0 (by grind : 0 ≤ y - a); grind
  have far : -(h * apart y b) ≤ -(q * (y - b)) := by
    unfold apart; split
    · have := Rat.mul_nonneg q0 (by grind : 0 ≤ b - y); grind
    · have := Rat.mul_nonneg q1 (by grind : 0 ≤ y - b); grind
  have both : -(4 * u * h) ≤ (q - e) * (q - e) - (p - e) * (p - e) := by
    have s1 : (p - e) * (p - e) ≤ (h + e) * (h + e) := by
      have := Rat.mul_nonneg (by grind : 0 ≤ h + 2 * e - p) p0; grind
    by_cases c : h ≤ e
    · have s2 := Rat.mul_nonneg (by grind : 0 ≤ 2 * e - h - q) q1
      have s3 := Rat.mul_nonneg hh e1
      grind
    · have s2 := Rat.mul_nonneg (by grind : 0 ≤ h - e) (by grind : 0 ≤ u)
      have s3 := Rat.mul_nonneg (by grind : 0 ≤ h + e) (by grind : 0 ≤ 2 * u - (h + e))
      have s4 : 0 ≤ (q - e) * (q - e) := by
        by_cases w : 0 ≤ q - e
        · exact Rat.mul_nonneg w w
        · have := Rat.mul_nonneg (by grind : 0 ≤ e - q) (by grind : 0 ≤ e - q); grind
      grind
  grind

/-- The true lead is at least the computed one less the margin. -/
theorem lead_rounded (u h : Rat) (hh : 0 ≤ h) (hu : h ≤ u) (x y a b a' b' : Point) (hx : Down u x y)
    (ha : Close h a' a) (hb : Close h b' b) (la : a.length = y.length) (lb : b.length = y.length) :
    lead y a b - margin u h y a b ≤ lead x a' b' := by
  induction y generalizing x a b a' b' with
  | nil =>
    cases x <;> simp only [Down] at hx
    simp only [lead, dist2, margin]; grind
  | cons y ys ih =>
    cases x with
    | nil => simp [Down] at hx
    | cons x xs =>
      cases a with
      | nil => simp at la
      | cons a as =>
        cases b with
        | nil => simp at lb
        | cons b bs =>
          cases a' with
          | nil => simp [Close] at ha
          | cons a' as' =>
            cases b' with
            | nil => simp [Close] at hb
            | cons b' bs' =>
              simp only [Down] at hx
              simp only [Close] at ha hb
              have := ih xs as bs as' bs' hx.2 ha.2 hb.2 (by simpa using la) (by simpa using lb)
              have := coordinate_margin u h x y a b a' b' hh hu hx.1 ha.1 hb.1
              simp only [lead, dist2, margin] at *
              grind

/-- A centre that is nearer than every other one is found, wherever it is in the list. -/
theorem nearest_of_lead (cs : List (Centre ι)) (x : Point) (c : Centre ι) (hc : c ∈ cs)
    (h : ∀ d ∈ cs, d ≠ c → 0 < lead x c.place d.place) : nearest cs x = some c := by
  cases e : nearest cs x with
  | none =>
    have := List.find?_eq_none.mp e c hc
    simp only [List.all_eq_true, decide_eq_true_eq] at this
    exact absurd (fun d hd => by
      by_cases q : d = c
      · rw [q]; exact Rat.le_refl
      · have := h d hd q; unfold lead at this; grind) this
  | some d =>
    by_cases q : d = c
    · rw [q]
    · have h1 := h d (List.mem_of_find?_eq_some e) q
      have h2 := List.find?_some e
      simp only [List.all_eq_true, decide_eq_true_eq] at h2
      have := h2 c hc
      unfold lead at h1; grind

/-- When a label is safe. `round` gives the centre that the program has for an exact one.
    If the lead over every other centre is more than the margin, then the exact shares and
    the exact centres give the label that the program finds. -/
theorem label_safe (u h : Rat) (hh : 0 ≤ h) (hu : h ≤ u) (cs : List (Centre ι)) (round : Centre ι → Centre ι)
    (x y : Point) (hx : Down u x y)
    (hr : ∀ d ∈ cs, Close h d.place (round d).place ∧ (round d).place.length = y.length)
    (c : Centre ι) (hc : c ∈ cs)
    (gap : ∀ d ∈ cs, d ≠ c → margin u h y (round c).place (round d).place < lead y (round c).place (round d).place) :
    nearest cs x = some c := by
  refine nearest_of_lead cs x c hc fun d hd ne => ?_
  have := lead_rounded u h hh hu x y _ _ _ _ hx (hr c hc).1 (hr d hd).1 (hr c hc).2 (hr d hd).2
  have := gap d hd ne
  grind

/-! ### The margin in whole numbers

With shares rounded down to whole numbers and centres rounded to the nearest whole
number the margin is a whole number, that a program can compute without rounding. -/

def slack : List Int → List Int → List Int → Int
  | y :: ys, a :: as, b :: bs =>
    2 * (if a ≤ b then b - a else 0) + (if y ≤ a then a - y else y - a) + (if y ≤ b then b - y else y - b) + 2
      + slack ys as bs
  | _, _, _ => 0

theorem slack_eq (y a b : List Int) : (slack y a b : Rat) = margin 1 (1 / 2) (point y) (point a) (point b) := by
  induction y generalizing a b with
  | nil => simp only [slack, point, List.map_nil, margin]; rfl
  | cons y ys ih =>
    cases a with
    | nil => simp only [slack, point, List.map_nil, List.map_cons, margin]; rfl
    | cons a as =>
      cases b with
      | nil => simp only [slack, point, List.map_nil, List.map_cons, margin]; rfl
      | cons b bs =>
        have := ih as bs
        simp only [point] at this
        simp only [slack, point, List.map_cons, margin, over, apart, Rat.intCast_add, Rat.intCast_mul, this,
          Rat.intCast_le_intCast]
        split <;> split <;> split <;> simp only [Rat.intCast_sub, Rat.intCast_ofNat] <;> grind

/-- Shares and centres that add up to at most 100% have a margin of at most 60,000, and 2
    for each share. -/
theorem slack_le (y a b : List Int) (hy : ∀ v ∈ y, 0 ≤ v) (ha : ∀ v ∈ a, 0 ≤ v) (hb : ∀ v ∈ b, 0 ≤ v) :
    slack y a b ≤ 2 * y.sum + a.sum + 3 * b.sum + 2 * y.length := by
  have pos : ∀ v : List Int, (∀ i ∈ v, 0 ≤ i) → 0 ≤ v.sum := by
    intro v h; induction v with
    | nil => simp
    | cons i v ih =>
      have := h i (by simp); have := ih fun j hj => h j (by simp [hj])
      simp only [List.sum_cons]; omega
  induction y generalizing a b with
  | nil => have := pos a ha; have := pos b hb; simp only [slack, List.sum_nil, List.length_nil]; omega
  | cons y ys ih =>
    have := pos _ hy; have := pos _ ha; have := pos _ hb
    cases a with
    | nil => simp only [slack, List.length_cons]; omega
    | cons a as =>
      cases b with
      | nil => simp only [slack, List.length_cons]; omega
      | cons b bs =>
        have := ih as bs (fun j hj => hy j (by simp [hj])) (fun j hj => ha j (by simp [hj])) (fun j hj => hb j (by simp [hj]))
        have := hy y (by simp); have := ha a (by simp); have := hb b (by simp)
        simp only [slack, List.sum_cons, List.length_cons]
        split <;> split <;> split <;> omega

/-- The exact shares of some areas, and the shares that the program has. -/
def exactShares (areas : List Int) (whole : Int) : Point := areas.map fun a : Int => 10000 * (a : Rat) / whole
def roundedShares (areas : List Int) (whole : Int) : List Int := areas.map (CropFigures.share10000 · whole)

theorem down_shares (areas : List Int) (whole : Int) (h : 0 < whole) :
    Down 1 (exactShares areas whole) (point (roundedShares areas whole)) := by
  have hw : (0 : Rat) < whole := by exact_mod_cast h
  induction areas with
  | nil => simp [exactShares, roundedShares, point, Down]
  | cons a as ih =>
    simp only [exactShares, roundedShares, point, List.map_cons, Down] at *
    refine ⟨⟨?_, ?_⟩, ih⟩
    · rw [le_div_iff hw]
      have := Int.ediv_mul_le (a * 10000) (Int.ne_of_gt h)
      have : ((CropFigures.share10000 a whole * whole : Int) : Rat) ≤ ((a * 10000 : Int) : Rat) := Rat.intCast_le_intCast.mpr this
      simp only [Rat.intCast_mul, Rat.intCast_ofNat] at this; grind
    · rw [Rat.div_lt_iff hw]
      have := Int.lt_ediv_add_one_mul_self (a * 10000) h
      have : ((a * 10000 : Int) : Rat) < (((CropFigures.share10000 a whole + 1) * whole : Int) : Rat) := Rat.intCast_lt_intCast.mpr this
      simp only [Rat.intCast_mul, Rat.intCast_add, Rat.intCast_ofNat] at this; grind

/-- The test for a program, all in whole numbers. `table` gives the rounded centres. If
    the lead over every other centre is more than `slack`, the label is that of the exact
    shares and the exact centres. The areas are taken as exact: what was rounded in the
    area of a pixel is not in this. -/
theorem program_safe (areas : List Int) (whole : Int) (hw : 0 < whole) (cs : List (Centre ι)) (table : ι → List Int)
    (ht : ∀ d ∈ cs, Close (1 / 2) d.place (point (table d.name)) ∧ (table d.name).length = areas.length)
    (c : Centre ι) (hc : c ∈ cs)
    (gap : ∀ d ∈ cs, d ≠ c → slack (roundedShares areas whole) (table c.name) (table d.name)
      < far (roundedShares areas whole) (table d.name) - far (roundedShares areas whole) (table c.name)) :
    nearest cs (exactShares areas whole) = some c := by
  refine label_safe 1 (1 / 2) (by decide +kernel) (by decide +kernel) cs (fun d => ⟨d.name, point (table d.name)⟩) _ _
    (down_shares areas whole hw) (fun d hd => ⟨(ht d hd).1, ?_⟩) c hc fun d hd ne => ?_
  · simpa [point, roundedShares] using (ht d hd).2
  · have := gap d hd ne
    have : ((slack (roundedShares areas whole) (table c.name) (table d.name) : Int) : Rat)
        < ((far (roundedShares areas whole) (table d.name) - far (roundedShares areas whole) (table c.name) : Int) : Rat) := by
      exact_mod_cast this
    simpa only [Rat.intCast_sub, far_eq, slack_eq, lead] using this

/-- One number for all: a lead of more than 60,000, and 2 for each share, is safe. That is
    60,010 for the terrain, 60,014 for plains and 60,006 for slopes. -/
theorem program_safe_60000 (areas : List Int) (whole : Int) (hw : 0 < whole) (cs : List (Centre ι)) (table : ι → List Int)
    (ht : ∀ d ∈ cs, Close (1 / 2) d.place (point (table d.name)) ∧ (table d.name).length = areas.length)
    (pos : ∀ d ∈ cs, (∀ v ∈ table d.name, 0 ≤ v) ∧ (table d.name).sum ≤ 10000)
    (hy : (∀ v ∈ roundedShares areas whole, 0 ≤ v) ∧ (roundedShares areas whole).sum ≤ 10000)
    (c : Centre ι) (hc : c ∈ cs)
    (gap : ∀ d ∈ cs, d ≠ c → 60000 + 2 * (areas.length : Int)
      < far (roundedShares areas whole) (table d.name) - far (roundedShares areas whole) (table c.name)) :
    nearest cs (exactShares areas whole) = some c := by
  refine program_safe areas whole hw cs table ht c hc fun d hd ne => ?_
  have := gap d hd ne
  have := slack_le _ _ _ hy.1 (pos c hc).1 (pos d hd).1
  have := (pos c hc).2; have := (pos d hd).2; have := hy.2
  have : (roundedShares areas whole).length = areas.length := by simp [roundedShares]
  omega

/-- Refuted: rounding the shares does not change the label. In 13 pixels, of which 1 is
    slope, 4 are plains, 2 ridges, 5 valleys and 1 hill slope, the exact shares give slopes and
    hills, and the rounded ones hills and valleys. -/
theorem rounded_shares_matter :
    (nearest terrainCentres (exactShares [1, 4, 2, 5, 1] 13)).map (·.name) = some .slopesAndHills ∧
    (nearest terrainCentres (point (roundedShares [1, 4, 2, 5, 1] 13))).map (·.name) = some .hillsAndValleys := by
  decide +kernel

/-- Centres with the rounded values of the table. Those of the second and the fourth add
    up to 100%, as the table does not. -/
def otherCentres : List (Centre TerrainLabel) :=
  [⟨.slopesAndHills, [3626, 2104, 1216, 1739, 1315]⟩,
   ⟨.mostlyPlains, [917 - 1/2, 8430 + 1/2, 352 + 3/10, 217 + 3/10, 83 + 4/10]⟩,
   ⟨.hillsAndValleys, [850, 105, 2376, 3799, 2869]⟩,
   ⟨.plainsAndSlopes, [2230 - 1/2, 5612 + 1/2, 851 + 3/10, 731 + 3/10, 575 + 4/10]⟩]

/-- Refuted: rounding the centres does not change the label. -/
theorem rounded_centres_matter :
    (nearest terrainCentres [1573, 7021, 601, 474, 329]).map (·.name) = some .mostlyPlains ∧
    (nearest otherCentres [1573, 7021, 601, 474, 329]).map (·.name) = some .plainsAndSlopes := by
  decide +kernel

theorem otherCentres_close : ∀ i : Fin 4, ((otherCentres[i.val]?.map (·.name)) = terrainCentres[i.val]?.map (·.name)) ∧
    ∀ p ∈ ((otherCentres[i.val]?.map (·.place)).getD []).zip ((terrainCentres[i.val]?.map (·.place)).getD []),
      p.2 - 1/2 ≤ p.1 ∧ p.1 ≤ p.2 + 1/2 := by decide +kernel

/-! ### The whole way, from areas to the label of a side

The label of a side hangs on two choices of a centre. The terrain decides whether the side
gets a label, and only then the land cover decides which. So a label of a side is safe
only when that of the terrain is, however large its own lead is. -/

/-- The table has the centres rounded to the nearest whole number. -/
def Rounded (slopes : Bool) (n : Nat) (T : List (List Int)) (cs : List (Centre ι)) : Prop :=
  cs.length = T.length ∧ Sized slopes n T ∧
    ∀ i (h : i < cs.length) (h' : i < T.length), Close (1 / 2) cs[i].place (point T[i])

theorem numbers_slack (slopes : Bool) (x c d : List Int) (hc : Fits slopes x.length c.length) (hd : Fits slopes x.length d.length) :
    Numbers.slack slopes x c d c.length = slack (used slopes x) c d := by
  rcases hc with ⟨rfl, hx, hc⟩ | ⟨rfl, hx, hc⟩ | ⟨rfl, hx, hc⟩ <;>
    rcases hd with ⟨h, hx', hd⟩ | ⟨h, hx', hd⟩ | ⟨h, hx', hd⟩ <;> first | omega | (exfalso; simp at h; done) | skip
  · match x, hx, c, hc, d, hd with
    | [_, _, _, _, _], _, [_, _, _, _, _], _, [_, _, _, _, _], _ =>
      simp [Numbers.slack, Numbers.item, Numbers.place, used, slack, Int.add_assoc]
  · match x, hx, c, hc, d, hd with
    | [_, _, _, _, _, _, _], _, [_, _, _, _, _, _, _], _, [_, _, _, _, _, _, _], _ =>
      simp [Numbers.slack, Numbers.item, Numbers.place, used, slack, Int.add_assoc]
  · match x, hx, c, hc, d, hd with
    | [_, _, _, _, _, _, _], _, [_, _, _], _, [_, _, _], _ =>
      simp [Numbers.slack, Numbers.item, Numbers.place, used, slack, Int.add_assoc]

theorem safe_each (slopes : Bool) (x : List Int) (T : List (List Int)) (k : Int) (n : Nat)
    (h : Numbers.safe slopes x T k n = true) (i : Nat) (hi : i < n) (ne : (i : Int) ≠ k) :
    Numbers.slack_to slopes x T k i < Numbers.far slopes x T i - Numbers.far slopes x T k := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [Numbers.safe, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    by_cases q : i = n
    · subst q; exact h.1.resolve_left ne
    · exact ih h.2 (by omega)

theorem used_map (slopes : Bool) (f : α → β) (x : List α) (h : slopes = true → x.length = 7) :
    used slopes (x.map f) = (used slopes x).map f := by
  cases slopes with
  | false => simp [used]
  | true => match x, h rfl with
    | [_, _, _, _, _, _, _], _ => rfl

theorem used_length (slopes : Bool) (n : Nat) (x : List α) (h : Fits slopes x.length n) : (used slopes x).length = n := by
  rcases h with ⟨rfl, hx, rfl⟩ | ⟨rfl, hx, rfl⟩ | ⟨rfl, hx, rfl⟩
  · simpa [used] using hx
  · simpa [used] using hx
  · match x, hx with
    | [_, _, _, _, _, _, _], _ => rfl

theorem all_shares_eq (P : List Int) (w : Int) (hw : 0 < w) (hP : ∀ p ∈ P, 0 ≤ p) : Numbers.all_shares P w = roundedShares P w := by
  refine List.map_congr_left fun p hp => ?_
  rw [Numbers.share, if_pos ⟨hP p hp, hw⟩]

/-- What the program calls safe: centre `k` is the nearest for the exact shares and the exact
    centres. -/
theorem numbers_safe (slopes : Bool) (P : List Int) (w : Int) (hw : 0 < w) (hP : ∀ p ∈ P, 0 ≤ p) (T : List (List Int))
    (cs : List (Centre ι)) (hR : Rounded slopes P.length T cs) (k : Nat) (hk : k < T.length)
    (h : Numbers.safe slopes (Numbers.all_shares P w) T k T.length = true) :
    nearest cs (exactShares (used slopes P) w) = cs[k]? := by
  obtain ⟨len, sized, close⟩ := hR
  have hx : (roundedShares P w).length = P.length := by simp [roundedShares]
  rw [all_shares_eq P w hw hP] at h
  have sized' : Sized slopes (roundedShares P w).length T := by rw [hx]; exact sized
  have fit := fun i (hi : i < T.length) => sized' T[i] (List.getElem_mem hi)
  have u : used slopes (roundedShares P w) = roundedShares (used slopes P) w :=
    used_map slopes _ P (by
      intro q; rcases sized _ (List.getElem_mem hk) with ⟨a, _⟩ | ⟨a, _⟩ | ⟨_, b, _⟩
      · simp [q] at a
      · simp [q] at a
      · exact b)
  have down := down_shares (used slopes P) w hw
  rw [← u] at down
  have size := fun i (hi : i < T.length) => used_length slopes _ _ (fit i hi)
  rw [List.getElem?_eq_getElem (by omega)]
  refine nearest_of_lead cs _ cs[k] (List.getElem_mem _) fun d hd ne => ?_
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
  have ik : (i : Int) ≠ k := by intro q; have : i = k := by omega
                                subst this; exact ne rfl
  have s := safe_each slopes _ T k _ h i (by omega) ik
  rw [far_at slopes _ T sized' i (by omega), far_at slopes _ T sized' k hk, Numbers.slack_to, if_pos (by omega),
    show Numbers.centre T k = T[k] by simp [Numbers.centre, hk], show Numbers.centre T i = T[i] by simp [Numbers.centre, (by omega : i < T.length)],
    numbers_slack slopes _ _ _ (fit k hk) (fit i (by omega))] at s
  have r := lead_rounded 1 (1 / 2) (by decide +kernel) (by decide +kernel) _ _ _ _ _ _ down (close k (by omega) hk)
    (close i hi (by omega)) (by simp [point, size k hk]) (by simp [point, size i (by omega)])
  have s' := Rat.intCast_lt_intCast.mpr s
  simp only [Rat.intCast_sub, far_eq, slack_eq] at s'
  simp only [lead] at r ⊢
  grind

/-- A safe label is the exact one. -/
theorem figured_safe (slopes asked : Bool) (P : List Int) (w : Int) (hP : ∀ p ∈ P, 0 ≤ p) (T : List (List Int))
    (cs : List (Centre ι)) (hR : Rounded slopes P.length T cs) (h : (Numbers.figured slopes T asked (P, w)).safe = true) :
    0 < w ∧ nearest cs (exactShares (used slopes P) w) = numbered cs (Numbers.figured slopes T asked (P, w)).label := by
  by_cases c : (asked && decide (0 < w)) = true
  · simp only [Numbers.figured, c, if_true] at h ⊢
    have hw : 0 < w := by simp only [Bool.and_eq_true, decide_eq_true_eq] at c; exact c.2
    refine ⟨hw, ?_⟩
    by_cases z : T.length = 0
    · have : cs = [] := List.length_eq_zero_iff.mp (by have := hR.1; omega)
      subst this; simp [nearest, numbered]
    have sized : Sized slopes (Numbers.all_shares P w).length T := by simpa [Numbers.all_shares] using hR.2.1
    obtain ⟨k, hk, e, _⟩ := best_smallest (Numbers.far slopes (Numbers.all_shares P w) T) T.length (fun i hi => by
      rw [far_at slopes _ T sized i hi]; exact far_nonneg _ _) (by omega)
    rw [Numbers.nearest, e] at h ⊢
    rw [numbers_safe slopes P w hw hP T cs hR k hk h, numbered, if_neg (by omega), Int.toNat_natCast]
  · simp only [Numbers.figured, c] at h; simp at h

theorem percent_all (A : List Rat) (w : Rat) (h : A ≠ []) :
    A.mapM (percent · w) = if w = 0 then none else some (A.map fun a => 10000 * (a / w)) := by
  by_cases z : w = 0
  · cases A with
    | nil => exact absurd rfl h
    | cons a A => simp [List.mapM_cons, percent, share, z]
  · rw [if_neg z]
    clear h
    induction A with
    | nil => rfl
    | cons a A ih => rw [List.mapM_cons, ih]; simp [percent, share, z]

theorem mapM_area (f : β → Rat) (g : Rat → Option Rat) (l : List β) : l.mapM (fun b => g (f b)) = (l.map f).mapM g := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [List.mapM_cons, List.map_cons, ih]

/-- The exact shares of areas that are whole numbers. -/
theorem percent_whole (P : List Int) (w : Int) (h : P ≠ []) :
    (P.map fun a : Int => (a : Rat)).mapM (percent · (w : Rat)) = if w = 0 then none else some (exactShares P w) := by
  rw [percent_all _ _ (by simpa using h)]
  have : (w : Rat) = 0 ↔ w = 0 := by
    rw [show (0 : Rat) = ((0 : Int) : Rat) from rfl, Rat.intCast_inj]
  simp only [this, exactShares, List.map_map, Function.comp_def, Rat.div_def, Rat.mul_assoc]

/-- The label of a side is safe: the size alone decides that there is none, or there is no
    terrain, or the terrain is safe and with it either no label is asked for, or there is no
    land to divide by, or the label is safe as well. -/
def safeSide (least size : Int) (terrain : Numbers.Figures) (list : List Int) (side : Numbers.Figures) : Bool :=
  size ≤ least || terrain.whole ≤ 0 ||
    (terrain.safe && (!Numbers.asked least size terrain.label list || side.whole ≤ 0 || side.safe))

/-- From the exact areas to the label of a side. If `safeSide` holds, the label that the program
    has, from rounded shares, rounded centres and its own terrain label, is that of the exact
    shares and exact centres, and when it has none, there is none. `form` and `area` are the
    areas of the codes, on the two maps. -/
theorem side_safe (forms z : List (Pixel Ground)) (hf : Valid forms) (hz : Valid z) (side : Side) (tie : Tie) (own empty : Bool)
    (form area : Int → Int) (h1 : ∀ g, (form g : Rat) = formArea forms g) (h2 : ∀ g, (area g : Rat) = codeArea side tie z g)
    (terrain : List (Centre κ)) (cs : List (Centre ι)) (T5 T : List (List Int)) (r5 : Rounded false 5 T5 terrain)
    (r : Rounded (side = .slopes) 7 T cs) (least size : Int) (list : List Int) (asks : κ → Bool)
    (ha : ∀ i (h : i < terrain.length), asks terrain[i].name = Numbers.asked least size i list) :
    let t := Numbers.figured false T5 true (Numbers.terrain_parts form)
    let f := Numbers.figured (side = .slopes) T (Numbers.asked least size t.label list) (Numbers.side_parts own empty area)
    safeSide least size t list f = true → sideLabel asks own empty side tie terrain cs forms z = numbered cs f.label := by
  intro t f safe
  have nonneg : ∀ (p : Ground → Bool) (y : List (Pixel Ground)) (n : Int), Valid y → (n : Rat) = areaOf p y → 0 ≤ n := by
    intro p y n hy e
    have := areaOf_nonneg p y hy
    rw [← e] at this
    exact Rat.intCast_nonneg.mp this
  obtain ⟨p5, w5⟩ := terrain_parts_eq forms form h1
  obtain ⟨p7, w7⟩ := side_parts_eq own empty side tie z area h2
  have none_label : Numbers.asked least size t.label list = false → numbered cs f.label = none := by
    intro q; simp [f, Numbers.figured, q, numbered]
  -- the exact terrain
  have exact5 : terrainLabel terrain forms = if (Numbers.terrain_parts form).2 = 0 then none
      else nearest terrain (exactShares (Numbers.terrain_parts form).1 (Numbers.terrain_parts form).2) := by
    have : kinds.mapM (kindShare forms) = (kinds.map fun k => areaOf (fun g => g.inside && decide (g.form.map kind = some k)) forms).mapM
        (percent · (areaOf (fun g => g.inside && g.form.isSome) forms)) := mapM_area _ (percent · _) kinds
    rw [terrainLabel, this, ← p5, ← w5, percent_whole _ _ (by simp [Numbers.terrain_parts])]
    split <;> rfl
  have exact7 : coverLabel own empty side tie cs z = if (Numbers.side_parts own empty area).2 = 0 then none
      else nearest cs (exactShares (used (side = .slopes) (Numbers.side_parts own empty area).1) (Numbers.side_parts own empty area).2) := by
    have m : (landsOf side).mapM (landShare own empty side tie z)
        = ((landsOf side).map fun l => areaOf (fun g => decide (spot side tie g = .here (some l))) z).mapM
          (percent · (areaOf (fun g => inWhole own empty (spot side tie g)) z)) := mapM_area _ (percent · _) _
    have l : landsOf side = used (side = .slopes) lands := by cases side <;> rfl
    rw [coverLabel, m, l, ← used_map _ _ _ (fun _ => rfl), ← p7, ← w7, used_map _ _ _ (fun _ => rfl),
      percent_whole _ _ (by cases side <;> simp [Numbers.side_parts, used])]
    split <;> rfl
  have found : ∀ c, terrainLabel terrain forms = some c → ∃ i : Nat, ∃ h : i < terrain.length, terrain[i] = c := by
    intro c e
    rw [exact5] at e
    split at e
    · simp at e
    · exact List.getElem_of_mem (List.mem_of_find?_eq_some e)
  simp only [safeSide, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at safe
  rcases safe with (small | empty5) | ⟨safe5, rest⟩
  · have no : ∀ l, Numbers.asked least size l list = false := by
      intro l; simp [Numbers.asked]; intro a; omega
    rw [none_label (no _), sideLabel]
    cases e : terrainLabel terrain forms with
    | none => rfl
    | some c => obtain ⟨i, hi, rfl⟩ := found c e; simp [ha i hi, no]
  · have tw : t.whole = (Numbers.terrain_parts form).2 := by simp only [t, Numbers.figured]; split <;> rfl
    rw [tw] at empty5
    have w0 : (Numbers.terrain_parts form).2 = 0 := by have := nonneg _ _ _ hf w5; omega
    have tl : t.label = -1 := by simp [t, Numbers.figured, w0]
    rw [none_label (by simp [tl, Numbers.asked]), sideLabel, exact5, if_pos w0]
  · have n5 : ∀ p ∈ (Numbers.terrain_parts form).1, 0 ≤ p := by
      intro p hp
      have : (p : Rat) ∈ (Numbers.terrain_parts form).1.map fun a : Int => (a : Rat) := List.mem_map_of_mem hp
      rw [p5] at this
      obtain ⟨k, _, e⟩ := List.mem_map.mp this
      exact nonneg _ _ _ hf e.symm
    obtain ⟨w, e⟩ := figured_safe false true (Numbers.terrain_parts form).1 (Numbers.terrain_parts form).2 n5 T5 terrain (by simpa [Numbers.terrain_parts] using r5) safe5
    change nearest terrain (exactShares (Numbers.terrain_parts form).1 _) = numbered terrain t.label at e
    rw [if_neg (by omega), e] at exact5
    cases c : numbered terrain t.label with
    | none =>
      rw [c] at exact5
      have : Numbers.asked least size t.label list = false := by
        by_cases q : t.label < 0
        · simp [Numbers.asked]; intro _ b; omega
        · exfalso
          -- a label that is not negative is a place in the table
          have b := best_range ⟨false, 0⟩ (Numbers.far false (Numbers.all_shares (Numbers.terrain_parts form).1 (Numbers.terrain_parts form).2) T5) Numbers.no_key T5.length
          have tl : t.label = Numbers.nearest false (Numbers.all_shares (Numbers.terrain_parts form).1 (Numbers.terrain_parts form).2) T5 := by
            simp [t, Numbers.figured, w]
          rw [Numbers.nearest] at tl
          rw [← tl] at b
          have := r5.1
          rw [numbered, if_neg q, List.getElem?_eq_getElem (by omega)] at c
          simp at c
      rw [none_label this, sideLabel, exact5]
    | some d =>
      rw [c] at exact5
      rw [numbered] at c
      split at c
      · simp at c
      rename_i pos
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp c
      have q := ha _ hi
      rw [Int.toNat_of_nonneg (by omega)] at q
      rw [sideLabel, exact5]
      simp only [q]
      rcases rest with (no | w0) | s
      · rw [none_label no, no]; rfl
      · have fw : f.whole = (Numbers.side_parts own empty area).2 := by simp only [f, Numbers.figured]; split <;> rfl
        rw [fw] at w0
        have w0 : (Numbers.side_parts own empty area).2 = 0 := by have := nonneg _ _ _ hz w7; omega
        rw [exact7, if_pos w0]
        simp [f, Numbers.figured, w0, numbered]
      · have n7 : ∀ p ∈ (Numbers.side_parts own empty area).1, 0 ≤ p := by
          intro p hp
          have : (p : Rat) ∈ (Numbers.side_parts own empty area).1.map fun a : Int => (a : Rat) := List.mem_map_of_mem hp
          rw [p7] at this
          obtain ⟨k, _, e⟩ := List.mem_map.mp this
          exact nonneg _ _ _ hz e.symm
        obtain ⟨w', e'⟩ := figured_safe (side = .slopes) (Numbers.asked least size t.label list) (Numbers.side_parts own empty area).1 (Numbers.side_parts own empty area).2 n7 T cs (by simpa [Numbers.side_parts] using r) s
        have yes : Numbers.asked least size t.label list = true := by
          cases y : Numbers.asked least size t.label list with
          | true => rfl
          | false => simp [f, Numbers.figured, y] at s
        rw [yes, if_pos rfl, exact7, if_neg (by omega)]
        exact e'

/-- Three equal years of one class. -/
def land (f : Landform) (c : Cover) (area : Rat) : Pixel Ground := ⟨area, ⟨true, some f, [some c, some c, some c]⟩⟩

/-- One pixel for each number of landforms. All have trees in every year. -/
def forest (slope plain ridge valley hill : Rat) : List (Pixel Ground) :=
  [land .openSlope .trees slope, land .plain .trees plain, land .ridge .trees ridge, land .valley .trees valley,
   land .steepSlope .trees hill]

/-- Refuted: a label of a side is safe when its own lead is. In 26 pixels of trees, of which 6
    are slope, 2 plains, 9 ridges, 6 valleys and 3 hill slopes, the rounded shares give slopes
    and hills, with which both sides get a label, and both leads are larger than their
    slack. The exact shares give hills and valleys, with which neither side gets one. The
    terrain is not safe, so `safeSide` is false. -/
theorem own_lead_is_not_enough :
    let t := Numbers.figured false terrainTable true ([6, 2, 9, 6, 3], 26)
    let plains := Numbers.figured false plainTable (Numbers.asked 40_000_000_000 80_000_000_000 t.label (withLabel .plains))
      ([0, 0, 0, 0, 0, 2, 0], 8)
    let slopes := Numbers.figured true slopeTable (Numbers.asked 40_000_000_000 80_000_000_000 t.label (withLabel .slopes))
      ([0, 0, 0, 0, 0, 6, 0], 8)
    t.label = 0 ∧ t.safe = false ∧ plains.label = 1 ∧ plains.safe = true ∧ slopes.label = 1 ∧ slopes.safe = true ∧
    safeSide 40_000_000_000 80_000_000_000 t (withLabel .plains) plains = false ∧
    safeSide 40_000_000_000 80_000_000_000 t (withLabel .slopes) slopes = false ∧
    (terrainLabel terrainCentres (forest 6 2 9 6 3)).map (·.name) = some .hillsAndValleys ∧
    sideLabel (labelled .plains 800) false false .plains .lowest terrainCentres plainCentres (forest 6 2 9 6 3) (forest 6 2 9 6 3) = none ∧
    sideLabel (labelled .slopes 800) false false .slopes .lowest terrainCentres slopeCentres (forest 6 2 9 6 3) (forest 6 2 9 6 3) = none := by
  decide +kernel

/-! ## How far a label is from changing -/

/-- The sum of the differences between two centres. -/
def between : Point → Point → Rat
  | a :: as, b :: bs => apart a b + between as bs
  | _, _ => 0

theorem lead_moved (δ : Rat) (x x' a b : Point) (hx : Close δ x' x) (la : a.length = x.length)
    (lb : b.length = x.length) : lead x a b - 2 * δ * between a b ≤ lead x' a b := by
  induction x generalizing x' a b with
  | nil =>
    cases x' <;> simp only [Close] at hx
    cases a <;> cases b <;> simp at la lb
    simp only [lead, dist2, between]; grind
  | cons x xs ih =>
    cases x' with
    | nil => simp [Close] at hx
    | cons x' xs' =>
      cases a with
      | nil => simp at la
      | cons a as =>
        cases b with
        | nil => simp at lb
        | cons b bs =>
          simp only [Close] at hx
          have := ih xs' as bs hx.2 (by simpa using la) (by simpa using lb)
          have one : -(δ * apart a b) ≤ (x' - x) * (a - b) := by
            unfold apart; split
            · have := Rat.mul_nonneg (by grind : 0 ≤ δ - (x' - x)) (by grind : 0 ≤ b - a); grind
            · have := Rat.mul_nonneg (by grind : 0 ≤ δ + (x' - x)) (by grind : 0 ≤ a - b); grind
          simp only [lead, dist2, between] at *
          grind

/-- If no share moves by more than `δ`, and twice `δ` times the difference of the centres is
    less than the lead, the label stays. -/
theorem label_stable (δ : Rat) (cs : List (Centre ι)) (x x' : Point) (hx : Close δ x' x) (c : Centre ι) (hc : c ∈ cs)
    (l : ∀ d ∈ cs, d.place.length = x.length)
    (h : ∀ d ∈ cs, d ≠ c → 2 * δ * between c.place d.place < lead x c.place d.place) :
    nearest cs x' = some c := by
  refine nearest_of_lead cs x' c hc fun d hd ne => ?_
  have := lead_moved δ x x' c.place d.place hx (l c hc) (l d hd)
  have := h d hd ne
  grind

/-- Every share moved by `δ` away from `a` and towards `b`. -/
def towards (δ : Rat) : Point → Point → Point → Point
  | x :: xs, a :: as, b :: bs => (if a ≤ b then x + δ else x - δ) :: towards δ xs as bs
  | xs, _, _ => xs

theorem towards_spec (δ : Rat) (h : 0 ≤ δ) (x a b : Point) (la : a.length = x.length) (lb : b.length = x.length) :
    Close δ (towards δ x a b) x ∧ lead (towards δ x a b) a b = lead x a b - 2 * δ * between a b := by
  induction x generalizing a b with
  | nil =>
    cases a <;> cases b <;> simp at la lb
    simp only [towards, Close, lead, dist2, between, true_and]; grind
  | cons x xs ih =>
    cases a with
    | nil => simp at la
    | cons a as =>
      cases b with
      | nil => simp at lb
      | cons b bs =>
        have := ih as bs (by simpa using la) (by simpa using lb)
        simp only [towards, Close, lead, dist2, between, apart] at *
        refine ⟨⟨by split <;> grind, this.1⟩, ?_⟩
        split <;> grind

/-- The bound cannot be larger: as soon as twice `δ` times the difference is more than the
    lead over some centre, moving every share by `δ` loses the label. The moved shares
    need not add up to 100% or be positive. -/
theorem label_moves (δ : Rat) (h0 : 0 ≤ δ) (cs : List (Centre ι)) (x : Point) (c d : Centre ι) (hd : d ∈ cs)
    (lc : c.place.length = x.length) (ld : d.place.length = x.length)
    (h : lead x c.place d.place < 2 * δ * between c.place d.place) :
    ∃ x', Close δ x' x ∧ nearest cs x' ≠ some c := by
  have t := towards_spec δ h0 x c.place d.place lc ld
  refine ⟨_, t.1, fun e => ?_⟩
  have h2 := List.find?_some e
  simp only [List.all_eq_true, decide_eq_true_eq] at h2
  have := h2 d hd
  have := t.2
  simp only [lead] at *
  grind

/-- The largest difference between two centres of the terrain is 16,784. So a lead of `g`
    allows every share to move by `g / 33568`. -/
theorem terrain_between : ∀ c ∈ terrainCentres, ∀ d ∈ terrainCentres, between c.place d.place ≤ 16784 := by
  decide +kernel

/-- The order of the centres does not matter when one is nearer than all others. -/
theorem order_free (cs ds : List (Centre ι)) (p : cs.Perm ds) (x : Point) (c : Centre ι) (hc : c ∈ cs)
    (h : ∀ d ∈ cs, d ≠ c → 0 < lead x c.place d.place) : nearest cs x = nearest ds x := by
  rw [nearest_of_lead cs x c hc h, nearest_of_lead ds x c (p.mem_iff.mp hc) fun d hd => h d (p.mem_iff.mpr hd)]

/-- Refuted: the order of the centres never matters. These whole numbers are as far from
    mostly plains as from plains and slopes. -/
theorem order_matters_on_a_tie :
    (nearest terrainCentres [1579, 7023, 609, 612, 174]).map (·.name) = some .mostlyPlains ∧
    (nearest terrainCentres.reverse [1579, 7023, 609, 612, 174]).map (·.name) = some .plainsAndSlopes := by
  decide +kernel

/-! ## Land that has no share

Built-up land, water and land with a tie are in the whole, and so is the other side when
plains and slopes are taken together. Land without a class in any year is, when that is
chosen. None of them has a share. In the examples it is left out, as CoRE Stack does. -/

def plainLabel (own : Bool) (tie : Tie) (z : List (Pixel Ground)) : Option PlainLabel :=
  (coverLabel own false .plains tie plainCentres z).map (·.name)

def slopeLabel (own : Bool) (tie : Tie) (z : List (Pixel Ground)) : Option SlopeLabel :=
  (coverLabel own false .slopes tie slopeCentres z).map (·.name)

/-- The spot is in the whole and has a share. -/
def hasShare (s : Spot) : Bool := lands.any fun l => decide (s = .here (some l))

/-- The shares add up to 100% less the part without a share. -/
theorem shares_short (own empty : Bool) (side : Side) (t : Tie) (z : List (Pixel Ground)) (w : Rat)
    (hw : w = areaOf (fun g => inWhole own empty (spot side t g)) z) (h0 : w ≠ 0) :
    (lands.map fun l => 10000 * (areaOf (fun g => decide (spot side t g = .here (some l))) z / w)).sum
      = 10000 - 10000 * (areaOf (fun g => inWhole own empty (spot side t g) && !hasShare (spot side t g)) z / w) := by
  have split : w = areaOf (fun g => hasShare (spot side t g)) z
      + areaOf (fun g => inWhole own empty (spot side t g) && !hasShare (spot side t g)) z := by
    rw [hw, ← areaOf_or _ _ _ (by intro g; cases hasShare (spot side t g) <;> simp)]
    congr 1; funext g
    cases spot side t g with
    | here l => cases l with
      | none => rfl
      | some l => cases l <;> rfl
    | _ => cases own <;> cases empty <;> rfl
  have sum := Change.areaOf_any (fun g => spot side t g) (lands.map fun l => Spot.here (some l)) (by decide) z
  simp only [List.any_map, List.map_map, Function.comp_def] at sum
  have e : areaOf (fun g => hasShare (spot side t g)) z = (lands.map fun l => areaOf (fun g => decide (spot side t g = .here (some l))) z).sum := sum
  rw [e] at split
  have one : w / w = 1 := by rw [Rat.div_def, Rat.mul_inv_cancel _ h0]
  simp only [lands, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at split ⊢
  generalize areaOf (fun g => inWhole own empty (spot side t g) && !hasShare (spot side t g)) z = r at *
  have : (r / w : Rat) = r * w⁻¹ := Rat.div_def _ _
  simp only [Rat.div_def] at *
  grind

/-- If a part `s` of the whole has a share, the lead is that of the shares among
    themselves with weight `s`, and that of the empty watershed with weight `1 - s`. So
    land without a share votes for the centre with the smallest numbers. -/
theorem no_share_votes (s : Rat) (x a b : Point) (l : a.length = b.length) :
    lead (x.map (s * ·)) a b = s * lead x a b + (1 - s) * lead (x.map fun _ => 0) a b := by
  induction x generalizing a b with
  | nil => simp only [List.map_nil, lead, dist2]; grind
  | cons x xs ih =>
    cases a with
    | nil => cases b <;> simp at l; simp only [List.map_cons, lead, dist2]; grind
    | cons a as =>
      cases b with
      | nil => simp at l
      | cons b bs =>
        have := ih as bs (by simpa using l)
        simp only [List.map_cons, lead, dist2] at *
        grind

/-- An empty watershed is one crop and trees on plains, and few trees on slopes. -/
theorem empty_label :
    (nearest plainCentres [0, 0, 0, 0, 0, 0, 0]).map (·.name) = some .oneCropAndTrees ∧
    (nearest slopeCentres [0, 0, 0]).map (·.name) = some .fewTrees := by decide +kernel

/-- Plains with trees on 3 parts and one crop on 2. -/
def farm : List (Pixel Ground) := [land .plain .trees 3, land .plain .kharifCrop 2]

/-- Refuted: the label of the plains depends on the plains. Two parts of slopes beside
    five of plains turn mostly trees into one crop and trees, though no pixel of the plains
    differs. The terrain of both together is plains and slopes, which gets both labels.
    Taken of the plains alone, the shares give the same label with and without slopes. -/
theorem slopes_change_plains :
    plainLabel false .lowest farm = some .mostlyTrees ∧
    plainLabel false .lowest (farm ++ [land .openSlope .trees 2]) = some .oneCropAndTrees ∧
    plainLabel true .lowest (farm ++ [land .openSlope .trees 2]) = some .mostlyTrees ∧
    (nearest terrainCentres (exactShares [2, 5, 0, 0, 0] 7)).map (·.name) = some .plainsAndSlopes := by
  decide +kernel

/-- Land that is not in the whole changes no share. -/
theorem outside_the_whole (own empty : Bool) (side : Side) (t : Tie) (y z : List (Pixel Ground)) (l : Land)
    (h : ∀ p ∈ z, inWhole own empty (spot side t p.value) = false) :
    landShare own empty side t (y ++ z) l = landShare own empty side t y l := by
  have zero : ∀ q : Spot → Bool, (∀ s, inWhole own empty s = false → q s = false) → areaOf (fun g => q (spot side t g)) z = 0 := by
    intro q hq
    induction z with
    | nil => rfl
    | cons p z ih =>
      rw [areaOf, ih fun p hp => h p (by simp [hp]), hq _ (h p (by simp))]
      simp; grind
  have z1 := zero (fun s => decide (s = .here (some l))) (by
    intro s hs
    have : s ≠ .here (some l) := by rintro rfl; simp [inWhole] at hs
    simpa using this)
  have z2 := zero (inWhole own empty) fun _ hs => hs
  simp only [landShare, areaOf_append, z1, z2, Rat.add_zero]

/-- With shares of one side alone, land elsewhere does not matter. -/
theorem own_side (empty : Bool) (side : Side) (t : Tie) (y z : List (Pixel Ground)) (l : Land)
    (h : ∀ p ∈ z, ∀ f, p.value.form = some f → kind f ≠ side.kind) :
    landShare true empty side t (y ++ z) l = landShare true empty side t y l := by
  refine outside_the_whole true empty side t y z l fun p hp => ?_
  have := h p hp
  unfold spot
  cases p.value.inside with
  | false => rfl
  | true =>
    cases e : p.value.form with
    | none => rfl
    | some f =>
      have := this f e
      simp only [if_true, if_neg this]
      cases mapped p.value.years <;> split <;> cases empty <;> rfl

/-- Plains or slopes without a class in any year. -/
def unmapped (f : Landform) (area : Rat) : Pixel Ground := ⟨area, ⟨true, some f, [none, none, none]⟩⟩

/-- When land without a class in any year is left out, it changes no share. -/
theorem left_out (own : Bool) (side : Side) (t : Tie) (y : List (Pixel Ground)) (l : Land) (f : Landform) (a : Rat) :
    landShare own false side t (y ++ [unmapped f a]) l = landShare own false side t y l := by
  refine outside_the_whole own false side t y _ l fun p hp => ?_
  simp only [List.mem_singleton] at hp
  subst hp
  cases side <;> cases f <;> cases own <;> rfl

/-- When it is counted, it can change the label: two parts of plains without a class turn mostly
    trees into one crop and trees. -/
theorem counted_gap_changes_plains :
    (coverLabel false true .plains .lowest plainCentres farm).map (·.name) = some .mostlyTrees ∧
    (coverLabel false true .plains .lowest plainCentres (farm ++ [unmapped .plain 2])).map (·.name) = some .oneCropAndTrees ∧
    (coverLabel false false .plains .lowest plainCentres (farm ++ [unmapped .plain 2])).map (·.name) = some .mostlyTrees := by
  decide +kernel

/-- Refuted: only the proportions of crops, trees, shrub and barren land matter.
    Two parts of town or of water on the plains have the same effect as the slopes had, also
    when the shares are of the plains alone. -/
theorem town_changes_plains (own : Bool) :
    plainLabel own .lowest farm = some .mostlyTrees ∧
    plainLabel own .lowest (farm ++ [land .plain .builtUp 2]) = some .oneCropAndTrees ∧
    plainLabel own .lowest (farm ++ [land .plain .zaidWater 2]) = some .oneCropAndTrees := by
  cases own <;> decide +kernel

/-- If the shares add up to 583 or less, which is 5.83%, the label of plains is the
    first, whatever the land is. -/
theorem few_shares (g1 g2 g3 g4 g5 g6 g7 : Int) (h1 : 0 ≤ g1) (h2 : 0 ≤ g2) (h3 : 0 ≤ g3) (h4 : 0 ≤ g4)
    (h5 : 0 ≤ g5) (h6 : 0 ≤ g6) (h7 : 0 ≤ g7) (h : g1 + g2 + g3 + g4 + g5 + g6 + g7 ≤ 583) :
    Numbers.nearest false [g1, g2, g3, g4, g5, g6, g7] plainTable = 0 := by
  have at_ := far_at false [g1, g2, g3, g4, g5, g6, g7] plainTable (by intro c hc; exact .inr (.inl ⟨rfl, rfl, by revert c; decide⟩))
  obtain ⟨k, hk, e, m⟩ := best_smallest (Numbers.far false [g1, g2, g3, g4, g5, g6, g7] plainTable) 3
    (fun i hi => by rw [at_ i hi]; exact far_nonneg _ _) (by omega)
  have m0 := (m 0 (by omega)).1
  rw [at_ k hk, at_ 0 (by decide)] at m0
  have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases this with rfl | rfl | rfl
  · exact e
  · simp only [used, plainTable, List.getElem_cons_zero, List.getElem_cons_succ, far] at m0; grind
  · simp only [used, plainTable, List.getElem_cons_zero, List.getElem_cons_succ, far] at m0; grind

/-- Slopes with many trees have a share of trees of at least 37.19%. -/
theorem trees_needed (g1 g2 g3 g4 g5 g6 g7 : Int) (h1 : 0 ≤ g1) (h3 : 0 ≤ g3)
    (h : Numbers.nearest true [g1, g2, g3, g4, g5, g6, g7] slopeTable = 1) : 3719 ≤ g6 := by
  have at_ := far_at true [g1, g2, g3, g4, g5, g6, g7] slopeTable (by intro c hc; exact .inr (.inr ⟨rfl, rfl, by revert c; decide⟩))
  obtain ⟨k, hk, e, m⟩ := best_smallest (Numbers.far true [g1, g2, g3, g4, g5, g6, g7] slopeTable) 2
    (fun i hi => by rw [at_ i hi]; exact far_nonneg _ _) (by omega)
  have k1 : k = 1 := by have := e.symm.trans h; omega
  subst k1
  have m0 := (m 0 (by omega)).2 (by omega)
  rw [at_ 1 (by decide), at_ 0 (by decide)] at m0
  simp only [used, slopeTable, List.getElem_cons_zero, List.getElem_cons_succ, far] at m0
  grind

/-- So where slopes are less than 37.19% of plains and slopes together, they never have
    the label for many trees, whatever grows on them. `slopes` and `plains` are areas, and `p` has
    the parts of the slopes. -/
theorem no_forest_on_few_slopes (p1 p2 p3 p4 p5 p6 p7 slopes plains : Int) (h1 : 0 ≤ p1) (h3 : 0 ≤ p3) (h0 : 0 ≤ p6)
    (h6 : p6 ≤ slopes) (hw : 0 < slopes + plains) (few : 10000 * slopes < 3719 * (slopes + plains)) :
    Numbers.nearest true (Numbers.all_shares [p1, p2, p3, p4, p5, p6, p7] (slopes + plains)) slopeTable ≠ 1 := by
  intro e
  have pos : ∀ p, 0 ≤ p → 0 ≤ Numbers.share p (slopes + plains) := by
    intro p hp; rw [Numbers.share, if_pos ⟨hp, hw⟩]; exact Int.ediv_nonneg (by omega) (by omega)
  have : 3719 ≤ Numbers.share p6 (slopes + plains) := trees_needed _ _ _ _ _ _ _ (pos p1 h1) (pos p3 h3) e
  rw [Numbers.share, if_pos ⟨h0, hw⟩] at this
  have := (Int.le_ediv_iff_mul_le hw).mp this
  omega

/-- Refuted: slopes that are all forest have many trees. In a watershed with five parts of
    plains and two of slopes the label is few trees, even with every slope under trees. -/
theorem forest_with_few_trees :
    slopeLabel false .lowest (farm ++ [land .openSlope .trees 2]) = some .fewTrees ∧
    slopeLabel true .lowest (farm ++ [land .openSlope .trees 2]) = some .manyTrees := by decide +kernel

/-- The centre of plains and slopes itself has 28% of slopes in the two together, so the
    label for many trees is out of reach there. -/
theorem out_of_reach : 10000 * 2230 < 3719 * (2230 + 5612 : Int) := by decide

/-! ## Three years -/

/-- The three ways to treat a tie give three answers. -/
theorem ties_differ :
    let h : Years := [some .trees, some .doubleCrop, some .barren]
    usual .lowest h = some .trees ∧ usual .latest h = some .barren ∧ usual .noClass h = none := by decide

/-- The class with the lowest number is the rule of `Change`, for classes. -/
theorem usual_lowest (h : Years) : usual .lowest h = Change.usualBy covers h := rfl

/-- The order of the years matters only when a tie takes the latest. -/
theorem usual_perm (t : Tie) (ht : t ≠ .latest) (h k : Years) (p : h.Perm k) : usual t h = usual t k := by
  have q : (seen h).Perm (seen k) := p.filterMap _
  have short : ∀ a b : List Cover, a.Perm b → a.length ≤ 1 → a = b := by
    intro a b p l
    match a, l with
    | [], _ => exact p.nil_eq
    | [x], _ => exact (List.singleton_perm.mp p)
  cases t with
  | latest => exact absurd rfl ht
  | lowest => simp only [usual, p.count_eq]
  | noClass =>
    simp only [usual, p.count_eq, q.length_eq]
    congr 1
    split
    · rw [short _ _ q (by rw [q.length_eq]; assumption)]
    · rfl

theorem latest_depends_on_order :
    usual .latest [some .trees, some .doubleCrop, some .barren] ≠ usual .latest [some .barren, some .doubleCrop, some .trees] := by
  decide

/-- Refuted: two years of the same group decide. One year of trees, one of plantation and
    one of town have no share when the lowest number wins, though the group of two of the
    years is trees. With the latest year it is the last one that decides. -/
theorem two_years_of_trees_lost :
    let h : Years := [some .trees, some .plantation, some .builtUp]
    (usual .lowest h).map group = some .rest ∧ (usual .latest h).map group = some .rest ∧
    (usual .noClass h).map group = none := by decide

/-! ## The limit of 400 ha -/

/-- Refuted: watersheds that differ by one pixel of 10 m are treated alike. At 400 ha there is no
    label. With a hundredth of a hectare more there is one, for every terrain that has one
    at all. -/
theorem one_pixel_more (side : Side) (t : TerrainLabel) :
    labelled side 400 t = false ∧ labelled side (400 + 1 / 100) t = labelled side 1000 t := by
  cases side <;> cases t <;> decide +kernel

/-- In square centimetres. -/
theorem limit (side : Side) : ∀ t ∈ [0, 3],
    Numbers.asked 40_000_000_000 40_000_000_000 t (withLabel side) = false ∧
    Numbers.asked 40_000_000_000 40_000_000_001 t (withLabel side) = true := by
  cases side <;> decide +kernel

/-- The limit is the only use of the size: with all areas `s` times as large, the shares
    are the same. -/
theorem size_is_no_matter (p q : α → Bool) (z : List (Pixel α)) (s : Rat) (h : s ≠ 0) :
    share (areaOf p (z.map fun x => ⟨s * x.area, x.value⟩)) (areaOf q (z.map fun x => ⟨s * x.area, x.value⟩))
      = share (areaOf p z) (areaOf q z) := by
  have e : ∀ p : α → Bool, areaOf p (z.map fun x => ⟨s * x.area, x.value⟩) = s * areaOf p z := by
    intro p; induction z with
    | nil => simp [areaOf]
    | cons x z ih => simp only [List.map_cons, areaOf, ih]; split <;> grind
  rw [e, e, share, share]
  by_cases w : areaOf q z = 0
  · simp [w]
  · rw [if_neg w, if_neg (by simp [Rat.mul_eq_zero, h, w])]
    congr 1
    rw [Rat.div_def, Rat.inv_mul_rev, Rat.div_def]
    have := Rat.mul_inv_cancel s h
    grind

#print axioms terrain_eq
#print axioms group_eq
#print axioms usual_cases
#print axioms usual_eq
#print axioms above_13
#print axioms code_eq
#print axioms side_parts_eq
#print axioms terrain_parts_eq
#print axioms nearest_eq
#print axioms tables_eq
#print axioms asked_eq
#print axioms lead_rounded
#print axioms label_safe
#print axioms slack_eq
#print axioms slack_le
#print axioms down_shares
#print axioms program_safe
#print axioms program_safe_60000
#print axioms rounded_shares_matter
#print axioms rounded_centres_matter
#print axioms otherCentres_close
#print axioms numbers_safe
#print axioms side_safe
#print axioms own_lead_is_not_enough
#print axioms label_stable
#print axioms label_moves
#print axioms terrain_between
#print axioms order_free
#print axioms order_matters_on_a_tie
#print axioms shares_short
#print axioms no_share_votes
#print axioms empty_label
#print axioms slopes_change_plains
#print axioms outside_the_whole
#print axioms own_side
#print axioms left_out
#print axioms counted_gap_changes_plains
#print axioms town_changes_plains
#print axioms few_shares
#print axioms trees_needed
#print axioms no_forest_on_few_slopes
#print axioms forest_with_few_trees
#print axioms ties_differ
#print axioms usual_perm
#print axioms latest_depends_on_order
#print axioms two_years_of_trees_lost
#print axioms one_pixel_more
#print axioms limit
#print axioms size_is_no_matter

end Envspec.Terrain
