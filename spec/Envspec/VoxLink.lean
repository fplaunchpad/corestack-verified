import Envspec.VoxRunoff
import Envspec.WholeRunoff

/-! # The Vox specification computes the definitions of this project

`VoxRunoff.lean` is written by a program from the Vox files. The code of
`native/runoff/kernel.ml` is proved in Vox to give the numbers of that specification.
Here the specification is proved to give the numbers of `Whole.scsInt` and their mean over
a watershed, for the days that have rain figures. Nothing wraps in the ranges that
`runoff_entry.ml` accepts. A number out of range counts as a missing day, no area or the
largest retention. -/

namespace Envspec.VoxLink
open Envspec.Int63 Envspec.Vox.Runoff

/-! ## Products and quotients -/

theorem times_eq (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) (hy' : y < 4611686018427387904)
    (b : x * y < 4611686018427387904) : times x y = x * y := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hy
  induction n with
  | zero => unfold times; simp
  | succ n ih =>
    have e : x * ((n+1 : Nat) : Int) = x * n + x := by push_cast; grind
    have nn : 0 ≤ x * (n : Int) := Int.mul_nonneg hx (by omega)
    unfold times
    rw [if_pos (by omega), show wrap (((n+1 : Nat) : Int) - 1) = n by rw [wrap_id] <;> omega,
      ih (by omega) (by omega) (by omega), wrap_id _ (by omega), e]

theorem over_eq (n m : Int) (hn : 0 ≤ n) (hn' : n < 4611686018427387904) (hm : 0 < m)
    (hm' : m < 4611686018427387904) : over n m = n / m := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  induction k using Nat.strongRecOn with
  | ind k ih =>
    unfold over; split
    · rename_i h
      have e : ((k - m.toNat : Nat) : Int) = k - m := by omega
      have r := ih (k - m.toNat) (by omega) (by omega) (by omega)
      rw [e] at r
      have d : (k : Int) / m = (k - m) / m + 1 := by
        have := Int.add_mul_ediv_right (k - m) 1 (show m ≠ 0 by omega)
        rw [show (k : Int) - m + 1 * m = k by omega] at this; exact this
      have q : (k - m) / m ≤ k - m := Int.ediv_le_self _ (by omega)
      have q0 : 0 ≤ (k - m) / m := Int.ediv_nonneg (by omega) (by omega)
      rw [wrap_id ((k:Int) - m) (by omega), r, wrap_id _ (by omega), d]; omega
    · rename_i h
      rw [Int.ediv_eq_zero_of_lt (by omega) (by omega)]

/-! ## Runoff of a unit -/

theorem scs_eq (p s : Int) (hp : 0 ≤ p ∧ p ≤ 2000000) (hs : 0 ≤ s ∧ s ≤ 10000000) :
    scs p s = Whole.scsInt p s := by
  unfold scs Whole.scsInt
  rw [wrap_id (5*p) (by omega), wrap_id (4*s) (by omega), wrap_id (5*p - s) (by omega),
    wrap_id (5*p + 4*s) (by omega), wrap_id (5*(5*p + 4*s)) (by omega)]
  split
  · rfl
  · have a : (5*p - s) * (5*p - s) ≤ 10000000 * 10000000 :=
      Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
    have b : 0 ≤ (5*p - s) * (5*p - s) := Int.mul_nonneg (by omega) (by omega)
    rw [times_eq _ _ (by omega) (by omega) (by omega) (by omega),
      over_eq _ _ b (by omega) (by omega) (by omega)]

/-- Runoff is never negative and never more than the rain. -/
theorem scsInt_range (p s : Int) (hp : 0 ≤ p) (hs : 0 ≤ s) :
    0 ≤ Whole.scsInt p s ∧ Whole.scsInt p s ≤ p := by
  unfold Whole.scsInt; split
  · omega
  · have b : 0 ≤ (5*p - s) * (5*p - s) := Int.mul_nonneg (by omega) (by omega)
    refine ⟨Int.ediv_nonneg b (by omega), ?_⟩
    apply Int.le_of_lt_add_one
    rw [Int.ediv_lt_iff_lt_mul (by omega)]
    have a : 0 ≤ s * (5*p - s) := Int.mul_nonneg hs (by omega)
    have c : 0 ≤ p * s := Int.mul_nonneg hp hs
    have d : 0 ≤ p * p := Int.mul_nonneg hp hp
    grind

/-! ## Reading an array -/

theorem read_cases (l : Array Int) (low high other i : Int) :
    (low ≤ read l low high other i ∧ read l low high other i ≤ high) ∨
      read l low high other i = other := by
  unfold Vox.Runoff.read; dsimp only; split
  · split
    · rename_i h; exact Or.inl h
    · exact Or.inr rfl
  · exact Or.inr rfl

/-- Rain of a day in micrometres: -1, or 0 to 2 m. -/
theorem at_cases (rain : Array Int) (d : Int) :
    (0 ≤ «at» rain d ∧ «at» rain d ≤ 2000000) ∨ «at» rain d = -1 :=
  read_cases rain 0 2000000 (-1) d

theorem held_range (s : Array Int) (i : Int) : 0 ≤ held s i ∧ held s i ≤ 10000000 := by
  have := read_cases s 0 10000000 10000000 i; unfold held; omega

theorem part_range (a : Array Int) (i : Int) : 0 ≤ part_at a i ∧ part_at a i ≤ 2000000000000 := by
  have := read_cases a 0 2000000000000 0 i; unfold part_at; omega

/-- What `between` checks. -/
theorem between_iff (l : Array Int) (low high : Int) (n : Nat) (h : (n : Int) ≤ length l) :
    between l low high n = true ↔ ∀ i : Nat, i < n → low ≤ get l i ∧ get l i ≤ high := by
  have big : length l < 4611686018427387904 := by unfold length wrap; omega
  induction n with
  | zero => unfold between; simp
  | succ n ih =>
    have ih := ih (by omega)
    unfold between
    rw [if_pos (by omega), show wrap (((n+1 : Nat) : Int) - 1) = n by rw [wrap_id] <;> omega]
    dsimp only
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨a, b, c⟩ i hi
      by_cases e : i = n
      · subst e; exact ⟨a, b⟩
      · exact ih.mp c i (by omega)
    · intro k
      exact ⟨(k n (by omega)).1, (k n (by omega)).2, ih.mpr fun i hi => k i (by omega)⟩

/-! ## The five days before -/

/-- Rain of the five days before day `d`. -/
def five5 (rain : Array Int) (d : Int) : Int :=
  «at» rain (d-5) + «at» rain (d-4) + «at» rain (d-3) + «at» rain (d-2) + «at» rain (d-1)

/-- The day and the five days before it have rain figures. -/
def Present (rain : Array Int) (d : Int) : Prop := ∀ x, d - 5 ≤ x → x ≤ d → 0 ≤ «at» rain x

theorem present_iff (rain : Array Int) (d : Int) :
    Present rain d ↔ 0 ≤ «at» rain (d-5) ∧ 0 ≤ «at» rain (d-4) ∧ 0 ≤ «at» rain (d-3) ∧
      0 ≤ «at» rain (d-2) ∧ 0 ≤ «at» rain (d-1) ∧ 0 ≤ «at» rain d := by
  constructor
  · intro h; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact h _ (by omega) (by omega)
  · rintro ⟨a, b, c, e, f, g⟩ x h1 h2
    have : x = d-5 ∨ x = d-4 ∨ x = d-3 ∨ x = d-2 ∨ x = d-1 ∨ x = d := by omega
    rcases this with h | h | h | h | h | h <;> rw [h] <;> assumption

/-- The two tests at the start of a day find exactly the missing figures, and the
    total of the five days is their sum. -/
theorem window_eq (rain : Array Int) (d : Int) (hd : 0 ≤ d ∧ d < 4611686018427387904) :
    (¬ («at» rain d < 0 ∨ gaps rain d > 0) ↔ Present rain d) ∧
      (Present rain d → five rain d = five5 rain d ∧ 0 ≤ five5 rain d) := by
  rw [present_iff]; unfold gaps five five5
  rw [wrap_id (d-5) (by omega), wrap_id (d-4) (by omega), wrap_id (d-3) (by omega),
    wrap_id (d-2) (by omega), wrap_id (d-1) (by omega)]
  have a := at_cases rain (d-5); have b := at_cases rain (d-4); have c := at_cases rain (d-3)
  have e := at_cases rain (d-2); have f := at_cases rain (d-1); have g := at_cases rain d
  generalize «at» rain (d-5) = v at *; generalize «at» rain (d-4) = w at *
  generalize «at» rain (d-3) = x at *; generalize «at» rain (d-2) = y at *
  generalize «at» rain (d-1) = z at *; generalize «at» rain d = u at *
  have g01 : ∀ r, (0 ≤ r ∧ gap r = 0) ∨ (r < 0 ∧ gap r = 1) := by intro r; unfold gap; split <;> omega
  have am : ∀ r, 0 ≤ r → amount r = r := by intro r h; unfold amount; rw [if_neg (by omega)]
  constructor
  · have ga := g01 v; have gb := g01 w; have gc := g01 x; have ge := g01 y; have gf := g01 z
    generalize gap v = v' at *; generalize gap w = w' at *; generalize gap x = x' at *
    generalize gap y = y' at *; generalize gap z = z' at *
    clear g01 am a b c e f
    rw [wrap_id (v' + w') (by omega), wrap_id (v' + w' + x') (by omega),
      wrap_id (v' + w' + x' + y') (by omega), wrap_id (v' + w' + x' + y' + z') (by omega)]
    omega
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    rw [am v h1, am w h2, am x h3, am y h4, am z h5, wrap_id (v + w) (by omega),
      wrap_id (v + w + x) (by omega), wrap_id (v + w + x + y) (by omega),
      wrap_id (v + w + x + y + z) (by omega)]
    omega

/-- The retention for the rain of the five days before, in micrometres. -/
def chosen (p5 dry average wet : Int) : Int :=
  if p5 ≤ 35000 then dry else if p5 ≤ 52500 then average else wet

theorem retained_eq (dry average wet p5 : Int) :
    retained dry average wet (wetness p5) = chosen p5 dry average wet := by
  unfold wetness chosen; split
  · rfl
  · split <;> rfl

theorem unit_day_missing (rain : Array Int) (dry average wet d : Int)
    (hd : 0 ≤ d ∧ d < 4611686018427387904) (h : ¬ Present rain d) :
    unit_day rain dry average wet d = -1 := by
  unfold unit_day
  rw [if_pos (Classical.byContradiction fun k => h ((window_eq rain d hd).1.mp k))]

theorem unit_day_present (rain : Array Int) (dry average wet d : Int)
    (hd : 0 ≤ d ∧ d < 4611686018427387904) (h : Present rain d)
    (h1 : 0 ≤ dry ∧ dry ≤ 10000000) (h2 : 0 ≤ average ∧ average ≤ 10000000)
    (h3 : 0 ≤ wet ∧ wet ≤ 10000000) :
    unit_day rain dry average wet d =
      Whole.scsInt («at» rain d) (chosen (five5 rain d) dry average wet) := by
  have w := window_eq rain d hd
  have p := h d (by omega) (by omega)
  have q := at_cases rain d
  unfold unit_day
  rw [if_neg (w.1.mpr h), (w.2 h).1, retained_eq, scs_eq _ _ (by omega)]
  unfold chosen; split <;> (try split) <;> assumption

/-! ## The mean of a watershed -/

theorem area_eq (a : Array Int) (n : Nat) (hn : n < 4611686018427387904)
    (b : Whole.totalInt (fun i => part_at a i) n < 4611686018427387904) :
    area a n = Whole.totalInt (fun i => part_at a i) n ∧
      0 ≤ Whole.totalInt (fun i => part_at a i) n := by
  induction n with
  | zero => unfold area; simp [Whole.totalInt]
  | succ n ih =>
    have p := part_range a n
    simp only [Whole.totalInt] at b ⊢
    have r := ih (by omega) (by omega)
    unfold area
    rw [if_pos (by omega), show wrap (((n+1 : Nat) : Int) - 1) = n by rw [wrap_id] <;> omega, r.1,
      wrap_id _ (by omega)]
    exact ⟨rfl, by omega⟩

/-- With a total area of at most 2 * 10^12, no volume wraps. -/
theorem volume_eq (s a : Array Int) (p : Int) (hp : 0 ≤ p ∧ p ≤ 2000000) (n : Nat)
    (hn : n < 4611686018427387904)
    (b : Whole.totalInt (fun i => part_at a i) n ≤ 2000000000000) :
    volume s a p n = Whole.totalInt (fun i => Whole.scsInt p (held s i) * part_at a i) n ∧
      0 ≤ Whole.totalInt (fun i => Whole.scsInt p (held s i) * part_at a i) n ∧
      Whole.totalInt (fun i => Whole.scsInt p (held s i) * part_at a i) n ≤
        2000000 * Whole.totalInt (fun i => part_at a i) n := by
  induction n with
  | zero => unfold volume; simp [Whole.totalInt]
  | succ n ih =>
    have q := part_range a n
    have h := held_range s n
    have r := scsInt_range p (held s n) hp.1 h.1
    simp only [Whole.totalInt] at b ⊢
    have nn := (area_eq a n (by omega) (by omega)).2
    have i := ih (by omega) (by omega)
    have m0 := Int.mul_nonneg r.1 q.1
    have m1 : Whole.scsInt p (held s n) * part_at a n ≤ 2000000 * part_at a n :=
      Int.mul_le_mul_of_nonneg_right (by omega) q.1
    unfold volume
    rw [if_pos (by omega), show wrap (((n+1 : Nat) : Int) - 1) = n by rw [wrap_id] <;> omega, i.1,
      scs_eq p _ hp h, times_eq _ _ r.1 q.1 (by omega) (by omega), wrap_id _ (by omega)]
    exact ⟨rfl, by omega, by omega⟩

/-- Total area and mean runoff of a watershed, over the units of the area array. -/
def wholeArea (a : Array Int) : Int := Whole.totalInt (fun i => part_at a i) a.size
def wholeVolume (s a : Array Int) (p : Int) : Int :=
  Whole.totalInt (fun i => Whole.scsInt p (held s i) * part_at a i) a.size

/-- The caller's check of the total area is a check of the true total: a million
    areas of at most 2 * 10^12 do not wrap. -/
theorem whole_area_checked (a : Array Int) (hn : a.size ≤ 1000000) :
    area a (length a) = wholeArea a ∧ 0 ≤ wholeArea a := by
  have g : ∀ n : Nat, n ≤ a.size → Whole.totalInt (fun i => part_at a i) n ≤ 2000000000000 * n := by
    intro n
    induction n with
    | zero => intro _; simp [Whole.totalInt]
    | succ n ih =>
      intro h; have := ih (by omega); have p := part_range a n
      simp only [Whole.totalInt]; push_cast; omega
  have b := g a.size (Nat.le_refl _)
  rw [length_eq a (by omega)]; exact area_eq a a.size (by omega) (by omega)

theorem depth_eq (s a : Array Int) (p : Int) (hp : 0 ≤ p ∧ p ≤ 2000000)
    (hn : a.size < 18014398509481984) (h0 : 0 < wholeArea a) (h1 : wholeArea a ≤ 2000000000000) :
    depth s a p = wholeVolume s a p / wholeArea a := by
  unfold wholeArea at *
  have r := area_eq a a.size (by omega) (by omega)
  have v := volume_eq s a p hp a.size (by omega) h1
  unfold depth wholeVolume
  rw [length_eq a hn, r.1, v.1, if_neg (by omega), over_eq _ _ v.2.1 (by omega) h0 (by omega)]

theorem watershed_day_missing (rain dry average wet a : Array Int) (d : Int)
    (hd : 0 ≤ d ∧ d < 4611686018427387904) (h : ¬ Present rain d) :
    watershed_day rain dry average wet a d = -1 := by
  unfold watershed_day
  rw [if_pos (Classical.byContradiction fun k => h ((window_eq rain d hd).1.mp k))]

theorem watershed_day_present (rain dry average wet a : Array Int) (d : Int)
    (hd : 0 ≤ d ∧ d < 4611686018427387904) (h : Present rain d)
    (hn : a.size < 18014398509481984) (h0 : 0 < wholeArea a) (h1 : wholeArea a ≤ 2000000000000) :
    watershed_day rain dry average wet a d =
      Whole.totalInt (fun i => Whole.scsInt («at» rain d)
        (chosen (five5 rain d) (held dry i) (held average i) (held wet i)) * part_at a i) a.size /
        wholeArea a := by
  have w := window_eq rain d hd
  have p := h d (by omega) (by omega)
  have q := at_cases rain d
  unfold watershed_day
  rw [if_neg (w.1.mpr h), (w.2 h).1]
  unfold wetness chosen
  by_cases c : five5 rain d ≤ 35000
  · simp only [if_pos c]; exact depth_eq dry a _ (by omega) hn h0 h1
  · by_cases e : five5 rain d ≤ 52500
    · simp only [if_neg c, if_pos e]; exact depth_eq average a _ (by omega) hn h0 h1
    · simp only [if_neg c, if_neg e]; exact depth_eq wet a _ (by omega) hn h0 h1

/-! ## Whole series -/

/-- A series has as many figures as the rain has days. -/
theorem unit_days_length (rain : Array Int) (dry average wet : Int) (hn : rain.size < 18014398509481984) :
    (unit_days rain dry average wet 0).length = rain.size := by
  have L := length_eq rain hn
  have g : ∀ n k : Nat, k + n = rain.size → (unit_days rain dry average wet k).length = n := by
    intro n
    induction n with
    | zero => intro k h; unfold unit_days; rw [if_neg (by omega)]; rfl
    | succ n ih =>
      intro k h; unfold unit_days
      rw [if_pos (by omega), List.length_cons,
        show wrap ((k : Int) + 1) = ((k+1 : Nat) : Int) by rw [wrap_id] <;> omega, ih (k+1) (by omega)]
  exact g rain.size 0 (by omega)

theorem watershed_days_length (rain dry average wet a : Array Int) (hn : rain.size < 18014398509481984) :
    (watershed_days rain dry average wet a 0).length = rain.size := by
  have L := length_eq rain hn
  have g : ∀ n k : Nat, k + n = rain.size → (watershed_days rain dry average wet a k).length = n := by
    intro n
    induction n with
    | zero => intro k h; unfold watershed_days; rw [if_neg (by omega)]; rfl
    | succ n ih =>
      intro k h; unfold watershed_days
      rw [if_pos (by omega), List.length_cons,
        show wrap ((k : Int) + 1) = ((k+1 : Nat) : Int) by rw [wrap_id] <;> omega, ih (k+1) (by omega)]
  exact g rain.size 0 (by omega)

/-- `unit_days` has one figure for each day of the rain, in order. -/
theorem unit_days_get (rain : Array Int) (dry average wet : Int) (hn : rain.size < 18014398509481984)
    (i : Nat) (hi : i < rain.size) :
    (unit_days rain dry average wet 0)[i]? = some (unit_day rain dry average wet i) := by
  have L := length_eq rain hn
  have g : ∀ j k : Nat, k + j < rain.size →
      (unit_days rain dry average wet k)[j]? = some (unit_day rain dry average wet (k + j : Nat)) := by
    intro j
    induction j with
    | zero => intro k h; unfold unit_days; rw [if_pos (by omega), List.getElem?_cons_zero, Nat.add_zero]
    | succ j ih =>
      intro k h
      unfold unit_days
      rw [if_pos (by omega), List.getElem?_cons_succ,
        show wrap ((k : Int) + 1) = ((k+1 : Nat) : Int) by rw [wrap_id] <;> omega, ih (k+1) (by omega),
        show k + 1 + j = k + (j + 1) by omega]
  have := g i 0 (by omega); rw [Nat.zero_add] at this; exact this

theorem watershed_days_get (rain dry average wet a : Array Int) (hn : rain.size < 18014398509481984)
    (i : Nat) (hi : i < rain.size) :
    (watershed_days rain dry average wet a 0)[i]? = some (watershed_day rain dry average wet a i) := by
  have L := length_eq rain hn
  have g : ∀ j k : Nat, k + j < rain.size → (watershed_days rain dry average wet a k)[j]? =
      some (watershed_day rain dry average wet a (k + j : Nat)) := by
    intro j
    induction j with
    | zero => intro k h; unfold watershed_days; rw [if_pos (by omega), List.getElem?_cons_zero, Nat.add_zero]
    | succ j ih =>
      intro k h
      unfold watershed_days
      rw [if_pos (by omega), List.getElem?_cons_succ,
        show wrap ((k : Int) + 1) = ((k+1 : Nat) : Int) by rw [wrap_id] <;> omega, ih (k+1) (by omega),
        show k + 1 + j = k + (j + 1) by omega]
  have := g i 0 (by omega); rw [Nat.zero_add] at this; exact this

end Envspec.VoxLink

#print axioms Envspec.VoxLink.between_iff
#print axioms Envspec.VoxLink.whole_area_checked
#print axioms Envspec.VoxLink.unit_day_present
#print axioms Envspec.VoxLink.watershed_day_present
#print axioms Envspec.VoxLink.watershed_days_get
