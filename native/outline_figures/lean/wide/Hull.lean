import WideDefs
import Points
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology

/-! The smallest convex shape that holds a list of corners: the ways along its east and its west side are what `Vox.east_way` and `Vox.west_way` give. -/
noncomputable section
open Classical
namespace Shapes
open Vox

/-! ## One way, in whole numbers -/

/-- Not below 0 when `c` is on the line from `a` up to `b` or to the west of it. -/
def west (a b c : Corner) : ℤ := (c.y - a.y) * (b.x - a.x) - (c.x - a.x) * (b.y - a.y)

theorem west_below {p q s c : Corner} (h1 : p.y < q.y) (h2 : q.y < s.y) (h3 : p.y ≤ c.y) (h4 : 0 ≤ west p q c) (h5 : 0 ≤ west p s q) : 0 ≤ west p s c := by
  have e : (q.y - p.y) * west p s c = (s.y - p.y) * west p q c + (c.y - p.y) * west p s q := by unfold west; ring
  have : 0 ≤ (q.y - p.y) * west p s c := by rw [e]; exact add_nonneg (mul_nonneg (by omega) h4) (mul_nonneg (by omega) h5)
  exact nonneg_of_mul_nonneg_right this (by omega)
theorem west_between {p q s c : Corner} (h1 : p.y ≤ q.y) (h2 : q.y < s.y) (h3 : c.y ≤ s.y) (h4 : 0 ≤ west q s c) (h5 : 0 ≤ west p s q) : 0 ≤ west p s c := by
  have e : (s.y - q.y) * west p s c = (s.y - p.y) * west q s c + (s.y - c.y) * west p s q := by unfold west; ring
  have : 0 ≤ (s.y - q.y) * west p s c := by rw [e]; exact add_nonneg (mul_nonneg (by omega) h4) (mul_nonneg (by omega) h5)
  exact nonneg_of_mul_nonneg_right this (by omega)
theorem west_above {p q s c : Corner} (h1 : p.y < q.y) (h2 : q.y < s.y) (h3 : q.y ≤ c.y) (h4 : 0 ≤ west q s c) (h5 : west p s q ≤ 0) : 0 ≤ west p q c := by
  have e : (s.y - q.y) * west p q c = (q.y - p.y) * west q s c + (c.y - q.y) * (-west p s q) := by unfold west; ring
  have : 0 ≤ (s.y - q.y) * west p q c := by rw [e]; exact add_nonneg (mul_nonneg (by omega) h4) (mul_nonneg (by omega) (by omega))
  exact nonneg_of_mul_nonneg_right this (by omega)
theorem bulges_iff (p q s : Corner) : bulges p q s = true ↔ west p s q < 0 := by
  unfold bulges west; rw [decide_eq_true_iff]; constructor <;> intro h <;> linarith

/-- The neighbours in a way. -/
def steps : List Corner → List (Corner × Corner)
  | a :: b :: l => (a, b) :: steps (b :: l)
  | _ => []
def Up (w : List Corner) : Prop := w.Pairwise fun a b => a.y < b.y

/-- A way that has all of `l` to its west, for corners from the height of its first one on. -/
structure Bounds (w l : List Corner) : Prop where
  up : Up w
  sub : ∀ c ∈ w, c ∈ l
  low : ∀ a ∈ w.head?, ∀ c ∈ l, a.y ≤ c.y ∧ (c.y = a.y → c.x ≤ a.x)
  high : ∀ a ∈ w.getLast?, ∀ c ∈ l, c.y ≤ a.y
  some : l ≠ [] → w ≠ []
  held : ∀ s ∈ steps w, ∀ c ∈ l, 0 ≤ west s.1 s.2 c

theorem steps_mem {w : List Corner} : ∀ s ∈ steps w, s.1 ∈ w ∧ s.2 ∈ w := by
  induction w with
  | nil => simp [steps]
  | cons a w ih =>
    rcases w with _ | ⟨b, w⟩
    · simp [steps]
    · intro s hs; simp only [steps, List.mem_cons] at hs
      rcases hs with rfl | hs
      · simp
      · have := ih s hs; simp only [List.mem_cons] at this ⊢; tauto

theorem west_next {a b c p : Corner} (h1 : a.y < b.y) (h2 : b.y < c.y) (h3 : p.y ≤ b.y) (h4 : 0 ≤ west a b p) (h5 : 0 ≤ west b c a) : 0 ≤ west b c p := by
  have e : (b.y - a.y) * west b c p = (c.y - b.y) * west a b p + (b.y - p.y) * west b c a := by unfold west; ring
  have : 0 ≤ (b.y - a.y) * west b c p := by rw [e]; exact add_nonneg (mul_nonneg (by omega) h4) (mul_nonneg (by omega) h5)
  exact nonneg_of_mul_nonneg_right this (by omega)
/-- A corner below a way that is west of its first edge is west of all. -/
theorem west_all {p : Corner} : ∀ (w : List Corner) (a b : Corner), Up (a :: b :: w) → (∀ s ∈ steps (a :: b :: w), ∀ c ∈ a :: b :: w, 0 ≤ west s.1 s.2 c) → p.y ≤ a.y → 0 ≤ west a b p →
    ∀ s ∈ steps (a :: b :: w), 0 ≤ west s.1 s.2 p := by
  intro w; induction w with
  | nil => intro a b _ _ _ h s hs; simp only [steps, List.mem_singleton] at hs; subst hs; exact h
  | cons c w ih =>
    intro a b up held hp h s hs
    have h1 : a.y < b.y := (List.pairwise_cons.1 up).1 b (by simp)
    have up' := (List.pairwise_cons.1 up).2
    have h2 : b.y < c.y := (List.pairwise_cons.1 up').1 c (by simp)
    rw [steps, List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact h
    · exact ih b c up' (fun s hs d hd => held s (by rw [steps]; exact List.mem_cons_of_mem _ hs) d (List.mem_cons_of_mem _ hd)) (hp.trans h1.le)
        (west_next h1 h2 (hp.trans h1.le) h (held (b, c) (by simp [steps]) a (by simp))) s hs

/-- `with_start` when `p` is below: `q` is the first corner of what is left of the way, and all that is not above `q` is west of the line from `p` to `q`. -/
theorem start_above {p : Corner} {l : List Corner} (hp : ∀ c ∈ l, p.y ≤ c.y) : ∀ (w : List Corner) (q : Corner), p.y < q.y → Up (q :: w) → (∀ c ∈ q :: w, c ∈ l) →
    (∀ a ∈ (q :: w).getLast?, ∀ c ∈ l, c.y ≤ a.y) → (∀ s ∈ steps (q :: w), ∀ c ∈ l, 0 ≤ west s.1 s.2 c) →
    (∀ c ∈ l, c.y ≤ q.y → 0 ≤ west p q c) → (∀ c ∈ l, c.y = p.y → c.x ≤ p.x) → Bounds (with_start p (q :: w)) (p :: l) := by
  intro w; induction w with
  | nil =>
    intro q h1 up sub hi held low same
    have e : with_start p [q] = [p, q] := by simp [with_start, h1.ne]
    rw [e]
    refine ⟨by simp [Up, h1], ?_, ?_, ?_, by simp, ?_⟩
    · intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc ⊢; rcases hc with rfl | rfl; exacts [Or.inl rfl, Or.inr (sub _ (by simp))]
    · intro a ha c hc; simp only [List.head?_cons, Option.mem_some_iff] at ha; subst ha
      rcases List.mem_cons.1 hc with rfl | hc; exacts [by simp, ⟨hp c hc, same c hc⟩]
    · intro a ha c hc; simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_some_iff] at ha; subst ha
      rcases List.mem_cons.1 hc with rfl | hc; exacts [h1.le, hi q (by simp) c hc]
    · intro s hs c hc; simp only [steps, List.mem_singleton] at hs; subst hs
      rcases List.mem_cons.1 hc with rfl | hc; exacts [by simp [west], low c hc (hi q (by simp) c hc)]
  | cons s w ih =>
    intro q h1 up sub hi held low same
    have h2 : q.y < s.y := by simp only [Up, List.pairwise_cons, List.mem_cons] at up; exact up.1 s (Or.inl rfl)
    have hs := held (q, s) (by simp [steps])
    by_cases hb : bulges p q s = true
    · have e : with_start p (q :: s :: w) = p :: q :: s :: w := by rw [with_start.eq_def]; simp [h1.ne, hb]
      rw [e]
      refine ⟨?_, ?_, ?_, ?_, by simp, ?_⟩
      · refine List.pairwise_cons.2 ⟨fun c hc => ?_, up⟩
        rcases List.mem_cons.1 hc with rfl | hc; exacts [h1, h1.trans ((List.pairwise_cons.1 up).1 c hc)]
      · intro c hc; rcases List.mem_cons.1 hc with rfl | hc; exacts [by simp, List.mem_cons_of_mem _ (sub c hc)]
      · intro a ha c hc; simp only [List.head?_cons, Option.mem_some_iff] at ha; subst ha
        rcases List.mem_cons.1 hc with rfl | hc; exacts [by simp, ⟨hp c hc, same c hc⟩]
      · intro a ha c hc
        have ha' : a ∈ (q :: s :: w).getLast? := by simpa using ha
        rcases List.mem_cons.1 hc with rfl | hc
        · exact h1.le.trans (hi a ha' q (sub q (by simp)))
        · exact hi a ha' c hc
      · intro t ht c hc
        rw [steps, List.mem_cons] at ht
        rcases ht with rfl | ht
        · rcases List.mem_cons.1 hc with rfl | hc
          · simp [west]
          · rcases le_total c.y q.y with h | h
            · exact low c hc h
            · exact west_above h1 h2 h (hs c hc) ((bulges_iff p q s).1 hb).le
        · rcases List.mem_cons.1 hc with rfl | hc
          · refine west_all w q s up (fun t ht d hd => held t ht d (sub d hd)) h1.le ?_ t ht
            have : west q s c = -west c s q := by unfold west; ring
            have := (bulges_iff c q s).1 hb; omega
          · exact held t ht c hc
    · have h5 : 0 ≤ west p s q := by rw [bulges_iff] at hb; omega
      have e : with_start p (q :: s :: w) = with_start p (s :: w) := by rw [with_start.eq_def p (q :: s :: w)]; simp [h1.ne, hb]
      rw [e]
      refine ih s (h1.trans h2) (List.pairwise_cons.1 up).2 (fun c hc => sub c (List.mem_cons_of_mem _ hc)) (fun a ha => hi a (by simpa using ha))
        (fun t ht => held t (by rw [steps]; exact List.mem_cons_of_mem _ ht)) (fun c hc h => ?_) same
      rcases le_total c.y q.y with h' | h'
      · exact west_below h1 h2 (hp c hc) (low c hc h') h5
      · exact west_between h1.le h2 h (hs c hc) h5

/-- One corner more in front, that is not above the others. -/
theorem start_ok {p : Corner} {w l : List Corner} (h : Bounds w l) (hp : ∀ c ∈ l, p.y ≤ c.y) : Bounds (with_start p w) (p :: l) := by
  rcases w with _ | ⟨q, w⟩
  · have hl : l = [] := by by_contra hl; exact h.some hl rfl
    subst hl; simp only [with_start]
    exact ⟨by simp [Up], by simp, by simp, by simp, by simp, by simp [steps]⟩
  obtain ⟨up, sub, low0, hi, -, held⟩ := h
  have hq := hp q (sub q (by simp)); have low := low0 q (by simp); clear low0
  rcases hq.lt_or_eq with h1 | h1
  · refine start_above hp w q h1 up sub hi held (fun c hc h => ?_) (fun c hc h => ?_)
    · have h2 : c.y = q.y := le_antisymm h (low c hc).1
      have := (low c hc).2 h2; unfold west; rw [h2]; nlinarith
    · have := (low c hc).1; omega
  by_cases hx : p.x ≤ q.x
  · have e : with_start p (q :: w) = q :: w := by rw [with_start.eq_def]; simp [h1, hx]
    rw [e]
    refine ⟨up, fun c hc => List.mem_cons_of_mem _ (sub c hc), ?_, ?_, by simp, ?_⟩
    · intro a ha c hc; simp only [List.head?_cons, Option.mem_some_iff] at ha; subst ha
      rcases List.mem_cons.1 hc with rfl | hc; exacts [⟨h1.ge, fun _ => hx⟩, low c hc]
    · intro a ha c hc
      rcases List.mem_cons.1 hc with rfl | hc; exacts [h1.le.trans (hi a ha q (sub q (by simp))), hi a ha c hc]
    · intro t ht c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · rcases w with _ | ⟨s, w⟩
        · simp [steps] at ht
        · refine west_all w q s up (fun t ht d hd => held t ht d (sub d hd)) h1.le ?_ t ht
          have : q.y < s.y := (List.pairwise_cons.1 up).1 s (by simp)
          unfold west; rw [h1]; nlinarith
      · exact held t ht c hc
  · push Not at hx
    have e : with_start p (q :: w) = with_start p w := by rw [with_start.eq_def p (q :: w)]; simp [h1, hx]
    rw [e]
    rcases w with _ | ⟨s, w⟩
    · simp only [with_start]
      refine ⟨by simp [Up], by simp, ?_, ?_, by simp, by simp [steps]⟩
      · intro a ha c hc; simp only [List.head?_cons, Option.mem_some_iff] at ha; subst ha
        rcases List.mem_cons.1 hc with rfl | hc; exacts [by simp, ⟨hp c hc, fun h => ((low c hc).2 (h.trans h1)).trans hx.le⟩]
      · intro a ha c hc; simp only [List.getLast?_singleton, Option.mem_some_iff] at ha; subst ha
        rcases List.mem_cons.1 hc with rfl | hc; exacts [le_rfl, (hi q (by simp) c hc).trans h1.ge]
    · have h2 : q.y < s.y := (List.pairwise_cons.1 up).1 s (by simp)
      refine start_above hp w s (h1.trans_lt h2) (List.pairwise_cons.1 up).2 (fun c hc => sub c (List.mem_cons_of_mem _ hc)) (fun a ha => hi a (by simpa using ha))
        (fun t ht => held t (by rw [steps]; exact List.mem_cons_of_mem _ ht)) (fun c hc h => ?_) (fun c hc h => ((low c hc).2 (h.trans h1)).trans hx.le)
      have := held (q, s) (by simp [steps]) c hc
      unfold west at this ⊢; simp only at this; rw [h1]; nlinarith [(low c hc).1]

def Sorted (l : List Corner) : Prop := l.Pairwise fun a b => a.y ≤ b.y
theorem east_ok : ∀ l : List Corner, Sorted l → Bounds (east_way l) l
  | [], _ => ⟨by simp [Up, east_way], by simp [east_way], by simp, by simp, by simp, by simp [east_way, steps]⟩
  | c :: l, h => start_ok (east_ok l (List.pairwise_cons.1 h).2) (List.pairwise_cons.1 h).1

/-! ## Its other side -/

def mir (c : Corner) : Corner := { x := 0 - c.x, y := c.y }
theorem mirrored_eq : ∀ l : List Corner, mirrored l = l.map mir
  | [] => rfl
  | c :: l => by simp only [mirrored, List.map_cons, mirrored_eq l]; rfl
theorem mir_mir (c : Corner) : mir (mir c) = c := by simp [mir]
theorem west_mir (a b c : Corner) : west (mir a) (mir b) c = -west a b (mir c) := by unfold west mir; simp only; ring
theorem steps_mir : ∀ w : List Corner, steps (w.map mir) = (steps w).map fun s => (mir s.1, mir s.2)
  | [] => rfl
  | [_] => rfl
  | a :: b :: w => by have := steps_mir (b :: w); simp only [List.map_cons, steps] at this ⊢; rw [this]

structure WestBounds (w l : List Corner) : Prop where
  up : Up w
  sub : ∀ c ∈ w, c ∈ l
  low : ∀ a ∈ w.head?, ∀ c ∈ l, a.y ≤ c.y
  high : ∀ a ∈ w.getLast?, ∀ c ∈ l, c.y ≤ a.y
  some : l ≠ [] → w ≠ []
  held : ∀ s ∈ steps w, ∀ c ∈ l, west s.1 s.2 c ≤ 0

theorem west_ok (l : List Corner) (h : Sorted l) : WestBounds (west_way l) l := by
  have hm : Sorted (mirrored l) := by rw [mirrored_eq]; exact List.pairwise_map.2 h
  obtain ⟨up, sub, low, hi, some_, held⟩ := east_ok _ hm
  have mem : ∀ c, c ∈ l → mir c ∈ mirrored l := fun c hc => by rw [mirrored_eq]; exact List.mem_map_of_mem hc
  unfold west_way; set w := east_way (mirrored l); rw [mirrored_eq w]
  refine ⟨List.pairwise_map.2 up, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc; obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
    have := sub d hd; rw [mirrored_eq] at this; obtain ⟨e, he, rfl⟩ := List.mem_map.1 this; rwa [mir_mir]
  · intro a ha c hc; simp only [List.head?_map, Option.mem_map] at ha; obtain ⟨d, hd, rfl⟩ := ha; exact (low d hd _ (mem c hc)).1
  · intro a ha c hc; simp only [List.getLast?_map, Option.mem_map] at ha; obtain ⟨d, hd, rfl⟩ := ha; exact hi d hd (mir c) (mem c hc)
  · intro hl; have := some_ (by rw [mirrored_eq]; simpa using hl); simpa using this
  · intro s hs c hc; rw [steps_mir] at hs; obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
    simp only [west_mir]; have := held t ht _ (mem c hc); omega

/-! ## The points between the two ways -/

def westR (a b : Corner) (p : Pt) : ℝ := (p.2 - a.y) * (b.x - a.x) - (p.1 - a.x) * (b.y - a.y)
theorem westR_cast (a b c : Corner) : westR a b (cast c) = west a b c := by unfold westR west cast; push_cast; ring

/-- The convex shape of a list of corners. -/
def hull (l : List Corner) : Set Pt := convexHull ℝ {p | ∃ c ∈ l, p = cast c}
theorem hull_mem {l : List Corner} {c : Corner} (h : c ∈ l) : cast c ∈ hull l := subset_convexHull ℝ _ ⟨c, h, rfl⟩
theorem hull_convex (l : List Corner) : Convex ℝ (hull l) := convex_convexHull ℝ _
theorem hull_least {l : List Corner} {S : Set Pt} (hS : Convex ℝ S) (h : ∀ c ∈ l, cast c ∈ S) : hull l ⊆ S := convexHull_min (by rintro p ⟨c, hc, rfl⟩; exact h c hc) hS
theorem hull_mono {l k : List Corner} (h : ∀ c ∈ l, cast c ∈ hull k) : hull l ⊆ hull k := hull_least (hull_convex k) h

/-- At each height of the way there is a point of the hull on it. -/
theorem way_point {l : List Corner} (P : Corner → Corner → Pt → Prop) {p : Pt} :
    ∀ (w : List Corner) (a b : Corner), Up (a :: b :: w) → (∀ c ∈ a :: b :: w, c ∈ l) → (∀ s ∈ steps (a :: b :: w), P s.1 s.2 p) → (a.y : ℝ) ≤ p.2 →
      (∀ z ∈ (a :: b :: w).getLast?, p.2 ≤ z.y) → ∃ s : Corner × Corner, s.1.y < s.2.y ∧ P s.1 s.2 p ∧ ∃ x, (x, p.2) ∈ hull l ∧ westR s.1 s.2 (x, p.2) = 0 := by
  have one : ∀ a b : Corner, a ∈ l → b ∈ l → a.y < b.y → (a.y : ℝ) ≤ p.2 → p.2 ≤ b.y → ∃ x, (x, p.2) ∈ hull l ∧ westR a b (x, p.2) = 0 := by
    intro a b ha hb h h1 h2
    have hr : (0 : ℝ) < b.y - a.y := by have : (a.y : ℝ) < b.y := by exact_mod_cast h
                                        linarith
    set t : ℝ := (p.2 - a.y) / (b.y - a.y) with ht
    have t0 : 0 ≤ t := div_nonneg (by linarith) hr.le
    have t1 : t ≤ 1 := (div_le_one hr).2 (by linarith)
    have te : t * (b.y - a.y) = p.2 - a.y := div_mul_cancel₀ _ hr.ne'
    refine ⟨a.x + t * (b.x - a.x), ?_, ?_⟩
    · have := hull_convex l (hull_mem ha) (hull_mem hb) (sub_nonneg.2 t1) t0 (by ring)
      convert this using 1
      ext <;> simp [cast] <;> linarith
    · unfold westR; simp only; rw [← te]; ring
  intro w; induction w with
  | nil =>
    intro a b up sub held h1 h2
    have h := (List.pairwise_cons.1 up).1 b (by simp)
    exact ⟨(a, b), h, held (a, b) (by simp [steps]), one a b (sub a (by simp)) (sub b (by simp)) h h1 (h2 b (by simp))⟩
  | cons c w ih =>
    intro a b up sub held h1 h2
    have h := (List.pairwise_cons.1 up).1 b (by simp)
    rcases le_total p.2 b.y with h3 | h3
    · exact ⟨(a, b), h, held (a, b) (by simp [steps]), one a b (sub a (by simp)) (sub b (by simp)) h h1 h3⟩
    · exact ih b c (List.pairwise_cons.1 up).2 (fun c hc => sub c (List.mem_cons_of_mem _ hc)) (fun s hs => held s (by rw [steps]; exact List.mem_cons_of_mem _ hs)) h3
        (fun z hz => h2 z (by simpa using hz))

theorem two_of {w l : List Corner} (hs : ∀ c ∈ w, c ∈ l) (low : ∀ a ∈ w.head?, ∀ c ∈ l, a.y ≤ c.y) (high : ∀ a ∈ w.getLast?, ∀ c ∈ l, c.y ≤ a.y) (hw : w ≠ [])
    {c d : Corner} (hc : c ∈ l) (hd : d ∈ l) (h : c.y < d.y) : ∃ a b v, w = a :: b :: v := by
  rcases w with _ | ⟨a, _ | ⟨b, v⟩⟩
  · exact absurd rfl hw
  · have := low a (by simp) c hc; have := high a (by simp) d hd; omega
  · exact ⟨a, b, v, rfl⟩

/-- Between two heights, and between the two ways of `l`. -/
def Lies (lo hi : ℤ) (l : List Corner) (p : Pt) : Prop :=
  (lo : ℝ) ≤ p.2 ∧ p.2 ≤ hi ∧ (∀ s ∈ steps (east_way l), 0 ≤ westR s.1 s.2 p) ∧ ∀ s ∈ steps (west_way l), westR s.1 s.2 p ≤ 0

/-- The hull is what lies between the heights of the lowest and the highest corner, not to the east of the one way and not to the west of the other. -/
theorem hull_both {l : List Corner} (h : Sorted l) {lo hi : ℤ} (hlo : (∃ c ∈ l, c.y = lo) ∧ ∀ c ∈ l, lo ≤ c.y) (hhi : (∃ c ∈ l, c.y = hi) ∧ ∀ c ∈ l, c.y ≤ hi) (lh : lo < hi) (p : Pt) :
    (p ∈ hull l → Lies lo hi l p) ∧ ∀ k : List Corner, (∀ c ∈ east_way l, c ∈ k) → (∀ c ∈ west_way l, c ∈ k) → Lies lo hi l p → p ∈ hull k := by
  have E := east_ok l h; have W := west_ok l h
  obtain ⟨⟨c, hc, ec⟩, lo2⟩ := hlo; obtain ⟨⟨d, hd, ed⟩, hi2⟩ := hhi
  constructor
  · have convex : Convex ℝ {p : Pt | (lo : ℝ) ≤ p.2 ∧ p.2 ≤ hi ∧ (∀ s ∈ steps (east_way l), 0 ≤ westR s.1 s.2 p) ∧ ∀ s ∈ steps (west_way l), westR s.1 s.2 p ≤ 0} := by
      rintro p ⟨p1, p2, p3, p4⟩ q ⟨q1, q2, q3, q4⟩ a b ha hb hab
      have lin : ∀ s : Corner × Corner, westR s.1 s.2 (a • p + b • q) = a * westR s.1 s.2 p + b * westR s.1 s.2 q := by
        intro s; have : b = 1 - a := by linarith
        subst this; unfold westR; simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      refine ⟨?_, ?_, fun s hs => ?_, fun s hs => ?_⟩
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; have e : (lo : ℝ) = a * lo + b * lo := by rw [← add_mul, hab, one_mul]
        rw [e]; exact add_le_add (mul_le_mul_of_nonneg_left p1 ha) (mul_le_mul_of_nonneg_left q1 hb)
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; have e : (hi : ℝ) = a * hi + b * hi := by rw [← add_mul, hab, one_mul]
        rw [e]; exact add_le_add (mul_le_mul_of_nonneg_left p2 ha) (mul_le_mul_of_nonneg_left q2 hb)
      · rw [lin]; exact add_nonneg (mul_nonneg ha (p3 s hs)) (mul_nonneg hb (q3 s hs))
      · rw [lin]; exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (p4 s hs)) (mul_nonpos_of_nonneg_of_nonpos hb (q4 s hs))
    refine fun hp => hull_least convex (fun c hc => ?_) hp
    refine ⟨by simp only [cast]; exact_mod_cast lo2 c hc, by simp only [cast]; exact_mod_cast hi2 c hc, fun s hs => ?_, fun s hs => ?_⟩ <;> rw [westR_cast]
    · exact_mod_cast E.held s hs c hc
    · exact_mod_cast W.held s hs c hc
  · rintro k ke kw ⟨p1, p2, p3, p4⟩
    have ne : l ≠ [] := List.ne_nil_of_mem hc
    have find : ∀ (P : Corner → Corner → Pt → Prop) (w : List Corner), Up w → (∀ c ∈ w, c ∈ l) → (∀ c ∈ w, c ∈ k) → (∀ a ∈ w.head?, ∀ c ∈ l, a.y ≤ c.y) → (∀ a ∈ w.getLast?, ∀ c ∈ l, c.y ≤ a.y) → w ≠ [] →
        (∀ s ∈ steps w, P s.1 s.2 p) → ∃ s : Corner × Corner, s.1.y < s.2.y ∧ P s.1 s.2 p ∧ ∃ x, (x, p.2) ∈ hull k ∧ westR s.1 s.2 (x, p.2) = 0 := by
      intro P w up sub subk low high hw held
      obtain ⟨a, b, v, rfl⟩ := two_of sub low high hw hc hd (by omega)
      refine way_point P v a b up subk held ?_ ?_
      · have := low a (by simp) c hc
        have : (a.y : ℝ) ≤ lo := by exact_mod_cast ec ▸ this
        linarith
      · intro z hz; have := high z hz d hd
        have : (hi : ℝ) ≤ z.y := by exact_mod_cast ed ▸ this
        linarith
    obtain ⟨⟨a, b⟩, h1, h2, x, h3, h4⟩ := find (fun a b p => 0 ≤ westR a b p) _ E.up E.sub ke (fun a ha c hc => (E.low a ha c hc).1) E.high (E.some ne) p3
    obtain ⟨⟨a', b'⟩, h1', h2', x', h3', h4'⟩ := find (fun a b p => westR a b p ≤ 0) _ W.up W.sub kw W.low W.high (W.some ne) p4
    simp only at h1 h2 h4 h1' h2' h4'
    have g1 : (a.y : ℝ) < b.y := by exact_mod_cast h1
    have g2 : (a'.y : ℝ) < b'.y := by exact_mod_cast h1'
    have e1 : p.1 ≤ x := by unfold westR at h2 h4; simp only at h4; by_contra hn; push Not at hn; nlinarith [mul_pos (sub_pos.2 hn) (sub_pos.2 g1)]
    have e2 : x' ≤ p.1 := by unfold westR at h2' h4'; simp only at h4'; by_contra hn; push Not at hn; nlinarith [mul_pos (sub_pos.2 hn) (sub_pos.2 g2)]
    have seg : p ∈ segment ℝ ((x', p.2) : Pt) (x, p.2) := by
      rcases (e2.trans e1).eq_or_lt with h | h
      · have : p = (x', p.2) := Prod.ext (by simp only; linarith) rfl
        rw [this]; exact left_mem_segment ℝ _ _
      · have hr : 0 < x - x' := by linarith
        refine ⟨(x - p.1) / (x - x'), (p.1 - x') / (x - x'), div_nonneg (by linarith) hr.le, div_nonneg (by linarith) hr.le, by field_simp; ring, ?_⟩
        ext <;> simp <;> field_simp <;> ring
    exact (hull_convex k).segment_subset h3' h3 seg
theorem hull_iff {l : List Corner} (h : Sorted l) {lo hi : ℤ} (hlo : (∃ c ∈ l, c.y = lo) ∧ ∀ c ∈ l, lo ≤ c.y) (hhi : (∃ c ∈ l, c.y = hi) ∧ ∀ c ∈ l, c.y ≤ hi) (lh : lo < hi) (p : Pt) :
    p ∈ hull l ↔ Lies lo hi l p := ⟨(hull_both h hlo hhi lh p).1, (hull_both h hlo hhi lh p).2 l (east_ok l h).sub (west_ok l h).sub⟩

end Shapes
