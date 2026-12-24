import Std

/- Can a shared error allowance reverse the sign of Sen's slope?

   `a` holds the mapped crop-hectares of each year and `x` any corrected
   values. The allowance bounds the sum of |a i - x i| over all years.
   All years are divided by one positive area U, which may itself be
   unknown, so the claims hold for every U > 0. -/

/-! ## Statement -/

def pairs : List α → List (α × α)
  | [] => []
  | x :: xs => xs.map (x, ·) ++ pairs xs

/-- All pairwise slopes of the intensities x i / U, earlier year first. -/
def slopes (U : Rat) (x : List Rat) : List Rat :=
  (pairs x.zipIdx).map fun (p, q) => (q.1 / U - p.1 / U) / ((q.2 : Rat) - (p.2 : Rat))

/-- Middle element of the sorted list. This is the median for odd lengths. -/
def middle (l : List Rat) : Rat :=
  (l.mergeSort (fun a b => decide (a ≤ b)))[l.length / 2]?.getD 0

def absR (r : Rat) : Rat := if 0 ≤ r then r else -r

def cost : List Int → List Rat → Rat
  | a :: as, x :: xs => absR ((a : Rat) - x) + cost as xs
  | _, _ => 0

/-! ## Checker -/

/-- Each element with the rest of the list. -/
def picks : List α → List (α × List α)
  | [] => []
  | x :: xs => (x, xs) :: (picks xs).map fun (y, r) => (y, x :: r)

def perms : Nat → List α → List (List α)
  | 0, _ => [[]]
  | n+1, l => (picks l).flatMap fun (y, r) => (perms n r).map (y :: ·)

/-- Lower bound on the cost of making a list nondecreasing. Disjoint pairs
    that are out of order each cost at least their gap. -/
def bound : Nat → List Int → Int
  | 0, _ => 0
  | _, [] => 0
  | n+1, a :: as =>
    ((picks as).map fun (b, r) => a - b + bound n r).foldl max (bound n as)

def ups (l : List (Int × Nat)) : Nat := (pairs l).countP fun (p, q) => decide (p.2 < q.2)

/-- Every order of the years with at least k rising pairs costs at least B. -/
def certify (a : List Int) (k : Nat) (B : Int) : Bool :=
  (perms a.length a.zipIdx).all fun s =>
    decide (ups s < k) || decide (B ≤ bound a.length (s.map (·.1)))

/-! ## Soundness -/

theorem picks_perm {l : List α} {y : α} {r : List α} (h : (y, r) ∈ picks l) :
    l.Perm (y :: r) := by
  induction l generalizing y r with
  | nil => simp [picks] at h
  | cons x xs ih =>
    simp only [picks, List.mem_cons, List.mem_map, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨⟨z, s⟩, hz, rfl, rfl⟩
    · exact .refl _
    · exact ((ih hz).cons x).trans (.swap _ _ _)

theorem mem_picks {l : List α} {y : α} (h : y ∈ l) : ∃ r, (y, r) ∈ picks l := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨xs, by simp [picks]⟩
    · obtain ⟨r, hr⟩ := ih h
      exact ⟨x :: r, by simp only [picks, List.mem_cons, List.mem_map]; exact .inr ⟨_, hr, rfl⟩⟩

theorem mem_perms {l s : List α} (h : s.Perm l) : s ∈ perms l.length l := by
  induction s generalizing l with
  | nil => simp [h.symm.eq_nil, perms]
  | cons y ys ih =>
    obtain ⟨r, hr⟩ := mem_picks (h.subset (List.mem_cons_self ..))
    have p := picks_perm hr
    have q : ys.Perm r := (h.trans p).cons_inv
    have len : l.length = r.length + 1 := by simpa using p.length_eq
    rw [len]
    simp only [perms, List.mem_flatMap, List.mem_map]
    exact ⟨_, hr, _, ih q, rfl⟩

def total : List (Int × Rat) → Rat
  | [] => 0
  | p :: l => absR ((p.1 : Rat) - p.2) + total l

theorem absR_nonneg (r : Rat) : 0 ≤ absR r := by unfold absR; split <;> grind
theorem le_absR (r : Rat) : r ≤ absR r := by unfold absR; split <;> grind
theorem neg_le_absR (r : Rat) : -r ≤ absR r := by unfold absR; split <;> grind

theorem total_nonneg (l : List (Int × Rat)) : 0 ≤ total l := by
  induction l with
  | nil => simp [total]
  | cons p l ih => have := absR_nonneg ((p.1 : Rat) - p.2); simp only [total]; grind

theorem total_perm {l m : List (Int × Rat)} (h : l.Perm m) : total l = total m := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [total, ih]
  | swap => simp only [total]; grind
  | trans _ _ h k => exact h.trans k

theorem picks_map (f : α → β) (l : List α) :
    picks (l.map f) = (picks l).map fun (y, r) => (f y, r.map f) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [picks, ih, Function.comp_def]

theorem foldl_max_le (l : List Int) (b : Int) (T : Rat) (hb : (b : Rat) ≤ T)
    (h : ∀ v ∈ l, (v : Rat) ≤ T) : ((l.foldl max b : Int) : Rat) ≤ T := by
  induction l generalizing b with
  | nil => simpa using hb
  | cons v l ih =>
    simp only [List.foldl_cons]
    apply ih
    · rcases Int.le_total b v with q | q
      · rw [Int.max_eq_right q]; exact h v (List.mem_cons_self ..)
      · rw [Int.max_eq_left q]; exact hb
    · intro w hw; exact h w (List.mem_cons_of_mem _ hw)

theorem bound_le (n : Nat) (l : List (Int × Rat)) (s : l.Pairwise (·.2 ≤ ·.2)) :
    ((bound n (l.map (·.1)) : Int) : Rat) ≤ total l := by
  induction n generalizing l with
  | zero => simpa [bound] using total_nonneg l
  | succ n ih =>
    cases l with
    | nil => simp [bound, total]
    | cons p l =>
      obtain ⟨hp, hl⟩ := List.pairwise_cons.mp s
      simp only [List.map_cons, bound]
      apply foldl_max_le
      · have := ih l hl
        have := absR_nonneg ((p.1 : Rat) - p.2)
        simp only [total]; grind
      · intro v hv
        rw [picks_map] at hv
        simp only [List.map_map, List.mem_map, Function.comp] at hv
        obtain ⟨⟨q, r⟩, hq, rfl⟩ := hv
        have perm := picks_perm hq
        have hr : r.Pairwise (·.2 ≤ ·.2) := by
          have sub : r.Sublist l := by
            clear perm hp hl s ih
            induction l generalizing q r with
            | nil => simp [picks] at hq
            | cons x xs ih =>
              simp only [picks, List.mem_cons, List.mem_map, Prod.mk.injEq] at hq
              rcases hq with ⟨rfl, rfl⟩ | ⟨⟨z, t⟩, hz, rfl, rfl⟩
              · exact List.sublist_cons_self _ _
              · exact (ih _ _ hz).cons_cons x
          exact hl.sublist sub
        have h1 := ih r hr
        have h2 := hp q (perm.symm.subset (List.mem_cons_self ..))
        have h3 := le_absR ((p.1 : Rat) - p.2)
        have h4 := neg_le_absR ((q.1 : Rat) - q.2)
        have h5 : total l = absR ((q.1 : Rat) - q.2) + total r := by rw [total_perm perm]; rfl
        have h6 : ((p.1 - q.1 + bound n (r.map (·.1)) : Int) : Rat)
            = (p.1 : Rat) - q.1 + (bound n (r.map (·.1)) : Int) := by
          rw [Rat.intCast_add, Rat.intCast_sub]
        simp only [total]
        grind

/-- Counting pairs with a symmetric test does not depend on the order. -/
theorem pairs_perm (g : α → α → Bool) (sym : ∀ a b, g a b = g b a) {l m : List α}
    (h : l.Perm m) : (pairs l).countP (fun p => g p.1 p.2) = (pairs m).countP (fun p => g p.1 p.2) := by
  induction h with
  | nil => rfl
  | cons x p ih =>
    simp only [pairs, List.countP_append, List.countP_map, ih, Function.comp_def]
    rw [p.countP_eq]
  | swap x y l =>
    simp only [pairs, List.countP_append, List.countP_map, List.map_cons, List.countP_cons,
      Function.comp_def, sym y x]
    omega
  | trans _ _ h k => exact h.trans k

theorem mem_pairs {R : α → α → Prop} {l : List α} (h : l.Pairwise R) :
    ∀ p ∈ pairs l, R p.1 p.2 := by
  induction l with
  | nil => simp [pairs]
  | cons x xs ih =>
    obtain ⟨hx, hs⟩ := List.pairwise_cons.mp h
    intro p hp
    simp only [pairs, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨y, hy, rfl⟩ | hp
    · exact hx y hy
    · exact ih hs p hp

/-- A year with its mapped value, corrected value and position. -/
abbrev Item := (Int × Rat) × Nat

def rises (p q : Item) : Bool :=
  if p.2 < q.2 then decide (p.1.2 ≤ q.1.2)
  else if q.2 < p.2 then decide (q.1.2 ≤ p.1.2) else true

def before (p q : Item) : Bool :=
  decide (p.1.2 < q.1.2) || (decide (p.1.2 = q.1.2) && decide (p.2 ≤ q.2))

theorem certify_items (l : List Item) (nodup : l.Pairwise (·.2 ≠ ·.2)) (k : Nat) (B : Int)
    (h : ∀ s ∈ perms l.length (l.map fun i => (i.1.1, i.2)),
      ups s < k ∨ B ≤ bound l.length (s.map (·.1)))
    (c : total (l.map (·.1)) < B) :
    (pairs l).countP (fun p => rises p.1 p.2) < k := by
  let m := l.mergeSort before
  have mp : m.Perm l := List.mergeSort_perm ..
  have ms : m.Pairwise fun a b => before a b = true := by
    apply List.pairwise_mergeSort
    · intro a b c; simp only [before, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; grind
    · intro a b; simp only [before, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; grind
  have mn : m.Pairwise (·.2 ≠ ·.2) := (mp.pairwise_iff (fun h => Ne.symm h)).mpr nodup
  have mem := mem_perms (mp.map fun i : Item => (i.1.1, i.2))
  rw [List.length_map] at mem
  have count : (pairs l).countP (fun p => rises p.1 p.2) =
      ups (m.map fun i => (i.1.1, i.2)) := by
    rw [← pairs_perm rises (by intro a b; simp only [rises]; grind) mp]
    have shape : ∀ t : List Item, pairs (t.map fun i => (i.1.1, i.2)) =
        (pairs t).map fun p => ((p.1.1.1, p.1.2), (p.2.1.1, p.2.2)) := by
      intro t
      induction t with
      | nil => rfl
      | cons x xs ih => simp [pairs, ih, Function.comp_def]
    rw [ups, shape, List.countP_map]
    apply List.countP_congr
    intro p hp
    have h1 := mem_pairs ms p hp
    have h2 := mem_pairs mn p hp
    simp only [before, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1
    simp only [rises, Function.comp]
    grind
  rw [count]
  rcases h _ mem with h | h
  · exact h
  · exfalso
    have sorted : (m.map (·.1)).Pairwise (·.2 ≤ ·.2) := by
      rw [List.pairwise_map]
      apply ms.imp
      intro a b h
      simp only [before, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      grind
    have lower := bound_le l.length _ sorted
    rw [total_perm (mp.map _)] at lower
    simp only [List.map_map, Function.comp_def] at lower h
    have : (B : Rat) ≤ _ := Rat.intCast_le_intCast.mpr h
    grind

/-- The middle of an odd list is negative if at most half are nonnegative. -/
theorem middle_neg (l : List Rat) (m : Nat) (len : l.length = 2*m+1)
    (h : l.countP (fun r => decide (0 ≤ r)) < m+1) : middle l < 0 := by
  let s := l.mergeSort (fun a b => decide (a ≤ b))
  have p : s.Perm l := List.mergeSort_perm ..
  have sorted : s.Pairwise fun a b => decide (a ≤ b) = true := by
    apply List.pairwise_mergeSort
    · intro a b c; simp only [decide_eq_true_eq]; grind
    · intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; grind
  have sl : s.length = 2*m+1 := by rw [p.length_eq, len]
  have hm : m < s.length := by omega
  have half : l.length / 2 = m := by omega
  unfold middle
  rw [half]
  change s[m]?.getD 0 < 0
  rw [List.getElem?_eq_getElem hm, Option.getD_some]
  apply Classical.byContradiction
  intro neg
  have nonneg : 0 ≤ s[m] := by grind
  have all : ∀ r ∈ s.drop m, 0 ≤ r := by
    intro r hr
    rw [List.drop_eq_getElem_cons hm] at hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact nonneg
    · have q := sorted.sublist (List.drop_sublist m s)
      rw [List.drop_eq_getElem_cons hm] at q
      have := (List.pairwise_cons.mp q).1 r hr
      simp only [decide_eq_true_eq] at this
      grind
  have c1 : (s.drop m).countP (fun r => decide (0 ≤ r)) = (s.drop m).length := by
    rw [List.countP_eq_length]; intro r hr; simpa using all r hr
  have c2 := (List.drop_sublist m s).countP_le (p := fun r => decide (0 ≤ r))
  rw [p.countP_eq, c1, List.length_drop] at c2
  omega

/-- The same fact for the opposite sign. -/
theorem middle_pos (l : List Rat) (m : Nat) (len : l.length = 2*m+1)
    (h : l.countP (fun r => decide (r ≤ 0)) < m+1) : 0 < middle l := by
  let s := l.mergeSort (fun a b => decide (a ≤ b))
  have p : s.Perm l := List.mergeSort_perm ..
  have sorted : s.Pairwise fun a b => decide (a ≤ b) = true := by
    apply List.pairwise_mergeSort
    · intro a b c; simp only [decide_eq_true_eq]; grind
    · intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; grind
  have sl : s.length = 2*m+1 := by rw [p.length_eq, len]
  have hm : m < s.length := by omega
  have half : l.length / 2 = m := by omega
  unfold middle
  rw [half]
  change 0 < s[m]?.getD 0
  rw [List.getElem?_eq_getElem hm, Option.getD_some]
  apply Classical.byContradiction
  intro neg
  have nonpos : s[m] ≤ 0 := by grind
  have all : ∀ r ∈ s.take (m+1), r ≤ 0 := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    rw [List.getElem_take]
    have him : i ≤ m := by simp at hi; omega
    rcases Nat.lt_or_eq_of_le him with q | q
    · have := List.pairwise_iff_getElem.mp sorted i m (by omega) hm q
      simp only [decide_eq_true_eq] at this
      grind
    · subst q; exact nonpos
  have c1 : (s.take (m+1)).countP (fun r => decide (r ≤ 0)) = (s.take (m+1)).length := by
    rw [List.countP_eq_length]; intro r hr; simpa using all r hr
  have c2 := (List.take_sublist (m+1) s).countP_le (p := fun r => decide (r ≤ 0))
  rw [p.countP_eq, c1, List.length_take] at c2
  omega

theorem div_nonneg_iff (r d : Rat) (hd : 0 < d) : 0 ≤ r / d ↔ 0 ≤ r := by
  rw [Rat.div_def]
  have hi : 0 < d⁻¹ := Rat.inv_pos.mpr hd
  constructor
  · intro h
    apply Classical.byContradiction
    intro n
    have : 0 < (-r) * d⁻¹ := Rat.mul_pos (by grind) hi
    grind
  · intro h; exact Rat.mul_nonneg h (by grind)

theorem total_zip (a : List Int) (x : List Rat) : total (a.zip x) = cost a x := by
  induction a generalizing x with
  | nil => rfl
  | cons a as ih => cases x with
    | nil => rfl
    | cons x xs => simp [total, cost, ih]

theorem certify_count (a : List Int) (x : List Rat) (U : Rat) (m : Nat) (B : Int)
    (same : x.length = a.length) (hU : 0 < U)
    (ok : certify a (m+1) B = true) (within : cost a x < B) :
    (slopes U x).countP (fun r => decide (0 ≤ r)) < m+1 := by
  let l : List Item := (a.zip x).zipIdx
  have ha : l.map (fun i => (i.1.1, i.2)) = a.zipIdx := by
    apply List.ext_getElem <;> simp [l, same]
  have hx : l.map (fun i => (i.1.2, i.2)) = x.zipIdx := by
    apply List.ext_getElem <;> simp [l, same]
  have len : l.length = a.length := by simp [l, same]
  have order : l.Pairwise (·.2 < ·.2) := by
    rw [List.pairwise_iff_getElem]; intro i j _ _ h; simpa [l] using h
  have cl : total (l.map (·.1)) = cost a x := by
    have : l.map (·.1) = a.zip x := by simp [l]
    rw [this, total_zip]
  have main := certify_items l (order.imp fun h => Nat.ne_of_lt h) (m+1) B
    (by rw [ha, len]; simpa [certify] using ok) (by rw [cl]; exact within)
  have shape : ∀ t : List Item, pairs (t.map fun i => (i.1.2, i.2)) =
      (pairs t).map fun p => ((p.1.1.2, p.1.2), (p.2.1.2, p.2.2)) := by
    intro t
    induction t with
    | nil => rfl
    | cons x xs ih => simp [pairs, ih, Function.comp_def]
  have eq : (slopes U x).countP (fun r => decide (0 ≤ r)) =
      (pairs l).countP (fun p => rises p.1 p.2) := by
    rw [slopes, ← hx, shape, List.map_map, List.countP_map]
    apply List.countP_congr
    intro p hp
    have lt := mem_pairs order p hp
    have gap : (0 : Rat) < (p.2.2 : Rat) - (p.1.2 : Rat) := by
      have : ((p.1.2 : Nat) : Rat) < (p.2.2 : Nat) := Rat.natCast_lt_natCast.mpr lt
      grind
    have e : p.2.1.2 / U - p.1.1.2 / U = (p.2.1.2 - p.1.1.2) / U := by
      simp only [Rat.div_def]; grind
    simp only [Function.comp, decide_eq_true_eq, rises, lt, if_true, e]
    rw [div_nonneg_iff _ _ gap, div_nonneg_iff _ _ hU]
    grind
  rw [eq]; exact main

theorem cost_neg (a : List Int) (x : List Rat) :
    cost (a.map (- ·)) (x.map (- ·)) = cost a x := by
  induction a generalizing x with
  | nil => rfl
  | cons a as ih => cases x with
    | nil => rfl
    | cons x xs =>
      simp only [List.map_cons, cost, ih, Rat.intCast_neg, absR]
      grind

theorem slopes_neg (U : Rat) (x : List Rat) :
    slopes U (x.map (- ·)) = (slopes U x).map (- ·) := by
  have shape : ∀ t : List (Rat × Nat), pairs (t.map fun i => (-i.1, i.2)) =
      (pairs t).map fun p => ((-p.1.1, p.1.2), (-p.2.1, p.2.2)) := by
    intro t
    induction t with
    | nil => rfl
    | cons x xs ih => simp [pairs, ih, Function.comp_def]
  have z : (x.map (- ·)).zipIdx = x.zipIdx.map fun i => (-i.1, i.2) := by
    apply List.ext_getElem <;> simp
  rw [slopes, slopes, z, shape, List.map_map, List.map_map]
  apply List.map_congr_left
  intro p _
  simp only [Function.comp, Rat.div_def]
  grind

theorem fifteen (U : Rat) (x : List Rat) (h : x.length = 6) :
    (slopes U x).length = 2*7+1 := by
  match x, h with
  | [_,_,_,_,_,_], _ => simp [slopes, pairs]

/-- Six years, falling. Every correction costing less than B keeps Sen's
    slope strictly negative, for every positive denominator. -/
theorem falls (a : List Int) (x : List Rat) (U : Rat) (B : Int)
    (ha : a.length = 6) (hx : x.length = 6) (hU : 0 < U)
    (ok : certify a 8 B = true) (within : cost a x < B) : middle (slopes U x) < 0 :=
  middle_neg _ 7 (fifteen U x hx) (certify_count a x U 7 B (by omega) hU ok within)

/-- Six years, rising. The checker runs on the negated values. -/
theorem climbs (a : List Int) (x : List Rat) (U : Rat) (B : Int)
    (ha : a.length = 6) (hx : x.length = 6) (hU : 0 < U)
    (ok : certify (a.map (- ·)) 8 B = true) (within : cost a x < B) :
    0 < middle (slopes U x) := by
  apply middle_pos _ 7 (fifteen U x hx)
  have c := certify_count (a.map (- ·)) (x.map (- ·)) U 7 B (by simp; omega) hU ok
    (by rw [cost_neg]; exact within)
  rw [slopes_neg, List.countP_map] at c
  refine Nat.lt_of_le_of_lt (Nat.le_of_eq ?_) c
  apply List.countP_congr
  intro r _
  simp only [Function.comp, decide_eq_true_eq]
  grind

#print axioms falls
#print axioms climbs

/-! ## Runner

   Input rows: uid, fall or rise, threshold B, six mapped values and six
   witness values. Accept a row if the claimed sign holds on the map, is
   certified for every correction costing less than B, and is broken by the
   witness, which costs exactly B. The two checks together make B exact. -/
def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "usage: Sen.lean FILE")
  let mut n := 0
  let mut good := 0
  for line in (← IO.FS.lines path) do
    let uid :: sign :: rest := line.splitOn "\t" | throw (IO.userError "Invalid row")
    let some nums := rest.mapM String.toInt? | throw (IO.userError "Expected integers")
    let B :: vals := nums | throw (IO.userError "Missing threshold")
    if vals.length != 12 then throw (IO.userError "Expected 6 + 6 values")
    let a := vals.take 6
    let w := (vals.drop 6).map fun v : Int => (v : Rat)
    n := n + 1
    let slope := fun (x : List Rat) => middle (slopes 1 x)
    let mapped := slope (a.map fun v : Int => (v : Rat))
    let exact := decide (cost a w = (B : Rat))
    let (start, sound, breaks) ← match sign with
      | "fall" => pure (decide (mapped < 0), certify a 8 B, exact && decide (0 ≤ slope w))
      | "rise" => pure (decide (0 < mapped), certify (a.map (- ·)) 8 B, exact && decide (slope w ≤ 0))
      | _ => throw (IO.userError "Expected fall or rise")
    if start && sound && breaks then good := good + 1
    else IO.println s!"REJECTED {uid} start={start} certificate={sound} witness={breaks}"
  if n == 0 then throw (IO.userError "Empty input")
  IO.println s!"{good} of {n} thresholds certified exactly"
