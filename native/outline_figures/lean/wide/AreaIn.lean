import Bands

/-! `Vox.area_in` is the area of the points of the polygon that are in the wide outline. -/
noncomputable section
open Classical MeasureTheory Set
namespace Shapes
open Vox

/-! ## All bands -/

theorem bands_ok {u : ℤ} (hu : 0 < u) {P : List Edge} {l : List (List Edge)} {west east south north : ℤ} (hP : ∀ low high : ℤ, Fits P west east low high) (hl : ∀ s ∈ l, Rises s) (sn : south < north)
    (out : ∀ y : ℝ, y < south ∨ north ≤ y → width P l y = 0) : ∀ (n : ℕ) (j : ℤ), north - j * u ≤ n * u → south < j * u + u →
      AllGood (bands u P l west east south north j (j * u)) ∧
        total (bands u P l west east south north j (j * u)) = ∑ i ∈ Finset.range n, (cell .steps (j + i) : ℝ) * part_in false (edges_put P (sheet_edges (-1) l)) u (j + i) := by
  have wide : ∀ y, slice false (edges_put P (sheet_edges (-1) l)) y = width P l y := by
    intro y; unfold slice width; congr 1; ext x; simp only [mem_setOf_eq]; exact in_sheets (hP 0 0).parts hl _
  intro n
  induction n with
  | zero => intro j hj _; have : ¬ j * u < north := by simp at hj; omega
            unfold bands; simp [this, AllGood, total]
  | succ n ih =>
    intro j hj hs
    by_cases h : j * u < north
    · have e : (j + 1) * u = j * u + u := by ring
      obtain ⟨i1, i2⟩ := ih (j + 1) (by push_cast at hj; rw [e]; nlinarith) (by rw [e]; omega)
      have m1 := most_eq (j * u) south; have m2 := least_eq (j * u + u) north
      set a := most (j * u) south with ha; set b := least (j * u + u) north with hb
      have ab : a < b := by omega
      obtain ⟨s1, s2, s3⟩ := band_ok _ 60 P l west east a b le_rfl ab (hP a b) hl
      have ht : bands u P l west east south north j (j * u) =
          times (cell .steps j) (Vox.band 60 P l west east a b) :: bands u P l west east south north (j + 1) ((j + 1) * u) := by
        rw [bands.eq_1]; simp [hu, h, e, ha, hb]
      rw [ht]; constructor
      · intro f hf; rcases List.mem_cons.1 hf with rfl | hf; exacts [s1, i1 f hf]
      · have cut : ∫⁻ y in Ico ((j * u : ℤ) : ℝ) ((j * u + u : ℤ) : ℝ), slice false (edges_put P (sheet_edges (-1) l)) y = ∫⁻ y in Ico (a : ℝ) b, width P l y := by
          simp only [wide]; rw [← lintegral_indicator measurableSet_Ico, ← lintegral_indicator measurableSet_Ico]
          refine lintegral_congr fun y => ?_
          have a' : (a : ℝ) = max ((j * u : ℤ) : ℝ) south := by rw [m1]; push_cast; rfl
          have b' : (b : ℝ) = min ((j * u + u : ℤ) : ℝ) north := by rw [m2]; push_cast; rfl
          by_cases h1 : y ∈ Ico (a : ℝ) b
          · have h2 : y ∈ Ico ((j * u : ℤ) : ℝ) ((j * u + u : ℤ) : ℝ) := by rw [a', b'] at h1; exact ⟨(le_max_left _ _).trans h1.1, h1.2.trans_le (min_le_left _ _)⟩
            rw [indicator_of_mem h1, indicator_of_mem h2]
          · rw [indicator_of_notMem h1]; by_cases h2 : y ∈ Ico ((j * u : ℤ) : ℝ) ((j * u + u : ℤ) : ℝ)
            · rw [indicator_of_mem h2]; apply out; by_contra k; push Not at k
              exact h1 (by rw [a', b']; exact ⟨max_le h2.1 k.1, lt_min h2.2 k.2⟩)
            · rw [indicator_of_notMem h2]
        have hv : val (times (cell .steps j) (Vox.band 60 P l west east a b)) = cell .steps j * part_in false (edges_put P (sheet_edges (-1) l)) u j := by
          unfold part_in; rw [cut, s3, ENNReal.toReal_ofReal s2]; simp [val, times]; ring
        rw [Finset.sum_range_succ']; simp only [total, List.map_cons, List.sum_cons] at *
        rw [hv, i2, add_comm]; congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_; push_cast; rw [show j + 1 + (i : ℤ) = j + (i + 1) by ring]
        · simp
    · unfold bands; simp only [h, decide_false, Bool.and_false, Bool.false_eq_true, if_false]
      refine ⟨by simp [AllGood], ?_⟩
      rw [Finset.sum_eq_zero]; · simp [total]
      intro i _; have hi : (north : ℝ) ≤ ((j + i) * u : ℤ) := by exact_mod_cast (by nlinarith [Int.natCast_nonneg i] : north ≤ (j + i) * u)
      unfold part_in; rw [setLIntegral_congr_fun measurableSet_Ico (g := fun _ => 0) (fun y hy => by simp only [wide]; exact out y (Or.inr (hi.trans hy.1)))]; simp

theorem edges_all (Q : Edge → Prop) (hQ : ∀ (m : ℤ) (a b : Corner), 0 ≤ m → a.y < b.y → Q (upward m a b)) : ∀ (n : ℤ) (w : List (List (List Corner))), 0 ≤ n → ∀ e ∈ edges n 1 w [], Q e := by
  have h1 : ∀ m a b rest, 0 ≤ m → (∀ e ∈ rest, Q e) → ∀ e ∈ side m a b rest, Q e := by
    intro m a b rest hm h e he; unfold side at he; simp only [decide_eq_true_iff] at he
    split at he
    · rcases List.mem_cons.1 he with rfl | he; exacts [hQ _ _ _ hm (by assumption), h e he]
    · split at he
      · rcases List.mem_cons.1 he with rfl | he; exacts [hQ _ _ _ hm (by assumption), h e he]
      · exact h e he
  have h2 : ∀ m f later a rest, 0 ≤ m → (∀ e ∈ rest, Q e) → ∀ e ∈ sides m f a later rest, Q e := by
    intro m f later; induction later with
    | nil => intro a rest hm h; exact h1 m a f rest hm h
    | cons b l ih => intro a rest hm h; exact h1 m a b _ hm (ih b rest hm h)
  have h3 : ∀ m r rest, 0 ≤ m → (∀ e ∈ rest, Q e) → ∀ e ∈ ring_edges m r rest, Q e := by
    intro m r rest hm h; rcases r with _ | ⟨a, l⟩; exacts [h, h2 m a l a rest hm h]
  have h4 : ∀ m r rest, 0 ≤ m → (∀ e ∈ rest, Q e) → ∀ e ∈ part_edges m r rest, Q e := by
    intro m r rest hm h; induction r with
    | nil => exact h
    | cons a l ih => exact h3 m a _ hm ih
  intro n w; induction w generalizing n with
  | nil => intro _ e he; simp [edges] at he
  | cons a l ih => intro hn; exact h4 n a _ hn (ih (n + 1) (by omega))

theorem banded_ok {u : ℤ} (hu : 0 < u) (w : List (List (List Corner))) {l : List (List Edge)} (hl : ∀ s ∈ l, Rises s) :
    Good (banded u (edges 0 1 w []) l (shape_box w .nothing)) ∧
      val (banded u (edges 0 1 w []) l (shape_box w .nothing)) = ground (fun j => cell .steps j) {p | InShape p (inDegrees u w) ∧ Any l ((100 * (u : ℝ)) • p)} := by
  have hb := fun p => shape_box_has (p := p) (r := w)
  have hin := in_alone w
  rcases hbox : shape_box w .nothing with _ | ⟨west, east, south, north⟩ <;> simp only [hbox] at hb
  · refine ⟨zero_good, ?_⟩; simp only [banded]; rw [zero_val, ground_empty]; ext p
    simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, ← inShape_scale hu]; exact fun h => hb _ h.1
  have fits : ∀ low high : ℤ, Fits (edges 0 1 w []) west east low high := fun low high =>
    ⟨rise_pos 0 1 w [] (by simp), edges_all (fun e => 0 ≤ e.part) (fun m a b hm _ => hm) 0 w le_rfl, fun k y _ _ => closed_edges (rest := []) (fun k y => by simp [cnt]) 0 1 w k y,
      fun x y _ _ h => by have := hb _ ((hin _).1 h); exact ⟨this.1, this.2.1⟩⟩
  have scaled : ∀ p, In false (edges_put (edges 0 1 w []) (sheet_edges (-1) l)) ((100 * (u : ℝ)) • p) ↔ p ∈ {p | InShape p (inDegrees u w) ∧ Any l ((100 * (u : ℝ)) • p)} := by
    intro p; rw [in_sheets (fits 0 0).parts hl]; simp only [Both, hin, inShape_scale hu, mem_setOf_eq]
  have out : ∀ y : ℝ, y < south ∨ north ≤ y → width (edges 0 1 w []) l y = 0 := by
    intro y hy; unfold width; convert measure_empty (μ := (volume : Measure ℝ)); ext x
    simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]; intro h
    have := hb _ ((hin _).1 h.1); simp only [InBox] at this; rcases hy with hy | hy <;> linarith [this.2.2.1, this.2.2.2]
  rw [← ground_of .steps hu false _ _ scaled]
  simp only [banded, decide_eq_true_iff]
  set L := edges_put (edges 0 1 w []) (sheet_edges (-1) l) with hL
  have wide : ∀ y, slice false L y = width (edges 0 1 w []) l y := by
    intro y; unfold slice width; congr 1; ext x; simp only [mem_setOf_eq]; exact in_sheets (fits 0 0).parts hl _
  have zero : ∀ j : ℤ, (j * u + u ≤ south ∨ north ≤ j * u) → part_in false L u j = 0 := by
    intro j hj; unfold part_in
    rw [setLIntegral_congr_fun measurableSet_Ico (g := fun _ => 0) (fun y hy => ?_)]; · simp
    simp only [wide]; apply out; rcases hj with hj | hj
    · left; have : ((j * u + u : ℤ) : ℝ) ≤ south := by exact_mod_cast hj
      exact hy.2.trans_le this
    · right; have : (north : ℝ) ≤ ((j * u : ℤ) : ℝ) := by exact_mod_cast hj
      exact this.trans hy.1
  split
  swap
  · rename_i h; refine ⟨zero_good, ?_⟩
    have : ∀ j : ℤ, (cell .steps j : ℝ) * part_in false L u j = 0 := fun j => by
      have h' : (north : ℝ) ≤ south := by exact_mod_cast not_lt.1 h
      unfold part_in; simp only [wide]; simp [fun y => out y ((lt_or_ge y south).imp_right h'.trans)]
    rw [zero_val]; simp [this]
  rename_i sn
  have start : south / u * u ≤ south := Int.ediv_mul_le _ hu.ne'
  have start2 : south < south / u * u + u := by have := Int.lt_ediv_add_one_mul_self south hu; nlinarith
  set n := (north - south / u * u).toNat
  have hn : north - south / u * u ≤ n * u := by
    have : north - south / u * u ≤ n := Int.self_le_toNat _
    nlinarith [Int.natCast_nonneg n]
  obtain ⟨g1, g2⟩ := bands_ok hu fits hl sn out n (south / u) hn start2
  obtain ⟨t1, t2⟩ := sum_ok _ 24 _ le_rfl g1
  unfold in_cm2
  set S := Vox.sum 24 (bands u (edges 0 1 w []) l west east south north (south / u) (south / u * u))
  have g : Good ⟨10 * S.n, S.d * (u * u)⟩ := mul_pos t1 (mul_pos hu hu)
  obtain ⟨r1, r2⟩ := reduced_ok g
  refine ⟨r1, r2.trans ?_⟩
  have hv : val ⟨10 * S.n, S.d * (u * u)⟩ = 10 / u ^ 2 * val S := by
    have : (0 : ℝ) < S.d := by exact_mod_cast t1
    have : (0 : ℝ) < u := by exact_mod_cast hu
    unfold val; push_cast; field_simp
  rw [hv, t2, g2]; congr 1
  let f : ℕ ↪ ℤ := ⟨fun i => south / u + i, fun a b h => by simpa using h⟩
  rw [tsum_eq_sum (s := (Finset.range n).map f), Finset.sum_map]; · rfl
  intro j hj; rw [zero j, mul_zero]
  by_contra hx; push Not at hx; apply hj
  rw [Finset.mem_map]
  have h1 : south / u ≤ j := by
    by_contra h; push Not at h
    have : (j + 1) * u ≤ south / u * u := mul_le_mul_of_nonneg_right (by omega) hu.le
    nlinarith
  refine ⟨(j - south / u).toNat, Finset.mem_range.2 ?_, ?_⟩
  · have : (j - south / u) * u < north - south / u * u := by nlinarith
    have : j - south / u < n * 1 := by
      by_contra h; push Not at h; nlinarith [Int.self_le_toNat (north - south / u * u)]
    omega
  · show south / u + ((j - south / u).toNat : ℤ) = j; omega

/-! ## The parts and pieces that are near -/

theorem wings_near_ok {b : Box} : ∀ o : List (List (List Corner)), (∀ s ∈ wings_near b (wings_of o), Rises s) ∧
    ∀ p, (Any (wings_near b (wings_of o)) p → InShape p (shape o)) ∧ (InBox b p → InShape p (shape o) → Any (wings_near b (wings_of o)) p)
  | [] => by simp [wings_of, wings_near, Any, shape, InShape]
  | r :: o => by
    obtain ⟨i1, i2⟩ := wings_near_ok (b := b) o
    have head : ∀ p, InShape p (shape (r :: o)) ↔ InPart p (part r) ∨ InShape p (shape o) := by intro p; simp only [inShape_map, List.exists_mem_cons_iff]
    unfold wings_of wings_near; simp only
    split
    · rename_i c; refine ⟨i1, fun p => ⟨fun h => (head p).2 (Or.inr ((i2 p).1 h)), fun hb h => ?_⟩⟩
      rcases (head p).1 h with h | h
      · rw [apart_ok hb (part_box_has h)] at c; exact absurd c (by simp)
      · exact (i2 p).2 hb h
    · refine ⟨fun s m => ?_, fun p => ?_⟩
      · rcases List.mem_cons.1 m with rfl | m; exacts [rises_part r, i1 s m]
      · unfold Any at i2 ⊢; rw [List.exists_mem_cons_iff, part_odds, head]
        exact ⟨fun h => h.imp_right (i2 p).1, fun hb h => h.imp_right ((i2 p).2 hb)⟩

/-- The points that a sheet does not have and its piece has: they have no area. -/
def Seam (g : Piece) (p : Pt) : Prop := p.2 = g.top ∨ ∃ e ∈ g.east_side, p.1 = ex e p.2
theorem seam_null (g : Piece) : volume {p | Seam g p} = 0 := by
  have a : volume {p : Pt | p.2 = g.top} = 0 := by
    have : {p : Pt | p.2 = g.top} = univ ×ˢ {(g.top : ℝ)} := by ext p; simp
    rw [this, Measure.volume_eq_prod, Measure.prod_prod]; simp
  have b : ∀ e : Edge, volume {p : Pt | p.1 = ex e p.2} = 0 := by
    intro e
    have m : MeasurableSet {p : Pt | p.1 = ex e p.2} := measurableSet_eq_fun measurable_fst (by unfold ex; fun_prop)
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm m]
    have : ∀ y : ℝ, volume ((fun x => (x, y)) ⁻¹' {p : Pt | p.1 = ex e p.2}) = 0 := by
      intro y; have : (fun x : ℝ => (x, y)) ⁻¹' {p : Pt | p.1 = ex e p.2} = {ex e y} := by ext x; simp
      rw [this]; simp
    simp [this]
  have c : ∀ l : List Edge, volume {p : Pt | ∃ e ∈ l, p.1 = ex e p.2} = 0 := by
    intro l; induction l with
    | nil => simp
    | cons e l ih =>
      have : {p : Pt | ∃ f ∈ e :: l, p.1 = ex f p.2} = {p : Pt | p.1 = ex e p.2} ∪ {p : Pt | ∃ f ∈ l, p.1 = ex f p.2} := by ext p; simp
      rw [this]; exact measure_union_null (b e) ih
  exact measure_union_null a (c _)

theorem pieces_near_ok {m n : ℤ} (hm : 0 < m) (hn : 0 < n) {b : Box} : ∀ l : List Hem, (∀ h ∈ l, ∃ s : Corner × Corner, h = hem_of m s.1 s.2) → (∀ s ∈ pieces_near b (rim m n) l, Rises s) ∧
    ∃ N : Set Pt, volume N = 0 ∧ ∀ p, (Any (pieces_near b (rim m n) l) p → ∃ h ∈ l, Around m n (h.near_end, h.far_end) p) ∧
      (InBox b p → (∃ h ∈ l, Around m n (h.near_end, h.far_end) p) → Any (pieces_near b (rim m n) l) p ∨ p ∈ N)
  | [], _ => ⟨by simp [pieces_near], ∅, by simp, by simp [pieces_near, Any]⟩
  | h :: l, H => by
    obtain ⟨i1, N, n0, i2⟩ := pieces_near_ok hm hn l (fun h' hh => H h' (List.mem_cons_of_mem _ hh)); obtain ⟨s, rfl⟩ := H h (by simp)
    have sheet := piece_sheet hm hn s
    have rises : Rises (edges_put (piece_of (rim m n) s.1 s.2).east_side (piece_of (rim m n) s.1 s.2).west_side) := by
      obtain ⟨hs, -⟩ := rim_ok hm hn
      obtain ⟨-, srt⟩ := both_put_ok _ (moved s.1 (rim m n)) (moved s.2 (rim m n)) le_rfl
      have srt := srt (moved_sorted hs) (moved_sorted hs)
      rw [edges_put_eq]; intro e he; rcases List.mem_append.1 he with he | he
      · exact rises_way (east_ok _ srt).up e he
      · exact rises_way (west_ok _ srt).up e he
    unfold pieces_near; simp only
    split
    · rename_i c
      refine ⟨i1, N ∪ {p | Seam (piece_of (rim m n) s.1 s.2) p}, measure_union_null n0 (seam_null _), fun p => ⟨fun h => ?_, fun hb h => ?_⟩⟩
      · obtain ⟨h, m, k⟩ := (i2 p).1 h; exact ⟨h, List.mem_cons_of_mem _ m, k⟩
      · rcases List.exists_mem_cons_iff .. |>.1 h with h | h
        · rcases (sheet p).2 h with o | o
          · obtain ⟨h1, ⟨x, h2, h3⟩, q, h4, h5⟩ := (sheet p).1 o
            have k1 := around_box hm hn h1; have k2 := around_box hm hn h3; have k3 := around_box hm hn h4
            rcases hbx : (hem_of m s.1 s.2).hem_box with _ | ⟨w, e, so, no⟩
            · rw [hbx] at k1; exact k1.elim
            · rw [hbx] at k1 k2 k3; simp only [Near] at k1 k2 k3
              have : InBox (hem_of m s.1 s.2).hem_box p := by rw [hbx]; exact ⟨k1.1, h2.trans_le k2.2.1, k1.2.2.1, h5.trans_le k3.2.2.2⟩
              rw [apart_ok hb this] at c; exact absurd c (by simp)
          · exact Or.inr (Or.inr o)
        · exact ((i2 p).2 hb h).imp_right Or.inl
    · refine ⟨fun s' m => ?_, N ∪ {p | Seam (piece_of (rim m n) s.1 s.2) p}, measure_union_null n0 (seam_null _), fun p => ?_⟩
      · rcases List.mem_cons.1 m with rfl | m; exacts [rises, i1 s' m]
      · unfold Any at i2 ⊢; simp only [List.exists_mem_cons_iff]
        refine ⟨fun h => h.imp (fun o => ((sheet p).1 o).1) (i2 p).1, fun hb h => ?_⟩
        rcases h with h | h
        · rcases (sheet p).2 h with o | o; exacts [Or.inl (Or.inl o), Or.inr (Or.inr o)]
        · rcases (i2 p).2 hb h with o | o; exacts [Or.inl (Or.inr o), Or.inr (Or.inl o)]

/-! ## The area -/

theorem at_most_val {a b : Fraction} (ha : Good a) (hb : Good b) : at_most a b = true ↔ val a ≤ val b := by
  have ha' : (0 : ℝ) < a.d := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b.d := by exact_mod_cast hb
  unfold at_most val; rw [decide_eq_true_iff, div_le_div_iff₀ ha' hb']; exact_mod_cast Iff.rfl
theorem ground_ae (K : ℤ → ℝ) {S T N : Set Pt} (hN : volume N = 0) (h1 : S ⊆ T) (h2 : T ⊆ S ∪ N) : ground K S = ground K T := by
  unfold ground; refine tsum_congr fun j => ?_
  have : volume (S ∩ band j) = volume (T ∩ band j) := by
    refine le_antisymm (measure_mono (inter_subset_inter_left _ h1)) ?_
    calc volume (T ∩ band j) ≤ volume ((S ∩ band j) ∪ N) := measure_mono fun p hp => (h2 hp.1).imp (fun h => ⟨h, hp.2⟩) id
      _ ≤ volume (S ∩ band j) + volume N := measure_union_le _ _
      _ = volume (S ∩ band j) := by rw [hN, add_zero]
  rw [this]

/-- **The area inside.** -/
theorem area_in_ok (m n : ℤ) {u : ℤ} (o : List (List (List Corner))) {w : List (List (List Corner))} (hn : 0 < n) (hu : 0 < u) (hw : Between u w) :
    Good (area_in (region_of m n o) u w) ∧ 0 ≤ val (area_in (region_of m n o) u w) ∧
      val (area_in (region_of m n o) u w) = ground (fun j => cell .steps j) {p | InShape p (inDegrees u w) ∧ (100 * (u : ℝ)) • p ∈ Asked.Wide m n o} := by
  set T := {p | InShape p (inDegrees u w) ∧ (100 * (u : ℝ)) • p ∈ Asked.Wide m n o} with hT
  have hr : (100 * (u : ℝ)) ≠ 0 := by have : (0 : ℝ) < u := by exact_mod_cast hu
                                      positivity
  have tame : Tame (fun j => cell .steps j) T := (points_tame .steps hu hw).mono fun p hp => hp.1
  suffices H : Good (area_in (region_of m n o) u w) ∧ val (area_in (region_of m n o) u w) = ground (fun j => cell .steps j) T from
    ⟨H.1, H.2 ▸ ground_nonneg tame, H.2⟩
  haveI : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by rw [Measure.volume_eq_prod]; infer_instance
  have box : ∀ p, InShape p (inDegrees u w) → InBox (shape_box w .nothing) ((100 * (u : ℝ)) • p) := fun p hp => shape_box_has ((inShape_scale hu p w).2 hp)
  unfold area_in; simp only [region_of]
  obtain ⟨w1, w2⟩ := wings_near_ok (b := shape_box w .nothing) o
  obtain ⟨f1, f2⟩ := banded_ok hu w w1
  -- When no piece is near, the points are those in the outline, but for a set with no area.
  have plain : ∀ N : Set Pt, volume N = 0 → (∀ p, InShape p (inDegrees u w) → (100 * (u : ℝ)) • p ∈ Asked.Wide m n o → InShape ((100 * (u : ℝ)) • p) (shape o) ∨ (100 * (u : ℝ)) • p ∈ N) →
      ground (fun j => cell .steps j) {p | InShape p (inDegrees u w) ∧ Any (wings_near (shape_box w .nothing) (wings_of o)) ((100 * (u : ℝ)) • p)} = ground (fun j => cell .steps j) T := by
    intro N n0 h
    refine ground_ae _ (N := (fun p : Pt => (100 * (u : ℝ)) • p) ⁻¹' N) (by rw [Measure.addHaar_preimage_smul _ hr, n0, mul_zero]) ?_ ?_
    · rintro p ⟨h1, h2⟩; exact ⟨h1, Or.inl ((w2 _).1 h2)⟩
    · rintro p ⟨h1, h2⟩; exact (h p h1 h2).imp (fun h => ⟨h1, (w2 _).2 (box p h1) h⟩) id
  by_cases hm : 0 < m
  swap
  · simp only [hm, decide_false, Bool.false_eq_true, if_false, pieces_near]
    exact ⟨f1, f2.trans (plain ∅ (by simp) fun p _ h => h.elim Or.inl fun h => absurd h.1 hm)⟩
  simp only [hm, decide_true, if_true]
  obtain ⟨p1, N, n0, p2⟩ := pieces_near_ok hm hn (b := shape_box w .nothing) (all_hems m o) (fun h hh => by obtain ⟨s, -, e⟩ := (all_hems_mem m h o).1 hh; exact ⟨s, e⟩)
  have wide : ∀ p, p ∈ Asked.Wide m n o ↔ InShape p (shape o) ∨ ∃ h ∈ all_hems m o, Around m n (h.near_end, h.far_end) p := by
    intro p; refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨-, s, hs, h⟩; exact ⟨_, (all_hems_mem m _ o).2 ⟨s, hs, rfl⟩, h⟩
    · rintro ⟨h, hh, k⟩; obtain ⟨s, hs, rfl⟩ := (all_hems_mem m h o).1 hh; exact ⟨hm, s, hs, k⟩
  rcases hp : pieces_near (shape_box w .nothing) (rim m n) (all_hems m o) with _ | ⟨h, more⟩
  · simp only; rw [hp] at p2
    refine ⟨f1, f2.trans (plain N n0 fun p h1 h2 => ?_)⟩
    rcases (wide _).1 h2 with h | h
    · exact Or.inl h
    · rcases (p2 _).2 (box p h1) h with ⟨s, m, -⟩ | h; exacts [absurd m (by simp), Or.inr h]
  · simp only; rw [← hp]
    obtain ⟨a1, a2⟩ := area_ok .steps hu w
    by_cases c : at_most (Vox.area .steps u w) (banded u (edges 0 1 w []) (wings_near (shape_box w .nothing) (wings_of o)) (shape_box w .nothing)) = true
    · simp only [c, if_true]; rw [at_most_val a1 f1, a2, f2] at c
      refine ⟨f1, f2.trans (le_antisymm (ground_mono tame ?_) ((ground_mono (points_tame .steps hu hw) fun p hp => hp.1).trans c))⟩
      rintro p ⟨h1, h2⟩; exact ⟨h1, Or.inl ((w2 _).1 h2)⟩
    · rw [Bool.not_eq_true] at c; simp only [c, Bool.false_eq_true, if_false]
      have any : ∀ p, Any (sheets_put (wings_near (shape_box w .nothing) (wings_of o)) (pieces_near (shape_box w .nothing) (rim m n) (all_hems m o))) p ↔
          Any (wings_near (shape_box w .nothing) (wings_of o)) p ∨ Any (pieces_near (shape_box w .nothing) (rim m n) (all_hems m o)) p := by
        intro p; rw [sheets_put_eq]; unfold Any; simp only [List.mem_append, or_and_right, exists_or]
      obtain ⟨g1, g2⟩ := banded_ok hu w (l := sheets_put (wings_near (shape_box w .nothing) (wings_of o)) (pieces_near (shape_box w .nothing) (rim m n) (all_hems m o))) (by
        intro s m; rw [sheets_put_eq] at m; rcases List.mem_append.1 m with m | m; exacts [w1 s m, p1 s m])
      refine ⟨g1, g2.trans ?_⟩
      refine ground_ae _ (N := (fun p : Pt => (100 * (u : ℝ)) • p) ⁻¹' N) (by rw [Measure.addHaar_preimage_smul _ hr, n0, mul_zero]) ?_ ?_
      · rintro p ⟨h1, h2⟩; refine ⟨h1, (wide _).2 ?_⟩; exact ((any _).1 h2).imp (w2 _).1 (p2 _).1
      · rintro p ⟨h1, h2⟩
        rcases (wide _).1 h2 with h | h
        · exact Or.inl ⟨h1, (any _).2 (Or.inl ((w2 _).2 (box p h1) h))⟩
        · exact ((p2 _).2 (box p h1) h).imp (fun h => ⟨h1, (any _).2 (Or.inr h)⟩) id

end Shapes
