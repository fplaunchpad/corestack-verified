import Places
import Strips

/-! A place: the parts of the outline and the pieces of its edges, one after the other. -/
noncomputable section
open Classical
namespace Shapes
open Vox

/-! ## A part of the outline -/

theorem part_edges_all (P : Edge → Prop) (h : ∀ a b : Corner, a.y < b.y → P (upward 0 a b)) : ∀ (r : List (List Corner)) (rest : List Edge), (∀ e ∈ rest, P e) → ∀ e ∈ part_edges 0 r rest, P e := by
  have h1 : ∀ a b rest, (∀ e ∈ rest, P e) → ∀ e ∈ side 0 a b rest, P e := by
    intro a b rest h' e he; unfold side at he; simp only [decide_eq_true_iff] at he
    split at he
    · rename_i h1; rcases List.mem_cons.1 he with rfl | he; exacts [h _ _ h1, h' e he]
    · split at he
      · rename_i h1; rcases List.mem_cons.1 he with rfl | he; exacts [h _ _ h1, h' e he]
      · exact h' e he
  have h2 : ∀ f later a rest, (∀ e ∈ rest, P e) → ∀ e ∈ sides 0 f a later rest, P e := by
    intro f later; induction later with
    | nil => intro a rest h; exact h1 a f rest h
    | cons b l ih => intro a rest h; exact h1 a b _ (ih b rest h)
  intro r; induction r with
  | nil => intro rest h; exact h
  | cons a l ih => intro rest h; rcases a with _ | ⟨a, r⟩; exacts [ih rest h, h2 a r a _ (ih rest h)]

/-- The points of a sheet: an odd number of its edges is to their east. -/
def Odds (l : List Edge) (p : Pt) : Prop := Odd (l.countP fun e => Hit p e)

theorem part_odds (r : List (List Corner)) (p : Pt) : Odds (part_edges 0 r []) p ↔ InPart p (part r) := by
  have zero : ∀ e ∈ part_edges 0 r [], e.part = 0 := part_edges_all (fun e => e.part = 0) (fun a b _ => rfl) r [] (by simp)
  have c := cnt_part (same_hit p) 0 0 [] r
  have : cnt (Hit p) 0 (part_edges 0 r []) = (part_edges 0 r []).countP fun e => Hit p e :=
    List.countP_congr fun e he => by simp [zero e he]
  unfold Odds; rw [← this, c, inPart_iff]; simp [cnt]
theorem part_rise (r : List (List Corner)) : ∀ e ∈ part_edges 0 r [], 0 < e.rise := part_edges_all (fun e => 0 < e.rise) (fun a b h => by simp only [upward]; omega) r [] (by simp)

theorem hits_ok {e : Edge} (he : 0 < e.rise) (x y : ℤ) {d : ℤ} (hd : 0 < d) : hits e x y d = true ↔ Hit ((x : ℝ) / d, (y : ℝ) / d) e := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have he' : (0 : ℝ) < e.rise := by exact_mod_cast he
  unfold hits Hit Act ex; simp only [Bool.and_eq_true, decide_eq_true_iff]
  have a : e.low * d ≤ y ↔ (e.low : ℝ) ≤ (y : ℝ) / d := by rw [le_div_iff₀ hd']; exact_mod_cast Iff.rfl
  have b : y < e.high * d ↔ (y : ℝ) / d < e.high := by rw [div_lt_iff₀ hd']; exact_mod_cast Iff.rfl
  have c : x * e.rise < e.cut * d + y * e.lean ↔ (x : ℝ) / d < ((e.cut : ℝ) + (y : ℝ) / d * e.lean) / e.rise := by
    rw [lt_div_iff₀ he', show (x : ℝ) / d * e.rise = x * e.rise / d by ring, show (e.cut : ℝ) + (y : ℝ) / d * e.lean = (e.cut * d + y * e.lean) / d by field_simp,
      div_lt_div_iff_of_pos_right hd']; exact_mod_cast Iff.rfl
  rw [a, b, c, and_assoc]
theorem odd_hits_ok (x y : ℤ) {d : ℤ} (hd : 0 < d) : ∀ l : List Edge, (∀ e ∈ l, 0 < e.rise) → (odd_hits l x y d = true ↔ Odds l ((x : ℝ) / d, (y : ℝ) / d))
  | [], _ => by simp [odd_hits, Odds]
  | e :: l, h => by
    have ih := odd_hits_ok x y hd l (fun e he => h e (List.mem_cons_of_mem _ he)); have one := hits_ok (h e (by simp)) x y hd
    unfold odd_hits Odds; unfold Odds at ih; rw [List.countP_cons]
    by_cases k : Hit ((x : ℝ) / d, (y : ℝ) / d) e
    · rw [if_pos (one.2 k)]; simp only [k, decide_true, if_true, Nat.odd_add_one]; rw [← ih]; unfold no; cases odd_hits l x y d <;> simp
    · have : hits e x y d = false := by rw [← Bool.not_eq_true, one]; exact k
      rw [this]; simp only [Bool.false_eq_true, if_false, k, decide_false, add_zero]; exact ih

/-- A point is in a box with all its border. -/
def Near (b : Box) (p : Pt) : Prop :=
  match b with
  | .nothing => False
  | .box w e s n => (w : ℝ) ≤ p.1 ∧ p.1 ≤ e ∧ (s : ℝ) ≤ p.2 ∧ p.2 ≤ n
theorem InBox.close {b : Box} {p : Pt} (h : InBox b p) : Near b p := by
  cases b with
  | nothing => exact h
  | box w e s n => exact ⟨h.1, h.2.1.le, h.2.2.1, h.2.2.2.le⟩
theorem touches_ok {a b : Box} {p : Pt} (ha : Near a p) (hb : Near b p) : touches a b = true := by
  cases a with
  | nothing => exact ha.elim
  | box w e s n =>
    cases b with
    | nothing => exact hb.elim
    | box w2 e2 s2 n2 =>
      obtain ⟨a1, a2, a3, a4⟩ := ha; obtain ⟨b1, b2, b3, b4⟩ := hb
      simp only [touches, Bool.and_eq_true, decide_eq_true_iff]
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact_mod_cast b1.trans a2
      · exact_mod_cast a1.trans b2
      · exact_mod_cast b3.trans a4
      · exact_mod_cast a3.trans b4
theorem near_corner (c : Corner) : Near (.box c.x c.x c.y c.y) (cast c) := ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩

theorem in_wing_ok (c : Corner) : ∀ o : List (List (List Corner)), in_wing (wings_of o) c = true ↔ InShape (cast c) (shape o)
  | [] => by simp [wings_of, in_wing, InShape, shape]
  | r :: o => by
    have ih := in_wing_ok c o
    rw [inShape_map] at ih ⊢
    unfold wings_of in_wing; simp only [Bool.or_eq_true, Bool.and_eq_true, ih, List.exists_mem_cons_iff]
    have h := odd_hits_ok c.x c.y one_pos (part_edges 0 r []) (part_rise r)
    have e : (((c.x : ℤ) : ℝ) / ((1 : ℤ) : ℝ), ((c.y : ℤ) : ℝ) / ((1 : ℤ) : ℝ)) = cast c := by simp [cast]
    rw [e, part_odds] at h; rw [h]
    refine or_congr_left ⟨fun h => h.2, fun h => ⟨touches_ok (part_box_has h).close (near_corner c), h⟩⟩

/-! ## The pieces -/

theorem all_hems_mem (m : ℤ) (h : Hem) : ∀ o : List (List (List Corner)), h ∈ all_hems m o ↔ ∃ s, Asked.IsEdge s o ∧ h = hem_of m s.1 s.2 := by
  have a : ∀ (f : Corner) (later : List Corner) (a : Corner) (rest : List Hem), ring_hems m f a later rest = ((a :: later).zip (later ++ [f])).map (fun s => hem_of m s.1 s.2) ++ rest := by
    intro f later; induction later with
    | nil => intro a rest; simp [ring_hems]
    | cons b l ih => intro a rest; simp [ring_hems, ih b rest]
  have b : ∀ (r : List (List Corner)) (rest : List Hem), h ∈ part_hems m r rest ↔ (∃ q ∈ r, ∃ s ∈ pairs q, h = hem_of m s.1 s.2) ∨ h ∈ rest := by
    intro r rest; induction r with
    | nil => simp [part_hems]
    | cons q r ih =>
      rcases q with _ | ⟨d, q⟩
      · unfold part_hems; simp only [ih, List.exists_mem_cons_iff, pairs]; simp
      · unfold part_hems; simp only [a, List.mem_append, ih, List.exists_mem_cons_iff, List.mem_map, pairs, List.tail_cons, List.take_succ_cons, List.take_zero, or_assoc]
        refine or_congr_left ?_; simp only [eq_comm]
  intro o; induction o with
  | nil => simp [all_hems, Asked.IsEdge]
  | cons r o ih =>
    unfold all_hems; rw [b, ih]; simp only [Asked.IsEdge, List.exists_mem_cons_iff]
    constructor
    · rintro (⟨q, hq, s, hs, e⟩ | ⟨s, hs, e⟩)
      · exact ⟨s, Or.inl ⟨q, hq, hs⟩, e⟩
      · exact ⟨s, Or.inr hs, e⟩
    · rintro ⟨s, ⟨q, hq, hs⟩ | hs, e⟩
      · exact Or.inl ⟨q, hq, s, hs, e⟩
      · exact Or.inr ⟨s, hs, e⟩

theorem off_cast (e : Edge) (p : Corner) : ((west_of e p p).start : ℝ) = off e (cast p) := by simp only [west_of, off, cast]; push_cast; ring
theorem all_granted_iff : ∀ l : List Wish, all_granted l = true ↔ ∀ w ∈ l, 0 ≤ w.start
  | [] => by simp [all_granted]
  | w :: l => by simp [all_granted, all_granted_iff l]
theorem east_wishes_eq (p q : Corner) (rest : List Wish) : ∀ l : List Edge, east_wishes l p q rest = l.map (fun e => west_of e p q) ++ rest
  | [] => rfl
  | e :: l => by simp [east_wishes, east_wishes_eq p q rest l]
theorem west_wishes_eq (p q : Corner) (rest : List Wish) : ∀ l : List Edge, west_wishes l p q rest = l.map (fun e => east_of e p q) ++ rest
  | [] => rfl
  | e :: l => by simp [west_wishes, west_wishes_eq p q rest l]
theorem in_piece_ok (g : Piece) (c : Corner) : in_piece g c = true ↔ Within g (cast c) := by
  unfold in_piece wishes Within; rw [all_granted_iff]
  simp only [east_wishes_eq, west_wishes_eq, List.append_nil, List.mem_cons, List.mem_append, List.mem_map, forall_eq_or_imp, or_imp, forall_and, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  have a : ∀ e : Edge, 0 ≤ (west_of e c c).start ↔ 0 ≤ off e (cast c) := fun e => by rw [← off_cast]; exact_mod_cast Iff.rfl
  have b : ∀ e : Edge, 0 ≤ (east_of e c c).start ↔ off e (cast c) ≤ 0 := fun e => by
    rw [← off_cast]; simp only [east_of]; constructor <;> intro h
    · have : (west_of e c c).start ≤ 0 := by omega
      exact_mod_cast this
    · have : (west_of e c c).start ≤ 0 := by exact_mod_cast h
      omega
  simp only [a, b, cast, sub_nonneg, Int.cast_le, forall_eq]

/-- The piece of an edge in the words of the rule. -/
def Around (m n : ℤ) (s : Corner × Corner) (p : Pt) : Prop := ∃ q ∈ segment ℝ (cast s.1) (cast s.2), p - q ∈ Asked.Margin m n
theorem around_iff {m n : ℤ} (hm : 0 < m) (hn : 0 < n) (s : Corner × Corner) (p : Pt) :
    (Within (piece_of (rim m n) s.1 s.2) p ↔ Around m n s p) ∧ (piece_of (rim m n) s.1 s.2).bottom < (piece_of (rim m n) s.1 s.2).top := by
  obtain ⟨h1, h2, -, c, hc, d, hd, cd⟩ := rim_ok hm hn
  have := piece_ok h1 hc hd cd s.1 s.2 p; rw [h2] at this; exact this

theorem margin_box {m n : ℤ} (hm : 0 < m) (hn : 0 < n) {p : Pt} (h : p ∈ Asked.Margin m n) : -(m : ℝ) ≤ p.1 ∧ p.1 ≤ m ∧ -(m : ℝ) ≤ p.2 ∧ p.2 ≤ m := by
  rw [margin_eq hn] at h
  have convex : Convex ℝ {p : Pt | -(m : ℝ) ≤ p.1 ∧ p.1 ≤ m ∧ -(m : ℝ) ≤ p.2 ∧ p.2 ≤ m} := by
    have : {p : Pt | -(m : ℝ) ≤ p.1 ∧ p.1 ≤ m ∧ -(m : ℝ) ≤ p.2 ∧ p.2 ≤ m} = Set.Icc (-(m : ℝ)) m ×ˢ Set.Icc (-(m : ℝ)) m := by ext; simp only [Set.mem_setOf_eq, Set.mem_prod, Set.mem_Icc, and_assoc]
    rw [this]; exact (convex_Icc _ _).prod (convex_Icc _ _)
  refine hull_least convex (fun c hc => ?_) h
  rw [arc_mem _ _ 0 le_rfl] at hc; obtain ⟨j, h0, h1, hc⟩ := hc
  obtain ⟨a, b, c', d⟩ := arc_within hm.le h0 h1
  have all : -m ≤ c.x ∧ c.x ≤ m ∧ -m ≤ c.y ∧ c.y ≤ m := by rcases hc with rfl | rfl | rfl | rfl <;> (try simp only [turned]) <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  simp only [Set.mem_setOf_eq, cast]; exact_mod_cast all
theorem around_box {m n : ℤ} (hm : 0 < m) (hn : 0 < n) {s : Corner × Corner} {p : Pt} (h : Around m n s p) : Near (hem_of m s.1 s.2).hem_box p := by
  obtain ⟨q, hq, h⟩ := h; obtain ⟨a, b, c, d⟩ := margin_box hm hn h
  have convex : Convex ℝ (Set.Icc (min (s.1.x : ℝ) s.2.x) (max (s.1.x : ℝ) s.2.x) ×ˢ Set.Icc (min (s.1.y : ℝ) s.2.y) (max (s.1.y : ℝ) s.2.y)) := (convex_Icc _ _).prod (convex_Icc _ _)
  have := convex.segment_subset (x := cast s.1) (y := cast s.2) (by simp [cast]) (by simp [cast]) hq
  simp only [Set.mem_prod, Set.mem_Icc] at this; obtain ⟨⟨e, f⟩, g, k⟩ := this
  simp only [Prod.fst_sub, Prod.snd_sub] at a b c d
  simp only [hem_of, Near, least_eq, most_eq]; push_cast
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem in_hem_ok {m n : ℤ} (hm : 0 < m) (hn : 0 < n) (c : Corner) : ∀ l : List Hem, (∀ h ∈ l, ∃ s : Corner × Corner, h = hem_of m s.1 s.2) →
    (in_hem (rim m n) l c = true ↔ ∃ h ∈ l, Around m n (h.near_end, h.far_end) (cast c))
  | [], _ => by simp [in_hem]
  | h :: l, H => by
    have ih := in_hem_ok hm hn c l (fun h' hh => H h' (List.mem_cons_of_mem _ hh)); obtain ⟨s, rfl⟩ := H h (by simp)
    unfold in_hem; simp only [Bool.or_eq_true, Bool.and_eq_true, ih, List.exists_mem_cons_iff, in_piece_ok]
    refine or_congr_left ?_
    have a := (around_iff hm hn s (cast c)).1
    simp only [hem_of] at a ⊢; rw [a]
    exact ⟨fun h => h.2, fun h => ⟨touches_ok (around_box hm hn h) (near_corner c), h⟩⟩

/-- **A place.** -/
theorem place_ok (m n : ℤ) (o : List (List (List Corner))) (c : Corner) (hn : 0 < n) : place_in (region_of m n o) c = true ↔ cast c ∈ Asked.Wide m n o := by
  unfold place_in region_of Asked.Wide; simp only [Bool.or_eq_true, in_wing_ok, Set.mem_setOf_eq, decide_eq_true_iff]
  refine or_congr_right ?_
  by_cases hm : 0 < m
  · simp only [hm, if_true, true_and]
    rw [in_hem_ok hm hn c _ (fun h hh => by obtain ⟨s, -, e⟩ := (all_hems_mem m h o).1 hh; exact ⟨s, e⟩)]
    constructor
    · rintro ⟨h, hh, ha⟩; obtain ⟨s, hs, rfl⟩ := (all_hems_mem m h o).1 hh; exact ⟨s, hs, ha⟩
    · rintro ⟨s, hs, ha⟩; exact ⟨_, (all_hems_mem m _ o).2 ⟨s, hs, rfl⟩, ha⟩
  · simp [hm, in_hem]

theorem wide_mono (m k n : ℤ) (o : List (List (List Corner))) (hn : 0 < n) (h : m ≤ k) : Asked.Wide m n o ⊆ Asked.Wide k n o := by
  rintro p (hp | ⟨hm, s, hs, q, hq, hd⟩)
  · exact Or.inl hp
  · exact Or.inr ⟨by omega, s, hs, q, hq, margin_mono hm hn h hd⟩
theorem wide_whole (m n : ℤ) (o : List (List (List Corner))) (s : Corner × Corner) (q : Pt) (hn : 0 < n) (hm : 0 < m) (hs : Asked.IsEdge s o) (hq : q ∈ segment ℝ (cast s.1) (cast s.2)) :
    q + ((m : ℝ), (0 : ℝ)) ∈ Asked.Wide m n o ∧ q + ((0 : ℝ), (m : ℝ)) ∈ Asked.Wide m n o ∧ q - ((m : ℝ), (0 : ℝ)) ∈ Asked.Wide m n o ∧ q - ((0 : ℝ), (m : ℝ)) ∈ Asked.Wide m n o := by
  obtain ⟨a1, a2, a3, a4⟩ := axes (m := m) hn
  have use : ∀ (c : Corner) (p : Pt), c ∈ arc_corners m n 0 → p - q = cast c → p ∈ Asked.Wide m n o := fun c p hc e =>
    Or.inr ⟨hm, s, hs, q, hq, by rw [margin_eq hn, e]; exact hull_mem hc⟩
  exact ⟨use _ _ a1 (by simp [cast]), use _ _ a2 (by simp [cast]), use _ _ a3 (by ext <;> simp [cast]), use _ _ a4 (by ext <;> simp [cast])⟩

end Shapes
