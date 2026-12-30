import AreaIn

/-! The proofs of the statements in Asked.lean, under the same names. -/

theorem Results.place_right : Asked.place_right := fun m n o c hn => Shapes.place_ok m n o c hn
theorem Results.line_right : Asked.line_right := fun m n o l hn => Shapes.line_ok m n o l hn
theorem Results.area_right : Asked.area_right := fun m n u o w hn hu hw => Shapes.area_in_ok m n o hn hu hw
theorem Results.larger_margin : Asked.larger_margin := fun m k n o hn h => Shapes.wide_mono m k n o hn h
theorem Results.whole_margin : Asked.whole_margin := fun m n o s q hn hm hs hq => Shapes.wide_whole m n o s q hn hm hs hq
theorem Results.no_margin : Asked.no_margin := fun m n o h => by
  ext p; exact or_iff_left fun k => absurd k.1 (not_lt.2 h)
theorem Results.no_margin_area : Asked.no_margin_area := fun m n u o w h hn hu hw => by
  rw [(Shapes.area_in_ok m n o hn hu hw).2.2, (Shapes.shared_ok .steps hu w o).2, no_margin m n o h]; congr 1
  ext p; exact and_congr_right fun _ => Shapes.inShape_scale hu p o
theorem Results.larger_margin_area : Asked.larger_margin_area := fun m k n u o w h hn hu hw => by
  have T := Shapes.points_tame .steps hu hw
  rw [(Shapes.area_in_ok m n o hn hu hw).2.2, (Shapes.area_in_ok k n o hn hu hw).2.2, (Shapes.area_ok .steps hu w).2]
  exact ⟨Shapes.ground_mono (T.mono fun p hp => hp.1) fun p hp => ⟨hp.1, Shapes.wide_mono m k n o hn h hp.2⟩, Shapes.ground_mono T fun p hp => hp.1⟩
