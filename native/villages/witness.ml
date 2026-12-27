(* An input with a line in each table that is accepted, so the laws about accepted inputs are
   about something. A watershed and a village of 10 m² share 5 m². *)
open Tables
open Status_meaning

let (one_line @ total) : ('a : immutable_data). (ok : (int -> 'a -> bool)) @ total stateless -> (a : {a : 'a iarray | Iarray.length a = 1}) @ immutable total ->
    (first : {u : unit | match Vox_iarray.at a 0 with Some x -> ok 0 x | None -> false}) -> {u : unit | Fill.every ok a 0 1} =
  fun ok a _ -> Fill.every_def ok a 0 1; Fill.every_def ok a 1 1

let (one_pair @ total) (l : {l : pair iarray | Iarray.length l = 1}) (ones : {n : int | 1 <= n}) (twos : {n : int | 1 <= n})
    (first : {u : unit | match Vox_iarray.at l 0 with Some p -> p.one = 1 && p.two = 1 | None -> false}) : {u : unit | plain_pairs l ones twos} =
  plain_pairs_def l ones twos; Vox_iarray.at_get l 0; Vox_iarray.at_outside l (-1); plain_pair_def l ones twos 0 (Iarray.Refined.get l 0);
  one_line (((plain_pair l) ones) twos) l ()

let (accepted_input @ total) (_ : unit) :
    {t : tables | status t = 0 && Iarray.length t.villages = 1 && Iarray.length t.rows = 1 && Iarray.length t.overlaps = 1 && Iarray.length t.works = 1
      && Iarray.length t.work_villages = 1 && Iarray.length t.bodies = 1 && Iarray.length t.points = 1 && Iarray.length t.near = 1} =
  let pairs = [: { one = 1; two = 1 } :] in
  let a = { slack = 0; parts = 1; carry = 0; first_year = 2020; last_year = 2020; unknown = 0; shared = 0; have = 1; least = 1; unit = 1; noarea = 0; keep = 0 } in
  let t = {
    a; watersheds = [: 10 :]; villages = [: 10 :];
    rows = [: { r_village = 1; r_people = 4; r_literate = 3; r_sc = 1; r_st = 1 } :];
    overlaps = [: { o_watershed = 1; o_village = 1; o_area = 5 } :];
    works = [: { w_watershed = 1; w_year = 2020; w_category = 1 } :]; work_villages = pairs;
    bodies = [: 10 :]; body_watersheds = pairs; body_villages = pairs;
    points = [: { spread = 9; capacity = -1; depth = -1 } :]; near = pairs } in
  ghost_ (
    let r = Iarray.Refined.get t.rows 0 in let o = Iarray.Refined.get t.overlaps 0 in
    Vox_iarray.at_get t.watersheds 0; Vox_iarray.at_get t.villages 0; Vox_iarray.at_get t.rows 0; Vox_iarray.at_get t.overlaps 0;
    Vox_iarray.at_get t.works 0; Vox_iarray.at_get t.bodies 0; Vox_iarray.at_get t.points 0; Vox_iarray.at_get pairs 0; Vox_iarray.at_outside t.overlaps (-1);
    plain_args_def a; plain_area_def 1_000_000_000 0 10; plain_area_def 10_000_000_000 0 10;
    known_up_to_def 10_000_000 4; known_up_to_def 10_000_000 3; known_up_to_def 10_000_000 1; plain_row_def 1 0 r;
    Again.from_def ((People_meaning.missing_in 1) 0) t.rows 0; Again.from_def ((People_meaning.missing_in 1) 0) t.rows 1;
    Again.from_def ((People_meaning.part_in 1) 0) t.rows 0; Again.from_def ((People_meaning.part_in 1) 0) t.rows 1;
    People_meaning.missing_in_def 1 0 0 r; People_meaning.part_in_def 1 0 0 r; People_meaning.in_row_def 0 r;
    plain_people_def t 0 10; plain_overlap_def t 0 o;
    Again.from_def (People_meaning.area_of_village 1) t.overlaps 0; Again.from_def (People_meaning.area_of_village 1) t.overlaps 1;
    People_meaning.area_of_village_def 1 0 o; plain_sum_def t 0 10; plain_work_def 1 0 (Iarray.Refined.get t.works 0);
    known_up_to_def 10_000_000_000 9; known_up_to_def 1_000_000_000 (-1); known_up_to_def 1_000_000 (-1); plain_point_def 0 (Iarray.Refined.get t.points 0);
    one_line (plain_area 1_000_000_000) t.watersheds (); one_line (plain_area 1_000_000_000) t.villages (); one_line (plain_area 10_000_000_000) t.bodies ();
    one_line (plain_row 1) t.rows (); one_line (plain_people t) t.villages (); one_line (plain_overlap t) t.overlaps (); one_line (plain_sum t) t.villages ();
    one_line (plain_work 1) t.works (); one_line plain_point t.points (); one_pair pairs 1 1 ();
    passes_def t 1; passes_def t 2; passes_def t 3; passes_def t 4; passes_def t 5; passes_def t 6; passes_def t 7; passes_def t 8;
    status_is t);
  t
