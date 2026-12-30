(* Three laws of the answers as they are given out: what a larger limit does, where a settlement and a well at one place are, and which watershed a well can have. *)
open Bigint
open Land_spec
open Areas_spec
open Answer_plain

(* {1 A larger limit}  With a larger [least] no watershed is added. *)

let[@def] rec stands_in (i : t) (s : t) (l : verdict list) : bool = match l with [] -> false | v :: r -> (v.reason = 0Z && s = i) || stands_in i (s + 1Z) r
let rec (count_up @ total) (l : verdict list) : {u : unit | 0Z <= how_many_remain l} = how_many_remain_def l; match l with [] -> () | _ :: r -> count_up r
let rec (stands_is @ total) (i : t) (s : t) (l : verdict list) (rest : t option list) : {u : unit | among_first (how_many_remain l) i (remaining s l rest) === stands_in i s l} =
  how_many_remain_def l; remaining_def s l rest; stands_in_def i s l; among_first_def (how_many_remain l) i (remaining s l rest); match l with [] -> () | _ :: r -> count_up r; stands_is i (s + 1Z) r rest
let (larger @ total) (a : t) (b : {b : t | a <= b}) (d : {d : t | 0Z < d}) : {u : unit | a * d <= b * d} = let _ : {u : unit | 0Z <= (b - a) * d} = () in ()
let (judged_less @ total) (source : t) (column : bool) (a : t) (b : {b : t | a <= b}) (d : {d : Area_spec.fraction option | match d with None -> true | Some f -> 0Z < f.Area_spec.d}) (v : t option) :
    {u : unit | (judged source column b d v).reason <> 0Z || (judged source column a d v).reason = 0Z} =
  judged_def source column a d v; judged_def source column b d v; whole_def v; match d with None -> () | Some f -> larger a b f.Area_spec.d
let (drawn_below @ total) (o : outline option) : {u : unit | match drawn_area o with None -> true | Some f -> 0Z < f.Area_spec.d} =
  drawn_area_def o; match o with None -> () | Some o -> fit_def (Area_spec.area Area_spec.Steps (units ()) o)
let rec (stands_less @ total) (source : t) (column : bool) (a : t) (b : {b : t | a <= b}) (l : outline option list) (s : t option list) (i : t) (k : t) :
    {u : unit | not (stands_in i k (judged_all source column b (drawn_areas l) s)) || stands_in i k (judged_all source column a (drawn_areas l) s)} =
  let d = drawn_areas l in drawn_areas_def l; judged_all_def source column a d s; judged_all_def source column b d s; stands_in_def i k (judged_all source column a d s); stands_in_def i k (judged_all source column b d s);
  match l with [] -> () | o :: l -> (match s with [] -> () | v :: s -> drawn_below o; judged_less source column a b (drawn_area o) v; stands_less source column a b l s i (k + 1Z))
let (none_added @ total) (q : sheds) (more : {m : t | q.least <= m}) (i : t) : {u : unit | not (says_remains i (areas_answer (with_least q more))) || says_remains i (areas_answer q)} =
  let p = with_least q more in with_least_def q more; areas_answer_def q; areas_answer_def p; says_remains_def i (areas_answer q); says_remains_def i (areas_answer p); let d = drawn_areas q.lands in let c = has_column d q.stored in
  let v = judged_all q.source c q.least d q.stored in let w = judged_all q.source c more d q.stored in stands_is i 1Z v (verdicts_out v); stands_is i 1Z w (verdicts_out w); stands_less q.source c q.least more q.lands q.stored i 1Z

(* {1 The areas that are handed on} *)

(* The number below the line is above 0, so an area is handed on as it is, but for one below 0. Lean says that there is none. *)
let (as_it_is @ total) (o : outline) : {u : unit | let f = Area_spec.area Area_spec.Steps 10_000_000_000_000Z o in 0Z < f.Area_spec.d && (f.Area_spec.n < 0Z || drawn_area (Some o) === Some f)} =
  units_def (); drawn_area_def (Some o); let f = Area_spec.area Area_spec.Steps 10_000_000_000_000Z o in fit_def f; Below_laws.area_above Area_spec.Steps 10_000_000_000_000Z o

(* {1 Settlements and wells} *)

open Villages_spec

let[@def] pair_of (pick : int) (r : In_places.Region_spec.region list) (p : Area_spec.corner option) : t option * t option = let f = found_of (In_places.Site_spec.feature pick r (Handed.place_of p)) in Some f.state, Some f.of_number
let rec (pair_is @ total) (pick : int) (r : In_places.Region_spec.region list) (l : Area_spec.corner option list) (rest : t option list) (i : t) :
    {u : unit | match position_at i l with None -> true | Some p -> pair_at i (found_out (all_found pick r l) rest) === Some (pair_of pick r p)} =
  position_at_def i l; all_found_def pick r l; let f = all_found pick r l in found_out_def f rest; pair_at_def i (found_out f rest);
  match l with [] -> () | p :: s -> pair_of_def pick r p; let g = found_out (all_found pick r s) rest in pair_at_def i (Some (found_of (In_places.Site_spec.feature pick r (Handed.place_of p))).of_number :: g); pair_is pick r s rest (i - 1Z)
let (one_more @ total) (v : t option) (a : t option list) : {u : unit | many (v :: a) = 1Z + many a} = many_def (v :: a)
let rec (many_found @ total) (l : found list) (rest : t option list) : {u : unit | many (found_out l rest) = 2Z * many l + many rest} =
  found_out_def l rest; many_def l; match l with [] -> () | f :: r -> let m = found_out r rest in many_found r rest; one_more (Some f.of_number) m; one_more (Some f.state) (Some f.of_number :: m)
let (last_over @ total) (n : t) (v : t option) (a : {a : t option list | n <= many a}) : {u : unit | last n (v :: a) === last n a} = last_def n (v :: a); one_more v a
let rec (last_found @ total) (n : t) (l : found list) (a : {a : t option list | n <= many a}) : {u : unit | last n (found_out l a) === last n a && n <= many (found_out l a)} =
  found_out_def l a; match l with [] -> () | f :: r -> let m = found_out r a in last_found n r a; last_over n (Some f.of_number) m; one_more (Some f.of_number) m; last_over n (Some f.state) (Some f.of_number :: m); one_more (Some f.state) (Some f.of_number :: m)
let (last_centre @ total) (n : t) (o : In_places.Form_spec.outline) (a : {a : t option list | n <= many a}) : {u : unit | last n (centre_out o a) === last n a && n <= many (centre_out o a)} =
  centre_out_def o a; match centre_out o a with x :: y :: _ -> last_over n y a; one_more y a; last_over n x (y :: a); one_more x (y :: a) | _ -> ()
let rec (last_regions @ total) (n : t) (l : In_places.Region_spec.region list) (a : {a : t option list | n <= many a}) : {u : unit | last n (regions_out l a) === last n a && n <= many (regions_out l a)} =
  regions_out_def l a; match l with [] -> () | g :: r -> last_regions n r a; let m = regions_out r a in last_centre n g.In_places.Region_spec.shape m; let c = centre_out g.In_places.Region_spec.shape m in let v = Some (of_int g.In_places.Region_spec.number) in last_over n v c; one_more v c
let[@def] looked_up (q : village) : In_places.Region_spec.region list =
  let l = Handed.lines_of q.sheds in let r = In_places.Region_spec.regions l in if q.among = 0Z then In_places.Region_spec.regions (chosen_lines (numbers_found (all_found (Handed.small q.pick) r q.homes)) l) else r
let (wells_last @ total) (q : village) : {u : unit | of_wells q (villages_answer q) === found_out (all_found (Handed.small q.pick) (looked_up q) q.wells) []} =
  villages_answer_def q; of_wells_def q (villages_answer q); looked_up_def q; let pick = Handed.small q.pick in let lines = Handed.lines_of q.sheds in let regions = In_places.Region_spec.regions lines in let homes = all_found pick regions q.homes in
  let kept = chosen_lines (numbers_found homes) lines in let chosen = In_places.Region_spec.regions kept in let g = all_found pick (looked_up q) q.wells in let w = found_out g [] in Villages_laws.as_long pick (looked_up q) q.wells;
  let none : t option list = [] in many_found g none; many_def none; let n = 2Z * many q.wells in last_def n w; last_centre n (all_lands kept) w; let c = centre_out (all_lands kept) w in last_regions n chosen c; let r = regions_out chosen c in last_over n (Some (many chosen)) r;
  one_more (Some (many chosen)) r; last_found n homes (Some (many chosen) :: r)
(* Where all watersheds are looked at, a settlement and a well at one place have one pair, with each [pick]. *)
let (one_place @ total) (q : {q : village | q.among = 1Z}) (i : t) (j : t) :
    {u : unit | match position_at i q.homes, position_at j q.wells with Some p, Some w -> not (p === w) || (let a = villages_answer q in pair_at i a === pair_at j (of_wells q a) && not (pair_at i a === None)) | _ -> true} =
  let r = looked_up q in looked_up_def q; wells_last q; villages_answer_def q; let pick = Handed.small q.pick in pair_is pick r q.wells [] j; let homes = all_found pick r q.homes in let kept = chosen_lines (numbers_found homes) (Handed.lines_of q.sheds) in
  let chosen = In_places.Region_spec.regions kept in pair_is pick r q.homes (Some (many chosen) :: regions_out chosen (centre_out (all_lands kept) (found_out (all_found pick r q.wells) []))) i

(* A number of a line that is kept is one of the chosen. *)
let rec (kept_chosen @ total) (v : int) (n : int list) (l : In_places.Form_spec.line list) : {u : unit | not (In_places.Site_plain.some_line v (chosen_lines n l)) || In_places.Region_laws.member v n} =
  chosen_lines_def n l; In_places.Site_plain.some_line_def v (chosen_lines n l); match l with [] -> () | h :: r -> line_number_def h; In_places.Shapes_plain.has_def v h; kept_chosen v n r
(* Where only the chosen are looked at, a well in state 1 has the number of a watershed that a settlement in state 1 has. *)
let (well_chosen @ total) (q : {q : village | villages_refusal q = 0Z && q.among = 0Z}) (j : t) :
    {u : unit | let a = villages_answer q in match pair_at j (of_wells q a), position_at j q.wells with
      | Some (s, n), Some _ -> not (s === Some 1Z) || (n === Some (of_int (Villages_plain.machine n)) && Villages_plain.is_chosen (Villages_plain.machine n) (many q.homes) a)
      | None, Some _ -> false
      | _ -> true} =
  let a = villages_answer q in villages_answer_def q; Villages_laws.refusal_is q; wells_last q; looked_up_def q; let pick = Handed.small q.pick in let l = Handed.lines_of q.sheds in let regions = In_places.Region_spec.regions l in
  let homes = all_found pick regions q.homes in let kept = chosen_lines (numbers_found homes) l in let chosen = In_places.Region_spec.regions kept in
  let rest = Some (many chosen) :: regions_out chosen (centre_out (all_lands kept) (found_out (all_found pick chosen q.wells) [])) in
  pair_is pick chosen q.wells [] j; Villages_laws.all_machine_is pick l q.homes; Villages_laws.as_long pick regions q.homes; Villages_laws.fine_def l; Villages_laws.kept_is homes rest l; Villages_laws.kept_fine (many homes) (found_out homes rest) l;
  match position_at j q.wells with
  | None -> ()
  | Some p ->
    let f = Handed.place_of p in pair_of_def pick chosen p; Villages_laws.given_def pick kept f; Villages_laws.given_right pick kept f; let g = Villages_laws.given pick kept f in let s = Some g.state in let n = Some g.of_number in
    Villages_plain.is_found_def pick kept f s n; let v = Villages_plain.machine n in Villages_plain.is_value_def s 3Z; Villages_plain.is_value_def s 2Z; Villages_plain.is_value_def s 1Z; Villages_plain.is_value_def n (of_int v);
    kept_chosen v (numbers_found homes) l; Villages_laws.chosen_is v homes rest
