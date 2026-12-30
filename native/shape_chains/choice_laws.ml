(* Which of several watersheds a position gets, for a reader who has only the list. [w] is the number of any line of the list. *)
open Land_spec
open Villages_plain
open In_places

(* No number above [low] can be given, or none of them has to be given before [v]: here for one number. *)
let rec (none_for @ total) (pick : int) (f : Form_spec.place) (l : Form_spec.line list) (low : int) (w : {w : int | low < w && Region_spec.has_number w l}) : {u : unit | not (Site_plain.no_one pick f l low) || not (Site_plain.can pick f l w)} =
  Site_plain.no_one_def pick f l low; Shapes_plain.fewer low l; Plain_regions.after_told low l w; match Shapes_plain.after low l with None -> () | Some m -> Shapes_plain.fewer m l; if m < w then none_for pick f l m w else ()
[@@decreases Shapes_plain.lines_after low l]
let rec (best_for @ total) (pick : int) (f : Form_spec.place) (l : Form_spec.line list) (v : int) (low : int) (w : {w : int | low < w && Region_spec.has_number w l}) :
    {u : unit | not (Site_plain.no_better pick f l v low) || w = v || not (Site_plain.can pick f l w) || not (Site_plain.first_of pick f l w v)} =
  Site_plain.no_better_def pick f l v low; Shapes_plain.fewer low l; Plain_regions.after_told low l w; match Shapes_plain.after low l with None -> () | Some m -> Shapes_plain.fewer m l; if m < w then best_for pick f l v m w else ()
[@@decreases Shapes_plain.lines_after low l]
(* A position lies in a watershed with 1 or with 0. *)
let (lies_is @ total) (p : Form_spec.corner) (l : Form_spec.line list) (w : int) : {u : unit | let a = Site_plain.lies (Form_spec.At p) l w in a.Area_spec.d === 1Z && a.Area_spec.n === (if Shapes_plain.is_in p (Shapes_plain.land_of w l) then 1Z else 0Z)} =
  Site_plain.lies_def (Form_spec.At p) l w; Site_plain.one_def (); Site_plain.none_def ()
(* The watershed [v] holds the position, by the rule of [pick]. *)
let (can_is @ total) (pick : int) (p : Form_spec.corner) (l : Form_spec.line list) (w : int) :
    {u : unit | Site_plain.can pick (Form_spec.At p) l w === (if pick = 1 then Shapes_plain.point_touching p (Shapes_plain.land_of w l) else Shapes_plain.is_in p (Shapes_plain.land_of w l))} =
  Site_plain.can_def pick (Form_spec.At p) l w; Site_plain.meets_def (Form_spec.At p) l w; lies_is p l w; Shapes_plain.is_some_def (Site_plain.lies (Form_spec.At p) l w)
let (holder @ total) (pick : int) (p : Form_spec.corner) (l : Form_spec.line list) (s : Bigint.t option) (n : {n : Bigint.t option | is_found pick l (Form_spec.At p) s n}) (w : {w : int | 1 <= w && Site_plain.some_line w l}) :
    {u : unit | let holds (v : int) : bool = if pick = 1 then Shapes_plain.point_touching p (Shapes_plain.land_of v l) else Shapes_plain.is_in p (Shapes_plain.land_of v l) in let v = machine n in
      (s === Some 2Z && not (holds w)) || (s === Some 1Z && Site_plain.some_line v l && holds v && (not (holds w) || w = v || (if pick = 1 then not (Site_plain.earlier w v l) else v < w)))} =
  let f = Form_spec.At p in let v = machine n in is_found_def pick l f s n; Site_plain.has_place_def f; is_value_def s 2Z; is_value_def s 1Z; Site_laws.some_line_told w l; can_is pick p l w; can_is pick p l v; none_for pick f l 0 w; best_for pick f l v 0 w;
  Site_plain.first_of_def pick f l w v; lies_is p l w; lies_is p l v; let a = Site_plain.lies f l w in let b = Site_plain.lies f l v in Shapes_plain.is_more_def a b; Shapes_plain.is_more_def b a
(* The pair of a settlement, and with [among] = 1 that of a well, is one that is found among all watersheds. *)
let (settlement_found @ total) (q : {q : village | Villages_spec.villages_refusal q = 0Z}) (i : Bigint.t) :
    {u : unit | match Answer_plain.position_at i q.homes, Answer_plain.pair_at i (Villages_spec.villages_answer q) with Some p, Some (s, n) -> is_found (Handed.small q.pick) (Handed.lines_of q.sheds) (Handed.place_of p) s n | Some _, None -> false | _ -> true} =
  Villages_laws.refusal_is q; Villages_spec.villages_answer_def q; let pick = Handed.small q.pick in let l = Handed.lines_of q.sheds in let r = Region_spec.regions l in let homes = Villages_spec.all_found pick r q.homes in
  let kept = Villages_spec.chosen_lines (Villages_spec.numbers_found homes) l in let chosen = Region_spec.regions kept in
  Answer_laws.pair_is pick r q.homes (Some (many chosen) :: Villages_spec.regions_out chosen (Villages_spec.centre_out (Villages_spec.all_lands kept) (Villages_spec.found_out (Villages_spec.all_found pick (if Bigint.equal q.among 0Z then chosen else r) q.wells) []))) i;
  match Answer_plain.position_at i q.homes with None -> () | Some p -> let f = Handed.place_of p in Answer_laws.pair_of_def pick r p; Villages_laws.given_def pick l f; Villages_laws.given_right pick l f
let (well_found @ total) (q : {q : village | Villages_spec.villages_refusal q = 0Z && q.among = 1Z}) (j : Bigint.t) :
    {u : unit | match Answer_plain.position_at j q.wells, Answer_plain.pair_at j (Answer_plain.of_wells q (Villages_spec.villages_answer q)) with Some p, Some (s, n) -> is_found (Handed.small q.pick) (Handed.lines_of q.sheds) (Handed.place_of p) s n | Some _, None -> false | _ -> true} =
  Villages_laws.refusal_is q; Answer_laws.wells_last q; Answer_laws.looked_up_def q; let pick = Handed.small q.pick in let l = Handed.lines_of q.sheds in let r = Region_spec.regions l in
  Answer_laws.pair_is pick r q.wells [] j; match Answer_plain.position_at j q.wells with None -> () | Some p -> let f = Handed.place_of p in Answer_laws.pair_of_def pick r p; Villages_laws.given_def pick l f; Villages_laws.given_right pick l f
