(* The two statements of section 2 say the same, and no second answer is right. *)
open Bigint
open Land_spec
open Areas_spec
open Areas_plain
open Plain

(* {1 One watershed} *)

let (nearest_is @ total) (p : t) (q : {q : t | 0Z < q}) (r : t) : {u : unit | is_nearest p q r === (r = (2Z * p + q) / (2Z * q))} =
  is_nearest_def p q r; let n = 2Z * p + q in let k = n / (2Z * q) in let _ : {u : unit | (2Z * q) * k <= n && n < (2Z * q) * k + 2Z * q} = () in
  let products (i : t) (j : {j : t | i + 1Z <= j}) : {u : unit | i * q + q <= j * q} = () in if r < k then products r k else if k < r then products k r else ()
let (ground_is @ total) (o : outline) : {u : unit | let f = ground o in drawn_area (Some o) === Some f && 0Z < f.Area_spec.d && 0Z <= f.Area_spec.n} =
  drawn_area_def (Some o); ground_def o; hundredth_def (); units_def (); let f = Area_spec.area Area_spec.Steps (units ()) o in fit_def f; sound_def f
let[@def] drawn_of (o : outline option) : Area_spec.fraction option @ ghost = ghost_ (match o with None -> None | Some o -> Some (ground o))
let (drawn_is @ total) (o : outline option) : {u : unit | drawn_area o === drawn_of o && (match drawn_area o with None -> true | Some f -> 0Z < f.Area_spec.d && 0Z <= f.Area_spec.n)
    && has_ground o === (match drawn_area o with None -> false | Some f -> 0Z < f.Area_spec.n)} =
  drawn_of_def o; has_ground_def o; drawn_area_def o; match o with None -> () | Some o -> ground_is o
let rec (column_is @ total) (l : outline option list) (s : t option list) : {u : unit | some_column l s === has_column (drawn_areas l) s} =
  some_column_def l s; drawn_areas_def l; has_column_def (drawn_areas l) s;
  match l with [] -> () | o :: l -> (match s with [] -> () | v :: s -> column_is l s; drawn_is o; is_known_def v)

let[@def] verdict_of (q : sheds) (o : outline option) (v : t option) : verdict = judged q.source (has_column (drawn_areas q.lands) q.stored) q.least (drawn_area o) v
let (one_is @ total) (q : {q : sheds | 0Z <= q.source && q.source <= 2Z}) (o : outline option) (v : t option) (w : t option) :
    {u : unit | let r = verdict_of q o v in r.reason = reason_of q o v && area_told q o v w === (w === shown r.size_)} =
  let r = verdict_of q o v in verdict_of_def q o v; let c = has_column (drawn_areas q.lands) q.stored in judged_def q.source c q.least (drawn_area o) v; column_is q.lands q.stored; reason_of_def q o v; area_told_def q o v w;
  by_stored_def q v; is_known_def v; shown_def r.size_; whole_def v; drawn_is o; drawn_of_def o;
  match o with
  | None -> ()
  | Some o ->
    let f = ground o in nearest_def f; (match w with None -> () | Some w -> nearest_is f.Area_spec.n f.Area_spec.d w);
    (match v with None -> () | Some v -> let g = { Area_spec.n = v; d = 1Z } in nearest_def g; let _ : {u : unit | (2Z * v + 1Z) / 2Z = v} = () in ())

(* {1 All of them} *)

let rec (pairs_are @ total) (q : {q : sheds | 0Z <= q.source && q.source <= 2Z}) (l : outline option list) (s : {s : t option list | same_long l s}) (a : t option list) :
    {u : unit | pairs_told q l s a === (a === verdicts_out (judged_all q.source (has_column (drawn_areas q.lands) q.stored) q.least (drawn_areas l) s))} =
  same_long_def l s; let c = has_column (drawn_areas q.lands) q.stored in let d = drawn_areas l in let v = judged_all q.source c q.least d s in
  pairs_told_def q l s a; drawn_areas_def l; judged_all_def q.source c q.least d s; verdicts_out_def v;
  match l with [] -> () | o :: l -> (match s with [] -> () | x :: s -> verdict_of_def q o x; (match a with r :: w :: b -> one_is q o x w; pairs_are q l s b | _ -> one_is q o x None))
let rec (numbers_are @ total) (q : {q : sheds | 0Z <= q.source && q.source <= 2Z && same_long q.lands q.stored}) (i : t) (l : outline option list) (s : {s : t option list | same_long l s}) (a : t option list) :
    {u : unit | let c = has_column (drawn_areas q.lands) q.stored in let all = verdicts_out (judged_all q.source c q.least (drawn_areas q.lands) q.stored) in
      let v = judged_all q.source c q.least (drawn_areas l) s in
      numbers_told q i l s a === (a === remaining i v all) && number_that_remain q l s = how_many_remain v} =
  same_long_def l s; let c = has_column (drawn_areas q.lands) q.stored in let d = drawn_areas l in let v = judged_all q.source c q.least d s in let all = verdicts_out (judged_all q.source c q.least (drawn_areas q.lands) q.stored) in
  numbers_told_def q i l s a; number_that_remain_def q l s; drawn_areas_def l; judged_all_def q.source c q.least d s; remaining_def i v all; how_many_remain_def v;
  match l with
  | [] -> pairs_are q q.lands q.stored a
  | o :: l -> (match s with [] -> () | x :: s -> verdict_of_def q o x; one_is q o x None; (match a with [] -> numbers_are q (i + 1Z) l s [] | _ :: b -> numbers_are q (i + 1Z) l s b; numbers_are q (i + 1Z) l s a))
let (areas_are @ total) (q : {q : sheds | 0Z <= q.source && q.source <= 2Z && same_long q.lands q.stored}) (a : t option list) : {u : unit | areas_told q a === (a === areas_answer q)} =
  areas_told_def q a; areas_answer_def q; match a with [] -> numbers_are q 1Z q.lands q.stored [] | _ :: b -> numbers_are q 1Z q.lands q.stored b

(* {1 Refusals} *)

let rec (long_is @ total) (l : outline option list) (s : t option list) : {u : unit | same_long l s === (many s = many l) && lands_of_list l = many l} =
  same_long_def l s; many_def l; many_def s; lands_of_list_def l; Land_laws.many_up l; Land_laws.many_up s; match l with [] -> (match s with [] -> () | _ :: s -> Land_laws.many_up s) | _ :: l -> (match s with [] -> Land_laws.many_up l; long_is l [] | _ :: s -> long_is l s)
let rec (sizes_are @ total) (l : outline option list) : {u : unit | things_of_all l = lands_size l && one_far l === not (lands_in l)} =
  things_of_all_def l; lands_size_def l; one_far_def l; lands_in_def l; match l with [] -> () | o :: r -> sizes_are r; (match o with None -> () | Some o -> Land_laws.land_things o; Land_laws.land_is o)
let rec (stored_are @ total) (l : t option list) : {u : unit | one_outside l === not (areas_in l)} =
  one_outside_def l; areas_in_def l; match l with [] -> () | v :: r -> stored_are r; is_area_def v; (match v with None -> () | Some v -> Land_laws.range_is 0Z v 100_000_000_000_000_000Z)
let (refusal_is @ total) (q : sheds) :
    {u : unit | areas_refusal q = (if bad_words q then 11Z else if too_many q then 12Z else if out_of_range q then 13Z else 0Z)
      && (areas_refusal q <> 0Z || (0Z <= q.source && q.source <= 2Z && same_long q.lands q.stored))} =
  areas_refusal_def q; bad_words_def q; too_many_def q; out_of_range_def q; Land_laws.range_is 0Z q.source 2Z; outside_def 0Z q.source 2Z; Land_laws.range_is 0Z q.least 100_000_000_000_000_000Z; long_is q.lands q.stored; sizes_are q.lands; stored_are q.stored
let rec (lands_counted @ total) (l : outline option list) : {u : unit | lands_of_list l = many l} = lands_of_list_def l; many_def l; match l with [] -> () | _ :: r -> lands_counted r
