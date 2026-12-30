(* The answer about a gamma distribution is right by the second statement, and what it asks of the bounds meets the premise of the theorems in lean/Asked.lean. *)
open Bigint
open Asked_spec
open Bounds_spec
open Gamma_spec
open Plain
open Plain_range
open Plain_rain
open Plain_gamma
open Reading_laws
open Range_laws
open Rain_laws
open Limits_laws

(* {1 The list of the past totals} *)

let rec (counts_are @ total) (l : t list) : {u : unit | past_count l = many l && wet_count l = Rain_spec.wet l && 0Z <= wet_count l && wet_count l <= past_count l} =
  past_count_def l; wet_count_def l; Rain_spec.wet_def l; many_none l; match l with [] -> () | v :: r -> many_step v r; counts_are r
let rec (rains_are_there @ total) (r : {r : rain_asked | is_sound_rain r}) (ws : {ws : window list | not (some_bad_window ws) && not (unknown_past r ws)}) : {u : unit | past_totals r ws === past_rains r ws} =
  past_totals_def r ws; Rain_spec.totals_of_def r ws; Rain_spec.there_def (Rain_spec.totals_of r ws); some_bad_window_def ws; unknown_past_def r ws; past_rains_def r ws;
  match ws with [] -> () | w :: rest -> window_total r w; rains_are_there r rest; past_totals_def r rest

(* {1 The largest and the smallest wet total} *)

let[@def] rec from_nothing (l : t list) : bool = match l with [] -> true | p :: r -> 0Z <= p && from_nothing r
let rec (dry_is @ total) (l : {l : t list | from_nothing l}) : {u : unit | 0Z <= most l && 0Z <= wet_least l && wet_least l <= most l && (wet_count l = 0Z) === (most l = 0Z) && (wet_count l = 0Z) === (wet_least l = 0Z)} =
  from_nothing_def l; most_def l; wet_least_def l; wet_count_def l; counts_are l;
  match l with [] -> () | p :: r -> dry_is r; counts_are r; larger_def p (most r); wet_smaller_def p (wet_least r); smaller_def p (wet_least r)
let rec (like_is @ total) (r : rain_asked) (ws : {ws : window list | from_nothing (past_rains r ws)}) (p : {p : t | 0Z < p}) :
    {u : unit | let l = past_rains r ws in dry_or_like r ws p === (most l = 0Z || (most l = p && wet_least l = p))} =
  let l = past_rains r ws in past_rains_def r ws; dry_or_like_def r ws p; from_nothing_def l; most_def l; wet_least_def l;
  match ws with [] -> () | w :: rest -> like_is r rest p; let m = past_rains r rest in dry_is m; let v = rain_in_all r w in larger_def v (most m); wet_smaller_def v (wet_least m); smaller_def v (wet_least m)
let rec (alike_is @ total) (r : rain_asked) (ws : {ws : window list | from_nothing (past_rains r ws)}) : {u : unit | let l = past_rains r ws in wet_alike r ws === (wet_least l = most l)} =
  let l = past_rains r ws in past_rains_def r ws; wet_alike_def r ws; from_nothing_def l; most_def l; wet_least_def l;
  match ws with
  | [] -> ()
  | w :: rest -> alike_is r rest; let m = past_rains r rest in dry_is m; let v = rain_in_all r w in larger_def v (most m); wet_smaller_def v (wet_least m); smaller_def v (wet_least m); if v = 0Z then () else if 0Z < v then like_is r rest v else ()

(* {1 No total is below 0 or above 3.66 * 10^21} *)

let (product_in @ total) (v : {v : t | 0Z <= v && v <= 10_000_000Z}) (w : {w : t | 1Z <= w && w <= 1_000_000_000Z}) : {u : unit | 0Z <= v * w && v * w <= 10_000_000_000_000_000Z} =
  let _ : {u : unit | 0Z <= v * w} = () in let _ : {u : unit | 0Z <= (10_000_000Z - v) * w} = () in ()
let rec (weighed_in @ total) (cells : {c : t list | not (bad_weight c)}) (l : {l : t option list | not (bad_value l 0Z 10_000_000Z)}) : {u : unit | 0Z <= weighed cells l && weighed cells l <= amount_of cells * 10_000_000_000_000_000Z} =
  bad_weight_def cells; bad_value_def l 0Z 10_000_000Z; weighed_def cells l; amount_of_def cells;
  match cells, l with
  | w :: c, v :: r -> off_def 1Z w 1_000_000_000Z; off_known_def 0Z v 10_000_000Z; weighed_in c r; (match v with Some v -> off_def 0Z v 10_000_000Z; product_in v w | None -> ())
  | _ -> amount_is cells
let rec (day_in @ total) (k : t) (cells : {c : t list | not (bad_weight c)}) (l : {l : day_rain list | not (bad_rain l)}) : {u : unit | 0Z <= fallen k cells l && fallen k cells l <= amount_of cells * 10_000_000_000_000_000Z} =
  bad_rain_def l; fallen_def k cells l; rain_on_def k l; amount_is cells; match l with [] -> () | d :: r -> weighed_in cells d.rain; day_in k cells r; fallen_def k cells r
let rec (days_in_all @ total) (first_ : t) (stop : {s : t | first_ <= s}) (cells : {c : t list | not (bad_weight c) && amount_of c <= 1_000Z}) (l : {l : day_rain list | not (bad_rain l)}) :
    {u : unit | 0Z <= all_fallen first_ stop cells l && all_fallen first_ stop cells l <= (stop - first_) * 10_000_000_000_000_000_000Z} =
  all_fallen_def first_ stop cells l; if first_ < stop then begin day_in first_ cells l; days_in_all (first_ + 1Z) stop cells l end else ()
[@@decreases stop - first_]
let (total_in @ total) (r : {r : rain_asked | is_measured r}) (w : {w : window | not (bad_window w)}) : {u : unit | 0Z <= rain_in_all r w && rain_in_all r w <= 3_660_000_000_000_000_000_000Z} =
  is_measured_def r; bad_window_def w; rain_in_all_def r w; days_in_all w.from w.behind r.cells r.days
let rec (totals_in @ total) (r : {r : rain_asked | is_measured r}) (ws : {ws : window list | not (some_bad_window ws)}) :
    {u : unit | let l = past_rains r ws in from_nothing l && 0Z <= least l && most l <= 3_660_000_000_000_000_000_000Z && past_count l = amount_of ws} =
  some_bad_window_def ws; let l = past_rains r ws in past_rains_def r ws; from_nothing_def l; least_def l; most_def l; past_count_def l; amount_of_def ws;
  match ws with [] -> () | w :: rest -> total_in r w; totals_in r rest; let m = past_rains r rest in let v = rain_in_all r w in smaller_def v (least m); larger_def v (most m)

(* {1 The answer} *)

let (reason_is_known @ total) (r : {r : rain_asked | is_measured r}) :
    {u : unit | reason_first r (Rain_spec.total_of r r.season) (past_totals r r.past) = reason_known r && past_count (past_totals r r.past) = known_years r r.past && wet_count (past_totals r r.past) = wet_years r r.past
      && (reason_known r <> 0Z || (Rain_spec.total_of r r.season === Some (rain_in_all r r.season) && past_totals r r.past === past_rains r r.past && 2Z <= wet_count (past_rains r r.past) && wet_least (past_rains r r.past) < most (past_rains r r.past)))} =
  is_measured_def r; is_sound_rain_def r; let l = past_totals r r.past in reason_first_def r (Rain_spec.total_of r r.season) l; reason_known_def r; window_total r r.season; years_are r r.past; counts_are l; totals_in r r.past; alike_is r r.past; dry_is (past_rains r r.past);
  if unknown_past r r.past then () else rains_are_there r r.past
(* The premise of the theorems of lean/Asked.lean holds where they are asked for. *)
let (premise_met @ total) (r : {r : rain_asked | is_measured r && reason_known r = 0Z}) :
    {u : unit | is_question r.rain_scale.a r.rain_scale.b (rain_in_all r r.season) (past_rains r r.past) && r.rain_scale.a <= 1_000Z * r.rain_scale.b && 1Z <= r.rain_scale.a && 1Z <= r.rain_scale.b} =
  let s = r.rain_scale in let l = past_rains r r.past in reason_is_known r; is_measured_def r; is_sound_rain_def r; bad_scale_def s; off_def 1Z s.a 1_000_000_000Z; off_def 1Z s.b 1_000_000_000Z; total_in r r.season; totals_in r r.past; dry_is l;
  is_question_def s.a s.b (rain_in_all r r.season) l; is_scale_def s.a s.b; is_past_def l
let (marked_right @ total) (r : {r : rain_asked | is_measured r}) : {u : unit | let m = marked_of r in is_told r m.mark m.why && m.years = known_years r r.past && m.wet_years_ = wet_years r r.past && (m.mark === None) === (m.why <> 0Z)} =
  let m = marked_of r in marked_of_def r; past_totals_def r r.past; reason_is_known r; is_told_def r m.mark m.why; is_measured_def r; is_sound_rain_def r;
  if reason_known r = 0Z then Search_laws.index_right r.rain_scale (rain_in_all r r.season) (past_rains r r.past) else ()
let (score_right @ total) (r : {r : rain_asked | is_measured r}) : {u : unit | says_score r (Some 0Z :: score_figures r)} = score_figures_def r; says_score_def r (Some 0Z :: score_figures r); marked_right r
