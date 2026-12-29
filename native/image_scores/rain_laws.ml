(* The totals and the score of section 2 are right by the second statement, and no other answer is. *)
open Bigint
open Word_spec
open Asked_spec
open Range_spec
open Rain_spec
open Reading_laws
open Plain
open Plain_range
open Plain_rain
open Range_laws
open Score_laws

(* {1 One day} *)

let rec (day_is @ total) (s : t) (cells : t list) (rain : t option list) : {u : unit | day_total s cells rain === (if some_unknown cells rain then None else Some (s + weighed cells rain))} =
  day_total_def s cells rain; some_unknown_def cells rain; weighed_def cells rain; match cells, rain with w :: c, v :: r -> (match v with Some v -> day_is (s + w * v) c r | None -> ()) | _ -> ()
(* No day of the list is [k] when all come later. *)
let rec (none_before @ total) (k : t) (last : {d : t | k <= d}) (l : {l : day_rain list | starts_rise last (days_in l)}) : {u : unit | rain_on k l === None} =
  rain_on_def k l; days_in_def l; starts_rise_def last (days_in l); match l with [] -> () | d :: r -> none_before k d.day r

(* {1 The days of a window}  How many of them are in the list, and whether one of these has a cell without a number. *)

let[@def] rec met (first_ : t) (stop : t) (l : day_rain list) : t = if stop <= first_ then 0Z else (match rain_on first_ l with Some _ -> 1Z | None -> 0Z) + met (first_ + 1Z) stop l
[@@decreases if first_ < stop then stop - first_ else 0Z]
let[@def] rec holed (first_ : t) (stop : t) (cells : t list) (l : day_rain list) : bool = first_ < stop && ((match rain_on first_ l with Some rain -> some_unknown cells rain | None -> false) || holed (first_ + 1Z) stop cells l)
[@@decreases if first_ < stop then stop - first_ else 0Z]
let rec (lost_is @ total) (first_ : t) (stop : {s : t | first_ <= s}) (cells : t list) (l : day_rain list) :
    {u : unit | met first_ stop l <= stop - first_ && some_lost first_ stop cells l === (met first_ stop l <> stop - first_ || holed first_ stop cells l)} =
  met_def first_ stop l; holed_def first_ stop cells l; some_lost_def first_ stop cells l; is_lost_def first_ cells l; if first_ < stop then lost_is (first_ + 1Z) stop cells l else ()
[@@decreases if first_ < stop then stop - first_ else 0Z]
let rec (none_met @ total) (first_ : t) (stop : t) (cells : t list) : {u : unit | met first_ stop [] = 0Z && not (holed first_ stop cells []) && all_fallen first_ stop cells [] = 0Z} =
  met_def first_ stop []; holed_def first_ stop cells []; all_fallen_def first_ stop cells []; rain_on_def first_ []; fallen_def first_ cells []; if first_ < stop then none_met (first_ + 1Z) stop cells else ()
[@@decreases if first_ < stop then stop - first_ else 0Z]
(* A day more in the list, which the others do not have. *)
let rec (one_more @ total) (first_ : t) (stop : t) (cells : t list) (d : day_rain) (r : {r : day_rain list | rain_on d.day r === None}) :
    {u : unit | let l = d :: r in let is_in = first_ <= d.day && d.day < stop in
      met first_ stop l = met first_ stop r + (if is_in then 1Z else 0Z) && holed first_ stop cells l === (holed first_ stop cells r || (is_in && some_unknown cells d.rain))
      && all_fallen first_ stop cells l = all_fallen first_ stop cells r + (if is_in then weighed cells d.rain else 0Z)} =
  let l = d :: r in met_def first_ stop l; met_def first_ stop r; holed_def first_ stop cells l; holed_def first_ stop cells r; all_fallen_def first_ stop cells l; all_fallen_def first_ stop cells r;
  rain_on_def first_ l; fallen_def first_ cells l; fallen_def first_ cells r; if first_ < stop then one_more (first_ + 1Z) stop cells d r else ()
[@@decreases if first_ < stop then stop - first_ else 0Z]
let rec (total_is @ total) (w : window) (cells : t list) (last : t) (l : {l : day_rain list | starts_rise last (days_in l)}) (found : t) (s : t) :
    {u : unit | total_from w cells l found s === (if holed w.from w.behind cells l || found + met w.from w.behind l <> w.behind - w.from then None else Some (s + all_fallen w.from w.behind cells l))} =
  total_from_def w cells l found s; days_in_def l; starts_rise_def last (days_in l);
  match l with
  | [] -> none_met w.from w.behind cells
  | d :: r ->
    none_before d.day d.day r; one_more w.from w.behind cells d r;
    if w.from <= d.day && d.day < w.behind then begin day_is 0Z cells d.rain; (match day_total 0Z cells d.rain with Some v -> total_is w cells d.day r (found + 1Z) (s + v) | None -> ()) end
    else total_is w cells d.day r found s
let (window_total @ total) (r : {r : rain_asked | is_sound_rain r}) (w : {w : window | not (bad_window w)}) : {u : unit | total_of r w === (if is_unknown r w then None else Some (rain_in_all r w))} =
  is_sound_rain_def r; bad_window_def w; total_of_def r w; is_unknown_def r w; rain_in_all_def r w; total_is w r.cells (-1Z) r.days 0Z 0Z; lost_is w.from w.behind r.cells r.days

(* {1 The past years} *)

let[@def] past_totals (r : rain_asked) (ws : window list) : t list = there (totals_of r ws)
let rec (years_are @ total) (r : {r : rain_asked | is_sound_rain r}) (ws : {ws : window list | not (some_bad_window ws)}) :
    {u : unit | let l = past_totals r ws in many l = known_years r ws && wet l = wet_years r ws && many l <= many ws && unknown_past r ws === (many l <> many ws)} =
  past_totals_def r ws; totals_of_def r ws; there_def (totals_of r ws); some_bad_window_def ws; known_years_def r ws; wet_years_def r ws; unknown_past_def r ws; many_none ws; many_none (past_totals r ws); wet_def (past_totals r ws);
  match ws with
  | [] -> ()
  | w :: rest -> window_total r w; years_are r rest; past_totals_def r rest; many_step w rest; (match total_of r w with Some v -> many_step v (past_totals r rest) | None -> ())
let (into_two @ total) (k : t) (x : t) (y : t) : {u : unit | k * (x + y) = k * x + k * y} = ()
let (squares_of_two @ total) (n : t) (x : t) : {u : unit | n * n * (x * x) = (n * x) * (n * x)} = ()
let (square_of_less @ total) (y : t) (all : t) : {u : unit | (y - all) * (y - all) = y * y - 2Z * (y * all) + all * all} = ()
let (twice_of @ total) (n : t) (all : t) (x : t) : {u : unit | 2Z * n * all * x = 2Z * ((n * x) * all)} = ()
let (one_more_of @ total) (k : t) (y : t) : {u : unit | (1Z + k) * y = k * y + y} = ()
let (spread_step @ total) (n : t) (x : t) (all : t) (q : t) (s : t) (k : t) :
    {u : unit | n * n * (x * x + q) - 2Z * n * all * (x + s) + (1Z + k) * (all * all) = n * n * q - 2Z * n * all * s + k * (all * all) + (n * x - all) * (n * x - all)} =
  into_two (n * n) (x * x) q; into_two (2Z * n * all) x s; one_more_of k (all * all); squares_of_two n x; square_of_less (n * x) all; twice_of n all x
let rec (sums_are @ total) (r : {r : rain_asked | is_sound_rain r}) (ws : {ws : window list | not (some_bad_window ws) && not (unknown_past r ws)}) (n : t) (all : t) :
    {u : unit | let l = past_totals r ws in sum l = year_sum r ws && spread_sum r ws n all = n * n * squares l - 2Z * n * all * sum l + many l * (all * all)} =
  past_totals_def r ws; totals_of_def r ws; there_def (totals_of r ws); some_bad_window_def ws; unknown_past_def r ws; year_sum_def r ws; spread_sum_def r ws n all; let l = past_totals r ws in sum_def l; squares_def l; many_none l;
  match ws with
  | [] -> ()
  | w :: rest -> window_total r w; sums_are r rest n all; past_totals_def r rest; let m = past_totals r rest in many_step (rain_in_all r w) m; spread_step n (rain_in_all r w) all (squares m) (sum m) (many m)

(* The spread is 0 exactly when all years have one total. *)
let rec (spread_up @ total) (r : rain_asked) (ws : window list) (n : t) (all : t) : {u : unit | 0Z <= spread_sum r ws n all} =
  spread_sum_def r ws n all; match ws with [] -> () | w :: rest -> spread_up r rest n all; square_up (n * rain_in_all r w - all)
let rec (alike_sum @ total) (r : rain_asked) (ws : window list) (p : {p : t | all_have r ws p}) (n : t) : {u : unit | year_sum r ws = amount_of ws * p && spread_sum r ws n (n * p) = 0Z} =
  all_have_def r ws p; year_sum_def r ws; amount_of_def ws; spread_sum_def r ws n (n * p); match ws with [] -> () | _ :: rest -> alike_sum r rest p n
let (one_quotient @ total) (n : {n : t | 0Z < n}) (x : t) (p : {p : t | n * x = n * p}) : {u : unit | x = p} = ()
let rec (no_spread @ total) (r : rain_asked) (ws : window list) (n : {n : t | 0Z < n}) (p : {p : t | spread_sum r ws n (n * p) = 0Z}) : {u : unit | all_have r ws p} =
  all_have_def r ws p; spread_sum_def r ws n (n * p);
  match ws with [] -> () | w :: rest -> spread_up r rest n (n * p); let x = rain_in_all r w in square_up (n * x - n * p); one_quotient n x p; no_spread r rest n p
let (spread_is @ total) (r : rain_asked) (ws : window list) : {u : unit | (spread_sum r ws (amount_of ws) (year_sum r ws) = 0Z) === all_equal r ws} =
  all_equal_def r ws; amount_is ws; amount_of_def ws; let n = amount_of ws in let all = year_sum r ws in spread_sum_def r ws n all; year_sum_def r ws;
  match ws with
  | [] -> ()
  | w :: rest ->
    let p = rain_in_all r w in amount_is rest; spread_up r rest n all; square_up (n * p - all);
    if all_have r rest p then begin alike_sum r rest p n; let _ : {u : unit | all = n * p} = () in () end else if spread_sum r ws n all = 0Z then no_spread r rest n p else ()

(* {1 The answer} *)

let (apart_form @ total) (n : t) (s : t) (q : t) : {u : unit | n * (n * q - s * s) = n * n * q - 2Z * n * s * s + n * (s * s)} = ()
let (apart_is @ total) (r : {r : rain_asked | is_sound_rain r && not (unknown_past r r.past)}) :
    {u : unit | let l = past_totals r r.past in apart l = spread_sum r r.past (amount_of r.past) (year_sum r r.past) && many l = amount_of r.past && sum l = year_sum r r.past} =
  is_sound_rain_def r; let l = past_totals r r.past in years_are r r.past; amount_is r.past; sums_are r r.past (amount_of r.past) (year_sum r r.past); apart_def l; apart_form (many l) (sum l) (squares l)
let (reason_is @ total) (r : {r : rain_asked | is_sound_rain r}) :
    {u : unit | let l = past_totals r r.past in let y = rain_reason r (total_of r r.season) l in y = reason_level r && (y <> 0Z || (0Z < apart l && 2Z <= many l))} =
  is_sound_rain_def r; let l = past_totals r r.past in rain_reason_def r (total_of r r.season) l; reason_level_def r; window_total r r.season; years_are r r.past; amount_is r.past;
  if unknown_past r r.past then () else begin apart_is r; spread_is r r.past; spread_up r r.past (amount_of r.past) (year_sum r r.past) end
let (mark_right @ total) (r : {r : rain_asked | is_sound_rain r && reason_level r = 0Z}) :
    {u : unit | match total_of r r.season with Some x -> is_score_of r (mark_from r x (past_totals r r.past)) | None -> false} =
  is_sound_rain_def r; let l = past_totals r r.past in reason_is r; reason_level_def r; apart_is r; window_total r r.season; let x = rain_in_all r r.season in
  mark_from_def r x l; is_score_of_def r (mark_from r x l); divisor_def r; ahead_def x l; score_right r.rain_scale (divisor r) (ahead x l) (apart l)
(* What the code finds for one question, said by the second statement. *)
let (told_is @ total) (r : {r : rain_asked | is_sound_rain r}) :
    {u : unit | let a = told_of r in a.level === is_level r && a.why = reason r && a.there_ = known_years r r.past && a.wet_ = wet_years r r.past
      && (match a.mark with Some k -> reason r = 0Z && (if is_level r then k = 0Z else is_score_of r k) | None -> reason r <> 0Z)} =
  is_sound_rain_def r; past_totals_def r r.past; told_of_def r; reason_is r; years_are r r.past; window_total r r.season; is_level_def r; reason_def r; reason_level_def r;
  if reason_level r = 0Z then mark_right r else ()
let (rain_right @ total) (r : {r : rain_asked | is_sound_rain r}) : {u : unit | says_rain r (Some 0Z :: rain_figures r)} = rain_figures_def r; says_rain_def r (Some 0Z :: rain_figures r); told_is r
let (rain_one @ total) (r : {r : rain_asked | is_sound_rain r}) (a : {a : t option list | gives a 0Z 0Z && says_rain r a}) (b : {b : t option list | gives b 0Z 0Z && says_rain r b}) : {u : unit | a === b} =
  is_sound_rain_def r; says_rain_def r a; says_rain_def r b; gives_def a 0Z 0Z; gives_def b 0Z 0Z; out_def a 0Z; out_def b 0Z; reason_def r; is_level_def r;
  if reason_level r = 0Z then begin
    reason_is r; reason_level_def r; apart_is r; divisor_def r; let n = amount_of r.past in let all = year_sum r r.past in let d = n * rain_in_all r r.season - all in let y = spread_sum r r.past n all in
    (match a, b with [ _; Some k; _; _; _ ], [ _; Some m; _; _; _ ] -> is_score_of_def r k; is_score_of_def r m; score_one r.rain_scale (divisor r) d y k m | _ -> ()) end
  else ()
