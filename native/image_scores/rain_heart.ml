(* What a reader of the score of the rain expects. The laws speak of the second statement and of the answer to a question that is not refused. *)
open Bigint
open Word_spec
open Common_plain
open Asked_spec
open Reading_laws
open Plain
open Plain_range
open Plain_rain
open Range_laws
open Score_laws
open Rain_laws
open Order_laws
open Green_heart

let[@def] known_in (a : t option list) : t = match a with [ _; _; _; Some k; _ ] -> k | _ -> -1Z
let[@def] wet_in (a : t option list) : t = match a with [ _; _; _; _; Some w ] -> w | _ -> -1Z
(* A question about rain that is not refused, and one that has a score. *)
let (rain_asked_is @ total) (r : {r : rain_asked | is_asked (Rain r)}) :
    {u : unit | is_sound_rain r && reply_to (Rain r) === Some 0Z :: Rain_spec.rain_figures r && says_rain r (reply_to (Rain r)) && gives (reply_to (Rain r)) 0Z 0Z && not (bad_weight r.cells) && not (bad_rain r.days)} =
  let n = Rain r in asked_is n; is_sound_def n; Question_spec.figures_def n; rain_right r; Common_laws.begins_told (Rain_spec.rain_figures r); is_asked_def n; checks_of_def n; rain_checks_def r;
  match rain_checks r with [ a; b; c; d; e; f; g ] -> first_reason_def [ a; b; c; d; e; f; g ]; first_reason_def [ b; c; d; e; f; g ]; first_reason_def [ c; d; e; f; g ]; first_reason_def [ d; e; f; g ]; first_reason_def [ e; f; g ] | _ -> ()
let[@def] has_score (r : rain_asked) : bool = is_asked (Rain r) && reason_in (reply_to (Rain r)) = 0Z
(* n times the rain of the season above the mean, and the sum of the squares. *)
let[@def] above_mean (r : rain_asked) : t = amount_of r.past * rain_in_all r r.season - year_sum r r.past
let[@def] spread_of (r : rain_asked) : t = spread_sum r r.past (amount_of r.past) (year_sum r r.past)
let (score_told @ total) (r : {r : rain_asked | has_score r && not (is_level r)}) :
    {u : unit | match value_in (reply_to (Rain r)) with Some k -> is_score r.rain_scale (divisor r) (above_mean r) (spread_of r) k && 1Z <= r.rain_scale.a && 1Z <= r.rain_scale.b && 1Z <= divisor r && 0Z < spread_of r && reason_level r = 0Z && 2Z <= amount_of r.past | None -> false} =
  has_score_def r; rain_asked_is r; is_sound_rain_def r; let a = reply_to (Rain r) in says_rain_def r a; reason_in_def a; value_in_def a; above_mean_def r; spread_of_def r; divisor_def r; reason_is r; reason_def r; is_level_def r; reason_level_def r; apart_is r; amount_is r.past;
  match value_in a with Some k -> is_score_of_def r k | None -> ()
(* Where all past totals are equal the score is 0, whatever the season is, when [flat] = zero asks for one. *)
let (level_told @ total) (r : {r : rain_asked | has_score r && is_level r}) : {u : unit | value_in (reply_to (Rain r)) === Some 0Z && r.level_zero && spread_of r = 0Z && all_equal r r.past} =
  has_score_def r; rain_asked_is r; let a = reply_to (Rain r) in says_rain_def r a; reason_in_def a; value_in_def a; reason_def r; is_level_def r; reason_level_def r; spread_of_def r; spread_is r r.past
let (level_is @ total) (r : {r : rain_asked | has_score r}) : {u : unit | is_level r === (spread_of r = 0Z)} =
  if is_level r then level_told r else score_told r

(* {1 At the mean, and above it} *)

let (up_is_square @ total) (s : {s : scale | 1Z <= s.a && 1Z <= s.b}) (v : {v : t | 1Z <= v}) (y : {y : t | 0Z < y}) : {u : unit | is_score s v 0Z y 0Z} =
  is_score_def s v 0Z y 0Z; reaches_def s v 0Z y 0Z; reaches_def s v 0Z y 1Z; square_up s.b; product_up (s.b * s.b) y
let (at_mean @ total) (r : {r : rain_asked | has_score r && amount_of r.past * rain_in_all r r.season = year_sum r r.past}) : {u : unit | value_in (reply_to (Rain r)) === Some 0Z} =
  if is_level r then level_told r else begin
  score_told r; above_mean_def r; let s = r.rain_scale in let y = spread_of r in let v = divisor r in up_is_square s v y;
  match value_in (reply_to (Rain r)) with Some k -> score_one s v 0Z y k 0Z | None -> () end
(* The rains of the past years. *)
let[@def] rec past_rains (r : rain_asked) (l : window list) : t list = match l with [] -> [] | w :: rest -> rain_in_all r w :: past_rains r rest
let rec (rains_alone @ total) (r : rain_asked) (l : window list) (q : rain_asked) (m : {m : window list | past_rains r l === past_rains q m}) (n : t) (all : t) :
    {u : unit | year_sum r l = year_sum q m && spread_sum r l n all = spread_sum q m n all && amount_of l = amount_of m} =
  past_rains_def r l; past_rains_def q m; year_sum_def r l; year_sum_def q m; spread_sum_def r l n all; spread_sum_def q m n all; amount_of_def l; amount_of_def m; match l, m with _ :: a, _ :: b -> rains_alone r a q b n all | _ -> ()
let (factor_order @ total) (p : t) (q : {q : t | p <= q}) (c : {c : t | 0Z <= c}) (v : {v : t | 1Z <= v}) : {u : unit | c * p * v <= c * q * v} =
  let _ : {u : unit | 0Z <= c * (q - p)} = () in let _ : {u : unit | 0Z <= c * (q - p) * v} = () in ()
let (minus_square @ total) (d : t) : {u : unit | (0Z - d) * (0Z - d) = d * d} = ()
let (higher_reaches @ total) (s : {s : scale | 1Z <= s.a && 1Z <= s.b}) (v : {v : t | 1Z <= v}) (y : {y : t | 0Z < y}) (d : t) (e : {e : t | d <= e}) (k : {k : t | reaches s v d y k}) : {u : unit | reaches s v e y k} =
  reaches_def s v d y k; reaches_def s v e y k; square_up s.a; let c = 4Z * (s.a * s.a) in
  if 0Z <= d then begin squares_grow d e; factor_order (d * d) (e * e) c v end else if e < 0Z then begin squares_grow (0Z - e) (0Z - d); minus_square d; minus_square e; factor_order (e * e) (d * d) c v end else ()
let (more_rain @ total) (r : {r : rain_asked | has_score r}) (q : {q : rain_asked | has_score q && past_rains r r.past === past_rains q q.past && r.one_less === q.one_less && r.rain_scale === q.rain_scale && rain_in_all r r.season <= rain_in_all q q.season}) :
    {u : unit | match value_in (reply_to (Rain r)), value_in (reply_to (Rain q)) with Some k, Some m -> k <= m | _ -> false} =
  let n = amount_of r.past in rains_alone r r.past q q.past n (year_sum r r.past); level_is r; level_is q; spread_of_def r; spread_of_def q;
  if is_level r then begin level_told r; level_told q end else begin
  score_told r; score_told q; let d = above_mean r in let e = above_mean q in above_mean_def r; above_mean_def q; spread_of_def r; spread_of_def q; divisor_def r; divisor_def q;
  let _ : {u : unit | 0Z <= n * (rain_in_all q q.season - rain_in_all r r.season)} = () in let s = r.rain_scale in let v = divisor r in let y = spread_of r in
  match value_in (reply_to (Rain r)), value_in (reply_to (Rain q)) with
  | Some k, Some m -> is_score_def s v d y k; is_score_def s v e y m; higher_reaches s v y d e k; if m < k then reach_falls s v e y (m + 1Z) k else ()
  | _ -> () end

(* The same days, with as much rain or more in each cell. *)
let[@def] rec no_less (l : t option list) (m : t option list) : bool = match l, m with [], [] -> true | Some v :: r, Some w :: s -> v <= w && no_less r s | _ -> false
let[@def] rec wetter (l : day_rain list) (m : day_rain list) : bool = match l, m with [], [] -> true | d :: r, e :: s -> d.day = e.day && no_less d.rain e.rain && wetter r s | _ -> false
let rec (more_weighed @ total) (cells : {c : t list | not (bad_weight c)}) (l : t option list) (m : {m : t option list | no_less l m}) : {u : unit | weighed cells l <= weighed cells m} =
  bad_weight_def cells; no_less_def l m; weighed_def cells l; weighed_def cells m;
  match cells, l, m with w :: c, Some v :: r, Some u :: s -> off_def 1Z w 1_000_000_000Z; more_weighed c r s; let _ : {o : unit | 0Z <= (u - v) * w} = () in () | _ -> ()
let rec (more_on @ total) (k : t) (cells : {c : t list | not (bad_weight c)}) (l : day_rain list) (m : {m : day_rain list | wetter l m}) : {u : unit | fallen k cells l <= fallen k cells m} =
  wetter_def l m; fallen_def k cells l; fallen_def k cells m; rain_on_def k l; rain_on_def k m; match l, m with d :: r, e :: s -> more_weighed cells d.rain e.rain; more_on k cells r s; fallen_def k cells r; fallen_def k cells s | _ -> ()
let rec (more_fallen @ total) (first_ : t) (stop : t) (cells : {c : t list | not (bad_weight c)}) (l : day_rain list) (m : {m : day_rain list | wetter l m}) : {u : unit | all_fallen first_ stop cells l <= all_fallen first_ stop cells m} =
  all_fallen_def first_ stop cells l; all_fallen_def first_ stop cells m; if first_ < stop then begin more_on first_ cells l m; more_fallen (first_ + 1Z) stop cells l m end else ()
[@@decreases if first_ < stop then stop - first_ else 0Z]
let (more_each_day @ total) (r : {r : rain_asked | not (bad_weight r.cells)}) (q : {q : rain_asked | q.cells === r.cells && wetter r.days q.days}) (w : window) : {u : unit | rain_in_all r w <= rain_in_all q w} =
  rain_in_all_def r w; rain_in_all_def q w; more_fallen w.from w.behind r.cells r.days q.days

(* {1 A common factor} *)

let[@def] rec all_times (c : t) (l : t option list) : t option list = match l with [] -> [] | v :: r -> (match v with Some v -> Some (c * v) | None -> None) :: all_times c r
let[@def] rec days_times (c : t) (l : day_rain list) : day_rain list = match l with [] -> [] | d :: r -> { day = d.day; rain = all_times c d.rain } :: days_times c r
let[@def] rain_times (c : t) (r : rain_asked) : rain_asked = { r with days = days_times c r.days }
let rec (weighed_times @ total) (c : t) (cells : t list) (l : t option list) : {u : unit | weighed cells (all_times c l) = c * weighed cells l && some_unknown cells (all_times c l) === some_unknown cells l} =
  let m = all_times c l in all_times_def c l; weighed_def cells l; weighed_def cells m; some_unknown_def cells l; some_unknown_def cells m;
  match cells, l with w :: k, v :: r -> weighed_times c k r; (match v with Some v -> let _ : {o : unit | c * v * w = c * (v * w)} = () in () | None -> ()) | _ -> ()
let rec (fallen_times @ total) (c : t) (k : t) (cells : t list) (l : day_rain list) : {u : unit | fallen k cells (days_times c l) = c * fallen k cells l && is_lost k cells (days_times c l) === is_lost k cells l} =
  let m = days_times c l in days_times_def c l; fallen_def k cells l; fallen_def k cells m; is_lost_def k cells l; is_lost_def k cells m; rain_on_def k l; rain_on_def k m;
  match l with [] -> () | d :: r -> weighed_times c cells d.rain; fallen_times c k cells r; let s = days_times c r in fallen_def k cells r; fallen_def k cells s; is_lost_def k cells r; is_lost_def k cells s
let rec (all_fallen_times @ total) (c : t) (first_ : t) (stop : t) (cells : t list) (l : day_rain list) :
    {u : unit | all_fallen first_ stop cells (days_times c l) = c * all_fallen first_ stop cells l && some_lost first_ stop cells (days_times c l) === some_lost first_ stop cells l} =
  let m = days_times c l in all_fallen_def first_ stop cells l; all_fallen_def first_ stop cells m; some_lost_def first_ stop cells l; some_lost_def first_ stop cells m;
  if first_ < stop then begin fallen_times c first_ cells l; all_fallen_times c (first_ + 1Z) stop cells l end else ()
[@@decreases if first_ < stop then stop - first_ else 0Z]
let (window_times @ total) (c : t) (r : rain_asked) (w : window) : {u : unit | rain_in_all (rain_times c r) w = c * rain_in_all r w && is_unknown (rain_times c r) w === is_unknown r w} =
  let q = rain_times c r in rain_times_def c r; rain_in_all_def r w; rain_in_all_def q w; is_unknown_def r w; is_unknown_def q w; all_fallen_times c w.from w.behind r.cells r.days
let (square_times @ total) (c : t) (n : t) (x : t) (all : t) : {u : unit | (n * (c * x) - c * all) * (n * (c * x) - c * all) = (c * c) * ((n * x - all) * (n * x - all))} =
  let _ : {u : unit | n * (c * x) - c * all = c * (n * x - all)} = () in ()
let (times_one @ total) (c : {c : t | 1Z <= c}) (x : t) (p : t) : {u : unit | (c * x = c * p) === (x = p)} = if x < p then product_up c (p - x) else if p < x then product_up c (x - p) else ()
let (same_after @ total) (c : {c : t | 1Z <= c}) (x : t) (p : t) : {u : unit | (c * x = c * p) === (x = p) && (1Z <= c * x) === (1Z <= x)} = times_one c x p; times_one c x 0Z; if 1Z <= x then product_up c x else if x < 0Z then product_up c (0Z - x) else ()
let rec (years_times @ total) (c : {c : t | 1Z <= c}) (r : rain_asked) (l : window list) (n : t) (all : t) :
    {u : unit | let q = rain_times c r in unknown_past q l === unknown_past r l && known_years q l = known_years r l && wet_years q l = wet_years r l && year_sum q l = c * year_sum r l && spread_sum q l n (c * all) = (c * c) * spread_sum r l n all} =
  let q = rain_times c r in unknown_past_def q l; unknown_past_def r l; known_years_def q l; known_years_def r l; wet_years_def q l; wet_years_def r l; year_sum_def q l; year_sum_def r l; spread_sum_def q l n (c * all); spread_sum_def r l n all;
  match l with [] -> () | w :: rest -> years_times c r rest n all; window_times c r w; let x = rain_in_all r w in same_after c x 0Z; square_times c n x all
let rec (alike_times @ total) (c : {c : t | 1Z <= c}) (r : rain_asked) (l : window list) (p : t) : {u : unit | all_have (rain_times c r) l (c * p) === all_have r l p} =
  all_have_def (rain_times c r) l (c * p); all_have_def r l p; match l with [] -> () | w :: rest -> window_times c r w; same_after c (rain_in_all r w) p; alike_times c r rest p
let (four_times @ total) (a : t) (d : t) (v : t) (k : t) : {u : unit | 4Z * a * (d * k) * v = 4Z * a * d * v * k} = ()
let (reaches_times @ total) (s : scale) (v : t) (d : t) (y : t) (k : t) (c : {c : t | 1Z <= c}) : {u : unit | reaches s v (c * d) (c * c * y) k === reaches s v d y k} =
  reaches_def s v (c * d) (c * c * y) k; reaches_def s v d y k; let e = (2Z * k - 1Z) * s.b in let f = 4Z * (s.a * s.a) * (d * d) * v in product_up c c; scaled_order (e * e * y) f (c * c); scaled_order f (e * e * y) (c * c); scaled_order 0Z d c;
  four_times (s.a * s.a) (d * d) v (c * c); let _ : {u : unit | (c * d) * (c * d) = (d * d) * (c * c)} = () in let _ : {u : unit | e * e * (c * c * y) = e * e * y * (c * c)} = () in ()
let (common_factor @ total) (c : {c : t | 1Z <= c}) (r : {r : rain_asked | is_asked (Rain r) && is_asked (Rain (rain_times c r))}) : {u : unit | reply_to (Rain (rain_times c r)) === reply_to (Rain r)} =
  let q = rain_times c r in rain_times_def c r; rain_asked_is r; rain_asked_is q; let a = reply_to (Rain r) in let b = reply_to (Rain q) in says_rain_def r a; says_rain_def q a; let l = r.past in let n = amount_of l in
  years_times c r l n (year_sum r l); window_times c r r.season; reason_def r; reason_def q; is_level_def r; is_level_def q; reason_level_def r; reason_level_def q; all_equal_def r l; all_equal_def q l; (match l with [] -> () | w :: rest -> window_times c r w; alike_times c r rest (rain_in_all r w));
  (match value_in a with
    | Some k ->
      let d = n * rain_in_all r r.season - year_sum r l in let y = spread_sum r l n (year_sum r l) in let s = r.rain_scale in let v = divisor r in divisor_def r; divisor_def q; is_score_of_def r k; is_score_of_def q k; is_score_def s v d y k; is_score_def s v (c * d) (c * c * y) k;
      reaches_times s v d y k c; reaches_times s v d y (k + 1Z) c; let _ : {u : unit | n * (c * rain_in_all r r.season) - c * year_sum r l = c * d} = () in ()
    | None -> ());
  value_in_def a; rain_one q a b

(* {1 The order of the past years} *)

let[@def] years_in_order (places : t list) (r : rain_asked) : rain_asked = { r with past = arranged places r.past }
let rec (years_put @ total) (r : rain_asked) (i : t) (w : window) (l : window list) (n : t) (all : t) :
    {u : unit | let m = put_at i w l in let o = w :: l in unknown_past r m === unknown_past r o && known_years r m = known_years r o && wet_years r m = wet_years r o && year_sum r m = year_sum r o && spread_sum r m n all = spread_sum r o n all} =
  let m = put_at i w l in let o = w :: l in put_at_def i w l; unknown_past_def r m; unknown_past_def r o; known_years_def r m; known_years_def r o; wet_years_def r m; wet_years_def r o; year_sum_def r m; year_sum_def r o; spread_sum_def r m n all; spread_sum_def r o n all;
  if i <= 0Z then ()
  else match l with
    | [] -> ()
    | v :: rest -> let k = w :: rest in years_put r (i - 1Z) w rest n all; unknown_past_def r l; known_years_def r l; wet_years_def r l; year_sum_def r l; spread_sum_def r l n all; unknown_past_def r k; known_years_def r k; wet_years_def r k; year_sum_def r k; spread_sum_def r k n all
let rec (years_arranged @ total) (r : rain_asked) (places : t list) (l : window list) (n : t) (all : t) :
    {u : unit | let m = arranged places l in unknown_past r m === unknown_past r l && known_years r m = known_years r l && wet_years r m = wet_years r l && year_sum r m = year_sum r l && spread_sum r m n all = spread_sum r l n all} =
  arranged_def places l;
  match l with
  | [] -> ()
  | w :: rest ->
    (match places with
      | [] -> ()
      | i :: later_ ->
        let q = arranged later_ rest in years_arranged r later_ rest n all; years_put r i w q n all; let a = w :: q in unknown_past_def r a; unknown_past_def r l; known_years_def r a; known_years_def r l; wet_years_def r a; wet_years_def r l; year_sum_def r a; year_sum_def r l;
        spread_sum_def r a n all; spread_sum_def r l n all)
(* What is worked out for a window needs the cells and the days, and not the past windows. *)
let rec (years_alone @ total) (r : rain_asked) (q : {q : rain_asked | q.cells === r.cells && q.days === r.days}) (l : window list) (n : t) (all : t) :
    {u : unit | unknown_past q l === unknown_past r l && known_years q l = known_years r l && wet_years q l = wet_years r l && year_sum q l = year_sum r l && spread_sum q l n all = spread_sum r l n all} =
  unknown_past_def q l; unknown_past_def r l; known_years_def q l; known_years_def r l; wet_years_def q l; wet_years_def r l; year_sum_def q l; year_sum_def r l; spread_sum_def q l n all; spread_sum_def r l n all;
  match l with [] -> () | w :: rest -> years_alone r q rest n all; is_unknown_def r w; is_unknown_def q w; rain_in_all_def r w; rain_in_all_def q w
(* The figures of a question whose parts are sound, which holds for a single cell too. *)
let (figures_in_order @ total) (places : t list) (r : {r : rain_asked | is_sound_rain r}) :
    {u : unit | let q = years_in_order places r in is_sound_rain q && Rain_spec.rain_figures q === Rain_spec.rain_figures r && is_level q === is_level r} =
  let q = years_in_order places r in years_in_order_def places r; is_sound_rain_def r; is_sound_rain_def q; bad_arranged places r.past; arranged_amount places r.past;
  let a = Some 0Z :: Rain_spec.rain_figures r in let b = Some 0Z :: Rain_spec.rain_figures q in rain_right r; rain_right q; Common_laws.begins_told (Rain_spec.rain_figures r); Common_laws.begins_told (Rain_spec.rain_figures q);
  says_rain_def r a; says_rain_def q a; let l = r.past in let k = q.past in let n = amount_of l in let all = year_sum r l in years_arranged r places l n all; years_alone r q k n all; spread_is r l; spread_is q k;
  reason_def r; reason_def q; is_level_def r; is_level_def q; reason_level_def r; reason_level_def q; divisor_def r; divisor_def q; is_unknown_def r r.season; is_unknown_def q r.season; rain_in_all_def r r.season; rain_in_all_def q r.season;
  (match value_in a with Some k -> is_score_of_def r k; is_score_of_def q k | None -> ()); value_in_def a; rain_one q a b
let (order_of_years @ total) (places : t list) (r : {r : rain_asked | is_even (Rain r)}) : {u : unit | reply_to (Rain (years_in_order places r)) === reply_to (Rain r)} =
  let q = years_in_order places r in let n = Rain r in let m = Rain q in years_in_order_def places r; is_even_def n; is_even_def m; rain_checks_def r; rain_checks_def q; bad_arranged places r.past; arranged_amount places r.past;
  replied n; replied m; Question_spec.answer_def n; Question_spec.answer_def m; refused_is n; refused_is m; checks_of_def n; checks_of_def m; is_sound_def n; Question_spec.figures_def n; Question_spec.figures_def m;
  if Range_spec.refusal_of n = 0Z then figures_in_order places r else ()
