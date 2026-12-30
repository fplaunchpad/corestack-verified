(* What a reader expects of the two answers, in plain comparisons, for lists of any length that is not refused. The laws speak of the answer to a question. The three
   that compare two scores, and the one that asks for each cell alone, rest on what Lean proves about the index, which stands as an argument here, as in one_laws.ml. *)
open Bigint
open Word_spec
open Asked_spec
open Asking_spec
open Plain
open Plain_range
open Plain_rain
open Plain_gamma
open Plain_area
open Range_laws
open Limits_laws
open Rule_plain

let[@def] value_in (a : t option list) : t option = match a with _ :: v :: _ -> v | _ -> None
let[@def] reason_in (a : t option list) : t = match a with _ :: _ :: Some why :: _ -> why | _ -> -1Z
let[@def] weight_in (a : t option list) : t = match a with _ :: _ :: _ :: Some k :: _ -> k | _ -> -1Z
let[@def] marks_in (a : t option list) : t option list = match a with _ :: _ :: _ :: _ :: l -> l | _ -> []
let[@def] is_asked (n : ask) : bool = Common_plain.first_reason (Plain_limits.checks_for n) = 0Z
let[@def] has_score (r : rain_asked) : bool = is_asked (Score r) && reason_in (Question_spec.answer (Score r)) = 0Z

let (asked_is @ total) (n : {n : ask | is_asked n}) : {u : unit | is_accepted n && says n (Question_spec.answer n) && gives (Question_spec.answer n) 0Z 0Z} =
  let a = Question_spec.answer n in is_asked_def n; limits_are n; Rule_laws.answer_right n; right_for_def n a; Common_plain.ends_right_def true (Plain_limits.checks_for n) (says n a) a
let (score_is @ total) (r : {r : rain_asked | is_asked (Score r)}) : {u : unit | let a = Question_spec.answer (Score r) in is_measured r && is_told r (value_in a) (reason_in a)} =
  let n = Score r in let a = Question_spec.answer n in asked_is n; is_accepted_def n; says_def n a; says_score_def r a; value_in_def a; reason_in_def a

(* {1 Which reason, exactly when} *)

let rec (known_is @ total) (r : rain_asked) (l : window list) : {u : unit | known_years r l <= amount_of l && unknown_past r l === (known_years r l < amount_of l)} =
  known_years_def r l; unknown_past_def r l; amount_of_def l; match l with [] -> () | _ :: rest -> known_is r rest
(* Reasons 1 to 3 in numbers of years. An answer without one of the first four reasons has a score or the reason 5. *)
let (reasons_are @ total) (r : {r : rain_asked | is_asked (Score r)}) :
    {u : unit | let why = reason_in (Question_spec.answer (Score r)) in let lost = is_unknown r r.season in let years = amount_of r.past in let known = known_years r r.past in let wet_ = wet_years r r.past in
      (why = 1Z) === lost && (why = 2Z) === (not lost && known < years) && (why = 3Z) === (not lost && known = years && wet_ < r.least_years) && (why = 4Z || why = 0Z || why = 5Z) === (not lost && known = years && r.least_years <= wet_)
      && (match value_in (Question_spec.answer (Score r)) with Some _ -> why = 0Z | None -> why <> 0Z)} =
  let a = Question_spec.answer (Score r) in score_is r; is_told_def r (value_in a) (reason_in a); reason_known_def r; known_is r r.past
(* Reason 4: each past total is 0 or the largest one. *)
let[@def] rec each_dry_or (l : t list) (p : t) : bool = match l with [] -> true | v :: r -> (v = 0Z || v = p) && each_dry_or r p
let[@def] rec largest (l : t list) : t = match l with [] -> 0Z | v :: r -> let m = largest r in if m < v then v else m
let rec (each_is @ total) (r : rain_asked) (l : window list) (p : t) : {u : unit | dry_or_like r l p === each_dry_or (past_rains r l) p} =
  dry_or_like_def r l p; past_rains_def r l; each_dry_or_def (past_rains r l) p; match l with [] -> () | _ :: rest -> each_is r rest p
let rec (largest_is @ total) (l : t list) : {u : unit | largest l = Bounds_spec.most l} = largest_def l; Bounds_spec.most_def l; match l with [] -> () | v :: r -> largest_is r; Bounds_spec.larger_def v (Bounds_spec.most r)
let rec (none_wet @ total) (l : {l : t list | Gamma_laws.from_nothing l}) (p : t) : {u : unit | not (Bounds_spec.most l = 0Z) || (each_dry_or l p && Bounds_spec.wet_least l = 0Z)} =
  Gamma_laws.from_nothing_def l; Gamma_laws.dry_is l; each_dry_or_def l p; Bounds_spec.most_def l; match l with [] -> () | v :: r -> none_wet r p; Gamma_laws.dry_is r; Bounds_spec.larger_def v (Bounds_spec.most r)
let (reason_4_is @ total) (r : {r : rain_asked | is_asked (Score r)}) :
    {u : unit | let l = past_rains r r.past in (reason_in (Question_spec.answer (Score r)) = 4Z) === (not (is_unknown r r.season) && known_years r r.past = amount_of r.past && r.least_years <= wet_years r r.past && each_dry_or l (largest l))} =
  let a = Question_spec.answer (Score r) in score_is r; is_told_def r (value_in a) (reason_in a); reason_known_def r; known_is r r.past; is_measured_def r; is_sound_rain_def r; Gamma_laws.totals_in r r.past; let l = past_rains r r.past in
  Gamma_laws.alike_is r r.past; Gamma_laws.dry_is l; largest_is l; let p = Bounds_spec.most l in each_is r r.past p; none_wet l p; if 0Z < p then Gamma_laws.like_is r r.past p else ()

(* {1 More rain, a dry year more, and a common factor} *)

(* A score is an index of bounds_spec.ml. *)
let (index_is @ total) (r : {r : rain_asked | has_score r}) :
    {k : t | value_in (Question_spec.answer (Score r)) === Some k && is_measured r && reason_known r = 0Z
      && (let a = r.rain_scale.a in let b = r.rain_scale.b in let x = rain_in_all r r.season in let l = past_rains r r.past in Bounds_spec.is_question a b x l && Bounds_spec.is_answer a b x l k 0Z)} =
  has_score_def r; score_is r; let a = Question_spec.answer (Score r) in is_told_def r (value_in a) (reason_in a);
  match value_in a with Some k -> (if reason_known r = 0Z then Gamma_laws.premise_met r else ()); k | None -> 0Z

type more_from_lean = { more : (a : t) -> (b : t) -> (x : t) -> (y : t) -> (l : t list) -> (k : t) -> (m : t) -> {u : unit | Proved_spec.is_more a b x y l k m} @@ total }
type dry_from_lean = { dry : (a : t) -> (b : t) -> (x : t) -> (l : t list) -> (k : t) -> (m : t) -> {u : unit | Proved_spec.is_dry a b x l k m} @@ total }
type times_from_lean = { times : (a : t) -> (b : t) -> (x : t) -> (c : t) -> (l : t list) -> (k : t) -> (m : t) -> {u : unit | Proved_spec.is_times a b x c l k m} @@ total }

(* The same past totals and at least as much rain in the window. *)
let (more_rain @ total) (lean : more_from_lean) (r : {r : rain_asked | has_score r}) (q : {q : rain_asked | has_score q && past_rains q q.past === past_rains r r.past && q.rain_scale === r.rain_scale && rain_in_all r r.season <= rain_in_all q q.season}) :
    {u : unit | match value_in (Question_spec.answer (Score r)), value_in (Question_spec.answer (Score q)) with Some k, Some m -> k <= m | _ -> false} =
  let k = index_is r in let m = index_is q in let a = r.rain_scale.a in let b = r.rain_scale.b in let x = rain_in_all r r.season in let y = rain_in_all q q.season in let l = past_rains r r.past in
  lean.more a b x y l k m; Proved_spec.is_more_def a b x y l k m; Proved_spec.both_scored_def a b x l k y l m
(* The window [w] as one more past year in front of the others. By order_of_years of turned_laws.ml its place is of no account. *)
let[@def] with_year (w : window) (r : rain_asked) : rain_asked = { r with past = w :: r.past }
let rec (rains_alone @ total) (r : rain_asked) (q : {q : rain_asked | q.cells === r.cells && q.days === r.days}) (l : window list) : {u : unit | past_rains q l === past_rains r l} =
  past_rains_def q l; past_rains_def r l; match l with [] -> () | w :: rest -> rain_in_all_def q w; rain_in_all_def r w; rains_alone r q rest
let (one_dry_year @ total) (lean : dry_from_lean) (w : window) (r : {r : rain_asked | has_score r && rain_in_all r w = 0Z && has_score (with_year w r)}) :
    {u : unit | match value_in (Question_spec.answer (Score r)), value_in (Question_spec.answer (Score (with_year w r))) with Some k, Some m -> k <= m | _ -> false} =
  let q = with_year w r in with_year_def w r; let k = index_is r in let m = index_is q in let a = r.rain_scale.a in let b = r.rain_scale.b in let x = rain_in_all r r.season in let l = past_rains r r.past in
  rain_in_all_def r r.season; rain_in_all_def q r.season; rain_in_all_def r w; rain_in_all_def q w; past_rains_def q (w :: r.past); rains_alone r q r.past; lean.dry a b x l k m; Proved_spec.is_dry_def a b x l k m; Proved_spec.both_scored_def a b x l k x (0Z :: l) m

(* [c] times as much rain in each cell on each day. *)
let[@def] rec all_values (c : t) (l : t option list) : t option list = match l with [] -> [] | v :: r -> (match v with Some v -> Some (c * v) | None -> None) :: all_values c r
let[@def] rec days_times (c : t) (l : day_rain list) : day_rain list = match l with [] -> [] | d :: r -> { day = d.day; rain = all_values c d.rain } :: days_times c r
let[@def] rain_times (c : t) (r : rain_asked) : rain_asked = { r with days = days_times c r.days }
let rec (weighed_times @ total) (c : t) (cells : t list) (l : t option list) : {u : unit | weighed cells (all_values c l) = c * weighed cells l} =
  let m = all_values c l in all_values_def c l; weighed_def cells l; weighed_def cells m; match cells, l with w :: k, v :: r -> weighed_times c k r; (match v with Some v -> let _ : {o : unit | c * v * w = c * (v * w)} = () in () | None -> ()) | _ -> ()
let rec (fallen_times @ total) (c : t) (k : t) (cells : t list) (l : day_rain list) : {u : unit | fallen k cells (days_times c l) = c * fallen k cells l} =
  let m = days_times c l in days_times_def c l; fallen_def k cells l; fallen_def k cells m; rain_on_def k l; rain_on_def k m;
  match l with [] -> () | d :: r -> weighed_times c cells d.rain; fallen_times c k cells r; let s = days_times c r in fallen_def k cells r; fallen_def k cells s
let rec (all_fallen_times @ total) (c : t) (first_ : t) (stop : t) (cells : t list) (l : day_rain list) : {u : unit | all_fallen first_ stop cells (days_times c l) = c * all_fallen first_ stop cells l} =
  let m = days_times c l in all_fallen_def first_ stop cells l; all_fallen_def first_ stop cells m; if first_ < stop then begin fallen_times c first_ cells l; all_fallen_times c (first_ + 1Z) stop cells l end else ()
[@@decreases if first_ < stop then stop - first_ else 0Z]
let rec (rains_times @ total) (c : t) (r : rain_asked) (l : window list) : {u : unit | past_rains (rain_times c r) l === Proved_spec.all_times c (past_rains r l)} =
  let q = rain_times c r in rain_times_def c r; past_rains_def q l; past_rains_def r l; Proved_spec.all_times_def c (past_rains r l); match l with [] -> () | w :: rest -> rains_times c r rest; rain_in_all_def q w; rain_in_all_def r w; all_fallen_times c w.from w.behind r.cells r.days
let (common_factor @ total) (lean : times_from_lean) (c : {c : t | 1Z <= c}) (r : {r : rain_asked | has_score r && has_score (rain_times c r)}) :
    {u : unit | value_in (Question_spec.answer (Score (rain_times c r))) === value_in (Question_spec.answer (Score r))} =
  let q = rain_times c r in rain_times_def c r; let k = index_is r in let m = index_is q in let a = r.rain_scale.a in let b = r.rain_scale.b in let x = rain_in_all r r.season in let l = past_rains r r.past in
  rains_times c r r.past; rain_in_all_def q r.season; rain_in_all_def r r.season; all_fallen_times c r.season.from r.season.behind r.cells r.days; lean.times a b x c l k m; Proved_spec.is_times_def a b x c l k m; Proved_spec.both_scored_def a b x l k (c * x) (Proved_spec.all_times c l) m

(* {1 The area} *)

let[@def] rec weight_sum (l : t list) : t = match l with [] -> 0Z | w :: r -> w + weight_sum r
let (area_is @ total) (q : {q : cells_asked | is_asked (Area q)}) : {u : unit | is_measured q.each && 1Z <= q.fine && q.fine <= 1_000Z && says_area q (Question_spec.answer (Area q))} =
  let n = Area q in asked_is n; is_accepted_def n; says_def n (Question_spec.answer n)
(* The values of each cell in their places are right for section 2 with this cell alone. *)
let (cells_have_theirs @ total) (q : {q : cells_asked | is_asked (Area q)}) : {u : unit | cells_told q q.each.days q.each.cells 0Z (marks_in (Question_spec.answer (Area q)))} = let a = Question_spec.answer (Area q) in area_is q; says_area_def q a; marks_in_def a
let rec (weights_within @ total) (q : cells_asked) (days : day_rain list) (cells : {c : t list | not (bad_weight c)}) (i : t) (l : {l : t option list | cells_told q days cells i l}) :
    {u : unit | let k = weight_told cells l in 0Z <= k && k <= weight_sum cells && (k = weight_sum cells) === not (lacking_in l)} =
  bad_weight_def cells; cells_told_def q days cells i l; weight_told_def cells l; weight_sum_def cells; lacking_in_def l;
  match cells, l with w :: c, _ :: Some _ :: r -> off_def 1Z w 1_000_000_000Z; weights_within q days c (i + 1Z) r | _ -> ()
(* The weight behind an answer is at most that of all cells, and with [short] = none a mean has all of them behind it. No mean is given when a cell has the reason 5. *)
let (weight_behind @ total) (q : {q : cells_asked | is_asked (Area q)}) :
    {u : unit | let a = Question_spec.answer (Area q) in let all = weight_sum q.each.cells in 0Z <= weight_in a && weight_in a <= all
      && (match value_in a with Some _ -> reason_in a = 0Z && 1Z <= weight_in a && (not q.all_needed || weight_in a = all) && not (undecided_in (marks_in a)) | None -> reason_in a = 3Z || (reason_in a = 1Z && weight_in a = 0Z) || (reason_in a = 2Z && q.all_needed && weight_in a < all))} =
  let a = Question_spec.answer (Area q) in area_is q; is_measured_def q.each; says_area_def q a; marks_in_def a; value_in_def a; reason_in_def a; weight_in_def a; weights_within q q.each.days q.each.cells 0Z (marks_in a)
(* Which reason an area has, exactly when: 3 when some cell has the reason 5, else 1 when no cell has a score, else 2 when each has to have one and some cell has none. *)
let (area_reasons_are @ total) (q : {q : cells_asked | is_asked (Area q)}) :
    {u : unit | let a = Question_spec.answer (Area q) in let why = reason_in a in let k = weight_in a in let all = weight_sum q.each.cells in let left_open = undecided_in (marks_in a) in
      (why = 3Z) === left_open && (why = 1Z) === (not left_open && k = 0Z) && (why = 2Z) === (not left_open && 1Z <= k && q.all_needed && k < all) && (why = 0Z) === (not left_open && 1Z <= k && (not q.all_needed || k = all))} =
  let a = Question_spec.answer (Area q) in area_is q; weight_behind q; says_area_def q a; marks_in_def a; reason_in_def a; value_in_def a; weight_in_def a
(* The mean from the scores and the weights as they are: the sum of weight times score, divided by the sum of the weights of the cells with a score. Twice this quotient, in
   steps of the answer, is from 2 m - 1 on and below 2 m + 1, so that a half goes up. *)
let[@def] rec sum_of_points (cells : t list) (l : t option list) : t = match cells, l with w :: c, v :: _ :: r -> (match v with Some v -> w * v | None -> 0Z) + sum_of_points c r | _ -> 0Z
let[@def] rec sum_with_score (cells : t list) (l : t option list) : t = match cells, l with w :: c, v :: _ :: r -> (match v with Some _ -> w | None -> 0Z) + sum_with_score c r | _ -> 0Z
let rec (sums_are @ total) (cells : t list) (l : t option list) : {u : unit | sum_of_points cells l = weighed_scores cells l && sum_with_score cells l = weight_told cells l} =
  sum_of_points_def cells l; sum_with_score_def cells l; weighed_scores_def cells l; weight_told_def cells l; match cells, l with _ :: c, _ :: _ :: r -> sums_are c r | _ -> ()
let (mean_is @ total) (q : {q : cells_asked | is_asked (Area q)}) :
    {u : unit | let a = Question_spec.answer (Area q) in let s = sum_of_points q.each.cells (marks_in a) * q.each.rain_scale.a in let k = sum_with_score q.each.cells (marks_in a) in let g = k * q.fine * q.each.rain_scale.b in
      weight_in a = k && (match value_in a with Some m -> 2Z * (m * g) - g <= 2Z * s && 2Z * s < 2Z * (m * g) + g | None -> true)} =
  let a = Question_spec.answer (Area q) in let cells = q.each.cells in let l = marks_in a in area_is q; says_area_def q a; marks_in_def a; value_in_def a; weight_in_def a; sums_are cells l;
  match value_in a with Some m -> is_nearest_def (weighed_scores cells l * q.each.rain_scale.a) (weight_told cells l * q.fine * q.each.rain_scale.b) m | None -> ()
(* With each score from [low] to [high] the mean is at most half of 1 / [b] outside, times the scale: rounding does no more. *)
let[@def] rec marks_between (l : t option list) (low : t) (high : t) : bool = match l with v :: _ :: r -> (match v with Some v -> low <= v && v <= high | None -> true) && marks_between r low high | _ -> true
let (one_between @ total) (w : {w : t | 0Z <= w}) (low : t) (v : {v : t | low <= v}) (high : {h : t | v <= h}) (k : t) : {u : unit | low * w <= v * w && v * w <= high * w && low * (k + w) = low * k + low * w && high * (k + w) = high * k + high * w} =
  let _ : {u : unit | 0Z <= (v - low) * w} = () in let _ : {u : unit | 0Z <= (high - v) * w} = () in ()
let rec (sum_between @ total) (cells : {c : t list | not (bad_weight c)}) (l : t option list) (low : t) (high : {h : t | marks_between l low h}) : {u : unit | let s = weighed_scores cells l in let k = weight_told cells l in low * k <= s && s <= high * k} =
  bad_weight_def cells; weighed_scores_def cells l; weight_told_def cells l; marks_between_def l low high;
  match cells, l with w :: c, v :: _ :: r -> off_def 1Z w 1_000_000_000Z; sum_between c r low high; (match v with Some v -> one_between w low v high (weight_told c r) | None -> ()) | _ -> ()
let (cut_weight @ total) (k : {k : t | 0Z < k}) (p : t) (q : t) : {u : unit | (k * p < k * q) === (p < q) && (k * p <= k * q) === (p <= q)} =
  if p < q then (let _ : {u : unit | 0Z < k * (q - p)} = () in ()) else if q < p then (let _ : {u : unit | 0Z < k * (p - q)} = () in ()) else ()
let (mean_between @ total) (q : {q : cells_asked | is_asked (Area q)}) (low : t) (high : {h : t | marks_between (marks_in (Question_spec.answer (Area q))) low h}) :
    {u : unit | let g = q.fine * q.each.rain_scale.b in let a = q.each.rain_scale.a in match value_in (Question_spec.answer (Area q)) with Some m -> 2Z * low * a < (2Z * m + 1Z) * g && (2Z * m - 1Z) * g <= 2Z * high * a | None -> true} =
  let a = Question_spec.answer (Area q) in area_is q; is_measured_def q.each; is_sound_rain_def q.each; says_area_def q a; marks_in_def a; value_in_def a; let l = marks_in a in let cells = q.each.cells in sum_between cells l low high;
  match value_in a with
  | None -> ()
  | Some m ->
    let k = weight_told cells l in let s = weighed_scores cells l in let sa = q.each.rain_scale.a in let sb = q.each.rain_scale.b in let g = q.fine * sb in is_nearest_def (s * sa) (k * q.fine * sb) m;
    let _ : {u : unit | k * q.fine * sb = k * g} = () in Score_laws.scaled_order (low * k) s sa; Score_laws.scaled_order s (high * k) sa;
    let _ : {u : unit | low * k * sa = k * (low * sa) && high * k * sa = k * (high * sa)} = () in let _ : {u : unit | m * (k * g) = k * (m * g)} = () in
    let _ : {u : unit | k * (2Z * low * sa) = 2Z * (k * (low * sa)) && k * (2Z * high * sa) = 2Z * (k * (high * sa))} = () in let _ : {u : unit | k * ((2Z * m + 1Z) * g) = 2Z * (k * (m * g)) + k * g && k * ((2Z * m - 1Z) * g) = 2Z * (k * (m * g)) - k * g} = () in
    cut_weight k (2Z * low * sa) ((2Z * m + 1Z) * g); cut_weight k ((2Z * m - 1Z) * g) (2Z * high * sa)

(* {1 Each cell alone}  The score and the reason of a cell are those that the program gives to the question of section 2 about this cell only, with the weight 1 and the
   scale [fine] / 1. That question is not refused when the one about the area is not. *)

let[@def] same_alone (q : cells_asked) (i : t) (v : t option) (why : t) : bool =
  let a = Question_spec.answer (Score (Plain_cells.cell_asked q q.each.days i)) in (match v, value_in a with Some v, Some k -> v = k | None, None -> true | _ -> false) && why = reason_in a
let[@def] rec each_alone (q : cells_asked) (cells : t list) (i : t) (l : t option list) : bool =
  match cells, l with [], [] -> true | _ :: c, v :: Some why :: r -> same_alone q i v why && each_alone q c (i + 1Z) r | _ -> false
let rec (as_many_days @ total) (i : t) (l : day_rain list) : {u : unit | amount_of (Plain_cells.only_cell i l) = amount_of l} =
  let m = Plain_cells.only_cell i l in Plain_cells.only_cell_def i l; amount_of_def l; amount_of_def m; match l with [] -> () | _ :: r -> as_many_days i r
let (no_check_holds @ total) (r : rain_asked) :
    {u : unit | (Common_plain.first_reason (rain_checks r) = 0Z)
      === (match rain_checks r with [ a; b; c; d; e; f; g ] -> not (a.Common_plain.holds_ || b.Common_plain.holds_ || c.Common_plain.holds_ || d.Common_plain.holds_ || e.Common_plain.holds_ || f.Common_plain.holds_ || g.Common_plain.holds_) | _ -> false)} =
  rain_checks_def r;
  match rain_checks r with
  | [ a; b; c; d; e; f; g ] ->
    Common_plain.first_reason_def [ a; b; c; d; e; f; g ]; Common_plain.first_reason_def [ b; c; d; e; f; g ]; Common_plain.first_reason_def [ c; d; e; f; g ]; Common_plain.first_reason_def [ d; e; f; g ]; Common_plain.first_reason_def [ e; f; g ]; Common_plain.first_reason_def [ f; g ]; Common_plain.first_reason_def [ g ]; Common_plain.first_reason_def []
  | _ -> ()
let (cell_is_asked @ total) (q : {q : cells_asked | is_asked (Area q)}) (i : t) : {u : unit | is_asked (Score (Plain_cells.cell_asked q q.each.days i))} =
  let days = q.each.days in let r = Plain_cells.cell_asked q days i in is_asked_def (Score r); is_asked_def (Area q); Plain_limits.checks_for_def (Score r); limits_are (Area q); Limits_spec.refusal_of_def (Area q); rain_refused q.each; area_is q;
  is_measured_def q.each; Area_laws.cell_measured q days i; is_measured_def r; is_sound_rain_def r; no_check_holds q.each; no_check_holds r; rain_checks_def q.each; rain_checks_def r; Plain_cells.cell_asked_def q days i; as_many_days i days; Cells_laws.cell_sound q days i;
  amount_of_def [ 1Z ]; amount_of_def ([] : t list); off_def 1Z 1Z 1_000Z; off_def 1Z (amount_of r.past) 200Z; bad_scale_def r.rain_scale; off_def 1Z q.fine 1_000_000_000Z; off_def 1Z 1Z 1_000_000_000Z; starts_are (-1Z) (days_in r.days)
let rec (alone_from @ total) (lean : One_laws.from_lean) (q : {q : cells_asked | is_asked (Area q)}) (cells : t list) (i : t) (l : {l : t option list | cells_told q q.each.days cells i l}) : {u : unit | each_alone q cells i l} =
  let days = q.each.days in cells_told_def q days cells i l; each_alone_def q cells i l;
  match cells, l with
  | _ :: c, v :: Some why :: r ->
    let p = Plain_cells.cell_asked q days i in let a = Question_spec.answer (Score p) in cell_is_asked q i; score_is p; One_laws.told_one lean p v why (value_in a) (reason_in a); same_alone_def q i v why; alone_from lean q c (i + 1Z) r
  | _ -> ()
let (cells_are_alone @ total) (lean : One_laws.from_lean) (q : {q : cells_asked | is_asked (Area q)}) : {u : unit | each_alone q q.each.cells 0Z (marks_in (Question_spec.answer (Area q)))} =
  cells_have_theirs q; alone_from lean q q.each.cells 0Z (marks_in (Question_spec.answer (Area q)))

(* {1 Steps for the laws whose proofs stand in the contract of build.sh} *)

(* The name of the first check that holds, one after the other. *)
let (first_name @ total) (r : rain_asked) :
    {u : unit | match rain_checks r with
      | [ a; b; c; d; e; f; g ] ->
        Common_plain.first_reason [ a; b; c; d; e; f; g ] = (if a.Common_plain.holds_ then a.Common_plain.code else if b.Common_plain.holds_ then b.Common_plain.code else if c.Common_plain.holds_ then c.Common_plain.code else if d.Common_plain.holds_ then d.Common_plain.code
          else if e.Common_plain.holds_ then e.Common_plain.code else if f.Common_plain.holds_ then f.Common_plain.code else if g.Common_plain.holds_ then g.Common_plain.code else 0Z)
      | _ -> true} =
  match rain_checks r with
  | [ a; b; c; d; e; f; g ] ->
    Common_plain.first_reason_def [ a; b; c; d; e; f; g ]; Common_plain.first_reason_def [ b; c; d; e; f; g ]; Common_plain.first_reason_def [ c; d; e; f; g ]; Common_plain.first_reason_def [ d; e; f; g ]; Common_plain.first_reason_def [ e; f; g ];
    Common_plain.first_reason_def [ f; g ]; Common_plain.first_reason_def [ g ]; Common_plain.first_reason_def []
  | _ -> ()
let (name_behind @ total) (r : rain_asked) (c : Common_plain.check) :
    {u : unit | let one = Common_plain.first_reason (rain_checks r) in Common_plain.first_reason (and_then (rain_checks r) [ c ]) = (if one <> 0Z then one else if c.Common_plain.holds_ then c.Common_plain.code else 0Z)} =
  rain_named r; reason_behind (rain_checks r) [ c ]; Common_plain.first_reason_def [ c ]; Common_plain.first_reason_def []
(* The days up to [cut] and those from there on. *)
let rec (parts_add @ total) (first_ : t) (cut : {c : t | first_ <= c}) (stop : {s : t | cut <= s}) (cells : t list) (l : day_rain list) :
    {u : unit | all_fallen first_ stop cells l = all_fallen first_ cut cells l + all_fallen cut stop cells l && some_lost first_ stop cells l === (some_lost first_ cut cells l || some_lost cut stop cells l)} =
  all_fallen_def first_ stop cells l; all_fallen_def first_ cut cells l; some_lost_def first_ stop cells l; some_lost_def first_ cut cells l; if first_ < cut then parts_add (first_ + 1Z) cut stop cells l else ()
[@@decreases cut - first_]
(* A window of one day, which is the only one of the list. *)
let (one_day_is @ total) (r : rain_asked) (d : t) (c : t list) (n : t option list) :
    {u : unit | let one = { from = d; behind = d + 1Z } in let q = { r with cells = c; days = [ { day = d; rain = n } ] } in is_unknown q one === some_unknown c n && rain_in_all q one = weighed c n} =
  let e = d + 1Z in let one = { from = d; behind = e } in let l = [ { day = d; rain = n } ] in let q = { r with cells = c; days = l } in rain_in_all_def q one; is_unknown_def q one;
  all_fallen_def d e c l; all_fallen_def e e c l; some_lost_def d e c l; some_lost_def e e c l; fallen_def d c l; is_lost_def d c l; rain_on_def d l
