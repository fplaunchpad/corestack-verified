(* Section 3: the answer of figure_spec.ml is right by figure_plain.ml, and no other is. *)
open Bigint
open Word_spec
open Cell_spec
open Window_spec
open Figure_spec
open Plain
open Common_plain
open Figure_plain
open Common_laws
open Rank_laws

(* {1 The values}  [x] is the bar of the second statement for the limit [lim]. *)

let[@def] same_bar (x : bar) (lim : limit) : bool = match lim with Free -> x.free | Above d -> not x.free && x.twice = d | Gone _ -> false
let (counts_is @ total) (x : bar) (lim : {lim : limit | same_bar x lim}) (v : t) : {u : unit | counts x v === is_kept lim v} = same_bar_def x lim; counts_def x v; is_kept_def lim v
let rec (all_of_up @ total) (l : t option list) : {u : unit | 0Z <= all_of l} = all_of_def l; match l with [] -> () | _ :: r -> all_of_up r
let rec (values_are @ total) (w : word list) : {u : unit | are_values w === not (some_odd w) && (some_odd w || amount w = all_of (values_of w))} =
  are_values_def w; some_odd_def w; amount_def w; values_of_def w; all_of_def (values_of w); match w with [] -> () | _ :: r -> values_are r
let rec (within_is @ total) (w : {w : word list | not (some_odd w)}) (low : t) (high : t) : {u : unit | all_within low high (known_values (values_of w)) === not (some_outside w low high)} =
  some_odd_def w; values_of_def w; let l = values_of w in known_values_def l; all_within_def low high (known_values l); some_outside_def w low high;
  match w with [] -> () | v :: r -> within_is r low high; (match v with Word (Some x) -> range_is low x high | _ -> ())
let rec (folds_are @ total) (x : bar) (lim : {lim : limit | same_bar x lim}) (y : t) (w : {w : word list | not (some_odd w)}) :
    {u : unit | let known = known_values (values_of w) in let l = kept_values lim known in there w = long_ known && counted x w = long_ l && added x w = total l && below x y w = less y l && beyond x y w = more y l} =
  some_odd_def w; values_of_def w; let g = values_of w in known_values_def g; let known = known_values g in let l = kept_values lim known in kept_values_def lim known;
  there_def w; counted_def x w; added_def x w; below_def x y w; beyond_def x y w; long__def known; long__def l; total_def l; less_def y l; more_def y l;
  match w with [] -> () | v :: r -> folds_are x lim y r; (match v with Word (Some v) -> counts_is x lim v; flag_def (counts x v); flag_def (counts x v && v < y); flag_def (counts x v && y < v) | _ -> ())

(* {1 Ranks} *)

let (rank_is @ total) (x : bar) (lim : {lim : limit | same_bar x lim}) (all : {w : word list | not (some_odd w)}) (j : t) (y : t) : {u : unit | has_rank x all j y === ranked (kept_values lim (known_values (values_of all))) j y} =
  has_rank_def x all j y; folds_are x lim y all; ranked_def (kept_values lim (known_values (values_of all))) j y
(* When one of the numbers in [w] has the rank, the search finds one. *)
let rec (found_rank @ total) (x : bar) (lim : {lim : limit | same_bar x lim}) (all : word list) (j : t) (w : {w : word list | not (some_odd w)}) (y : {y : t | has_rank x all j y && 1Z <= equal_to y (kept_values lim (known_values (values_of w)))}) :
    {u : unit | has_rank x all j (of_rank x all j w)} =
  some_odd_def w; values_of_def w; let g = values_of w in known_values_def g; let l = kept_values lim (known_values g) in kept_values_def lim (known_values g); of_rank_def x all j w; equal_to_def y l;
  match w with [] -> () | v :: r -> (match v with Word (Some v) -> counts_is x lim v; if counts x v && has_rank x all j v then () else found_rank x lim all j r y | _ -> found_rank x lim all j r y)
let (rank_told @ total) (x : bar) (lim : {lim : limit | same_bar x lim}) (w : {w : word list | not (some_odd w)}) (j : t) (y : {y : t | ranked (kept_values lim (known_values (values_of w))) j y}) : {u : unit | of_rank x w j w = y} =
  let l = kept_values lim (known_values (values_of w)) in rank_is x lim w j y; ranked_there l j y; found_rank x lim w j w y; rank_is x lim w j (of_rank x w j w); one_ranked l j y (of_rank x w j w)

(* {1 Quotients} *)

let (double_nearest @ total) (p : t) (q : {q : t | 0Z < q}) (r : {r : t | is_nearest p q r}) : {u : unit | is_nearest (2Z * p) (2Z * q) r} =
  is_nearest_def p q r; is_nearest_def (2Z * p) (2Z * q) r; let _ : {u : unit | r * (2Z * q) = 2Z * (r * q)} = () in ()
let (above_0 @ total) (a : {a : t | 1Z <= a}) (b : {b : t | 1Z <= b}) : {u : unit | 1Z <= a * b} = let _ : {u : unit | a * b = (a - 1Z) * b + b && 0Z <= (a - 1Z) * b} = () in ()
let (scaled_is @ total) (a : t) (b : {b : t | 1Z <= b}) (e : {e : exact | 1Z <= e.under}) : {u : unit | is_nearest (e.over_ * a) (e.under * b) (scaled a b e)} =
  scaled_def a b e; above_0 e.under b; Place_laws.nearest_is (e.over_ * a) (e.under * b)

(* The two places of a percentile. *)
let (ranks_are @ total) (k : {k : t | 1Z <= k}) (p : {p : t | 0Z <= p && p <= 100Z}) :
    {u : unit | let q = k * p / 100Z in let i = lower_rank k p in let j = upper_rank k p in 1Z <= i && i <= j && j <= k
      && (if k * p mod 100Z = 0Z then (if p = 0Z then i = 1Z && j = 1Z else if p = 100Z then i = k && j = k else i = q && j = q + 1Z) else i = q + 1Z && j = q + 1Z)} =
  lower_rank_def k p; upper_rank_def k p; let _ : {u : unit | let n = k * p in 0Z <= n && (p = 0Z || k <= n) && (p = 100Z || n <= 100Z * k - k)} = () in ()
let (percentile_told @ total) (p : {p : t | 0Z <= p && p <= 100Z}) (l : {l : t list | 1Z <= long_ l}) :
    {u : unit | let k = long_ l in let s = in_order l in let e = percentile p k s in let x = number_in s (lower_rank k p) in let y = number_in s (upper_rank k p) in
      (e.under = 1Z && x = e.over_ && y = e.over_) || (e.under = 2Z && x + y = e.over_)} =
  let k = long_ l in percentile_def p k (in_order l); ranks_are k p

let (result_told @ total) (l : word list) (x : bar) (q : asked) (given : {g : t option list | let w = words_from l 12Z in not (some_odd w) && g === values_of w && same_bar x q.above && 1Z <= counted x w
      && q.what = number_at l 1Z && 0Z <= q.what && q.what <= 4Z && q.p = number_at l 2Z && (q.what <> 4Z || (0Z <= q.p && q.p <= 100Z)) && q.a = number_at l 9Z && q.b = number_at l 10Z && 1Z <= q.b}) :
    {u : unit | let k = kept_values q.above (known_values given) in is_result l x (scaled q.a q.b (figure_of q.what q.p k (sorted_for q k)))} =
  let w = words_from l 12Z in let k = kept_values q.above (known_values given) in let s = sorted_for q k in let e = figure_of q.what q.p k s in let r = scaled q.a q.b e in
  folds_are x q.above 0Z w; is_result_def l x r; figure_of_def q.what q.p k s; sorted_for_def q k; long__def k; let n = long_ k in
  (if q.what = 4Z then percentile_told q.p k else ()); scaled_is q.a q.b e;
  if q.what = 3Z then begin largest_ranked k; rank_told x q.above w n (largest k) end
  else if q.what = 4Z then begin
    ranks_are n q.p; let i = lower_rank n q.p in let j = upper_rank n q.p in place_is_rank k i; place_is_rank k j; rank_told x q.above w i (number_in s i); rank_told x q.above w j (number_in s j);
    if e.under = 1Z then double_nearest (e.over_ * q.a) (e.under * q.b) r else () end
  else ()

(* {1 The answer} *)

let (flag_choice @ total) (l : word list) (i : t) : {u : unit | is_flag l i === (is_number l i && is_choice (number_at l i))} = is_flag_def l i; is_choice_def (number_at l i); from_to_def 0Z (number_at l i) 1Z
let (limit_is @ total) (l : word list) (limit : {v : t option | word_at l 4Z === Word v && is_number l 5Z}) :
    {u : unit | match limit_of (number_at l 3Z) limit (number_at l 5Z) with
      | None -> not (limit_question l)
      | Some x -> limit_question l && is_limit x === not (outside (-2_000_000_000Z) (number_at l 4Z) 2_000_000_000Z)
        && (if is_mark l 4Z then x === Gone (number_at l 5Z) else same_bar { free = number_at l 3Z = 0Z; twice = number_at l 4Z } x)} =
  let how = number_at l 3Z in let why = number_at l 5Z in limit_of_def how limit why; limit_question_def l; word_told l 4Z; range_is 0Z why 3Z; from_to_def 1Z why 3Z; from_to_def 0Z why 3Z; range_is (-2_000_000_000Z) (number_at l 4Z) 2_000_000_000Z; from_to_def (-2_000_000_000Z) (number_at l 4Z) 2_000_000_000Z;
  match limit_of how limit why with None -> () | Some x -> is_limit_def x; same_bar_def { free = how = 0Z; twice = number_at l 4Z } x

(* What is known of the question that the words are. *)
let[@def] reads (l : word list) (r : reading) : bool @ ghost = ghost_ (
  let q = r.asked in let w = words_from l 12Z in
  r.given === values_of w && not (some_odd w) && all_of r.given = number_at l 11Z && is_asked q && q.what = number_at l 1Z && q.p = number_at l 2Z && q.no_image = number_at l 6Z && q.no_value = number_at l 7Z && q.none_kept = number_at l 8Z
  && q.a = number_at l 9Z && q.b = number_at l 10Z && is_limit q.above === not (outside (-2_000_000_000Z) (number_at l 4Z) 2_000_000_000Z)
  && (if is_mark l 4Z then q.above === Gone (number_at l 5Z) else same_bar { free = number_at l 3Z = 0Z; twice = number_at l 4Z } q.above))
let (read_told @ total) (l : word list) : {u : unit | match figure_read l with None -> not (figure_question l) | Some r -> figure_question l && reads l r} =
  figure_read_def l; figure_question_def l; words_from_def l 0Z; words_up l; amount_from l (if 12Z <= amount l then 12Z else 0Z); limit_question_def l;
  word_on l 0Z; word_on l 1Z; word_on l 2Z; word_on l 3Z; word_on l 4Z; word_on l 5Z; word_on l 6Z; word_on l 7Z; word_on l 8Z; word_on l 9Z; word_on l 10Z; word_on l 11Z; step_on l 4Z; word_told l 4Z;
  range_is 0Z (number_at l 1Z) 4Z; flag_choice l 6Z; flag_choice l 7Z; flag_choice l 8Z;
  match l with
  | _ :: Word (Some what) :: Word (Some p) :: Word (Some how) :: Word limit :: Word (Some why) :: Word (Some no_image) :: Word (Some no_value) :: Word (Some none_kept) :: Word (Some a) :: Word (Some b) :: Word (Some _) :: rest ->
    limit_is l limit; values_are rest;
    (match limit_of how limit why with None -> () | Some above -> let asked = { what; p; above; no_image; no_value; none_kept; a; b } in is_asked_def asked; reads_def l { asked; given = values_of rest })
  | _ -> ()

let (refusal_told @ total) (l : word list) (r : {r : reading | reads l r}) : {u : unit | figure_refusal r.asked (all_of r.given) (known_values r.given) = first_reason (figure_checks l)} =
  let q = r.asked in reads_def l r; let w = words_from l 12Z in figure_refusal_def q (all_of r.given) (known_values r.given); within_is w (-1_000_000_000Z) 1_000_000_000Z;
  range_is 0Z q.p 100Z; is_factor_def q.a; is_factor_def q.b; from_to_def 1Z q.a 100_000Z; from_to_def 1Z q.b 100_000Z; odd_scale_def l 9Z; figure_checks_def l;
  let c1 = { code = 13Z; holds_ = 10_001Z <= number_at l 11Z } in let c2 = { code = 15Z; holds_ = some_outside w (-1_000_000_000Z) 1_000_000_000Z || outside (-2_000_000_000Z) (number_at l 4Z) 2_000_000_000Z } in
  let c3 = { code = 16Z; holds_ = number_at l 1Z = 4Z && outside 0Z (number_at l 2Z) 100Z } in let c4 = { code = 17Z; holds_ = odd_scale l 9Z } in
  first_reason_def [ c1; c2; c3; c4 ]; first_reason_def [ c2; c3; c4 ]; first_reason_def [ c3; c4 ]; first_reason_def [ c4 ]; first_reason_def []

let rec (known_fewer @ total) (lim : limit) (l : t list) : {u : unit | 0Z <= long_ (kept_values lim l) && long_ (kept_values lim l) <= long_ l} =
  kept_values_def lim l; long__def l; long__def (kept_values lim l); match l with [] -> () | _ :: r -> known_fewer lim r
let (put_told @ total) (l : word list) (r : {r : reading | reads l r && figure_refusal r.asked (all_of r.given) (known_values r.given) = 0Z}) :
    {u : unit | let q = r.asked in let known = known_values r.given in let k = kept_values q.above known in figure_say l (Some 0Z :: figure_put q (all_of r.given) (long_ known) k (sorted_for q k))} =
  let q = r.asked in reads_def l r; is_asked_def q; from_to_def 0Z q.what 4Z; figure_refusal_def q (all_of r.given) (known_values r.given); from_to_def 0Z q.p 100Z; is_factor_def q.a; is_factor_def q.b; from_to_def 1Z q.a 100_000Z; from_to_def 1Z q.b 100_000Z;
  let w = words_from l 12Z in let x = { free = number_at l 3Z = 0Z; twice = number_at l 4Z } in let known = known_values r.given in let k = kept_values q.above known in let s = sorted_for q k in let n = all_of r.given in let a = Some 0Z :: figure_put q n (long_ known) k s in
  figure_put_def q n (long_ known) k s; figure_say_def l a; let why = reason_of n (long_ known) (long_ k) in reason_of_def n (long_ known) (long_ k); known_fewer q.above known;
  is_value_def (Some why) why; is_value_def (Some n) n; is_value_def (Some (long_ known)) (long_ known); is_value_def (Some (long_ k)) (long_ k); is_gone_def None; without_def q why; is_value_def (Some 0Z) 0Z; is_value_def (Some (number_at l 5Z)) (number_at l 5Z);
  if is_mark l 4Z then () else begin same_bar_def x q.above; folds_are x q.above 0Z w; if why = 0Z then result_told l x q r.given else () end

let (figure_told @ total) (l : word list) : {u : unit | figure_right l (figure_reply l)} =
  let a = figure_reply l in figure_right_def l a; figure_reply_def l; read_told l; ends_right_def (figure_question l) (figure_checks l) (figure_say l a) a; alone_told 2Z;
  match figure_read l with
  | None -> ()
  | Some r -> refusal_told l r; let q = r.asked in let known = known_values r.given in let why = figure_refusal q (all_of r.given) known in alone_told why;
    if why <> 0Z then () else begin put_told l r; let k = kept_values q.above known in begins_told (figure_put q (all_of r.given) (long_ known) k (sorted_for q k)) end

(* {1 No other answer} *)

let (value_same @ total) (v : t option) (w : t option) (x : {x : t | is_value v x && is_value w x}) : {u : unit | v === w} = is_value_def v x; is_value_def w x
let (gone_same @ total) (v : {v : t option | is_gone v}) (w : {w : t option | is_gone w}) : {u : unit | v === w} = is_gone_def v; is_gone_def w
let rec (counted_up @ total) (x : bar) (w : word list) : {u : unit | 0Z <= counted x w} = counted_def x w; match w with [] -> () | v :: r -> counted_up x r; (match v with Word (Some v) -> flag_def (counts x v) | _ -> ())
let (result_one @ total) (l : word list) (x : {x : bar | not (odd_scale l 9Z) && counted x (words_from l 12Z) <> 0Z}) (r : {r : t | is_result l x r}) (s : {s : t | is_result l x s}) : {u : unit | r = s} =
  is_result_def l x r; is_result_def l x s; odd_scale_def l 9Z; let w = words_from l 12Z in let a = number_at l 9Z in let b = number_at l 10Z in let k = counted x w in let what = number_at l 1Z in let p = number_at l 2Z in counted_up x w; above_0 k b;
  if what = 0Z then Place_laws.nearest_one (added x w * a) b r s else if what = 1Z then Place_laws.nearest_one (k * a) b r s else if what = 2Z then Place_laws.nearest_one (added x w * a) (k * b) r s
  else if what = 3Z then Place_laws.nearest_one (of_rank x w k w * a) b r s else Place_laws.nearest_one ((of_rank x w (lower_rank k p) w + of_rank x w (upper_rank k p) w) * a) (2Z * b) r s
let (say_one @ total) (l : {l : word list | not (odd_scale l 9Z)}) (a : {a : t option list | gives a 0Z 0Z && figure_say l a}) (b : {b : t option list | gives b 0Z 0Z && figure_say l b}) : {u : unit | a === b} =
  figure_say_def l a; figure_say_def l b; Window_laws.first_same a b; let w = words_from l 12Z in let x = { free = number_at l 3Z = 0Z; twice = number_at l 4Z } in
  match a, b with
  | [ _; v; why; images; known; kept ], [ _; v'; why'; images'; known'; kept' ] ->
    if is_mark l 4Z then begin gone_same v v'; value_same why why' (number_at l 5Z); gone_same images images'; gone_same known known'; gone_same kept kept' end
    else begin
      value_same images images' (number_at l 11Z); value_same known known' (there w); value_same kept kept' (counted x w);
      let reason = if number_at l 11Z = 0Z then 1Z else if there w = 0Z then 2Z else if counted x w = 0Z then 3Z else 0Z in value_same why why' reason;
      if reason = 0Z then (match v, v' with Some r, Some s -> result_one l x r s | _ -> ()) else if number_at l (5Z + reason) = 1Z then value_same v v' 0Z else gone_same v v' end
  | _ -> ()
let (figure_one @ total) (l : word list) (a : {a : t option list | figure_right l a}) (b : {b : t option list | figure_right l b}) : {u : unit | a === b} =
  figure_right_def l a; figure_right_def l b; let r = figure_checks l in figure_checks_def l; 
  ends_one (figure_question l) r a b (figure_say l a) (figure_say l b) (fun _ ->
    let w = words_from l 12Z in
    let c1 = { code = 13Z; holds_ = 10_001Z <= number_at l 11Z } in let c2 = { code = 15Z; holds_ = some_outside w (-1_000_000_000Z) 1_000_000_000Z || outside (-2_000_000_000Z) (number_at l 4Z) 2_000_000_000Z } in
    let c3 = { code = 16Z; holds_ = number_at l 1Z = 4Z && outside 0Z (number_at l 2Z) 100Z } in let c4 = { code = 17Z; holds_ = odd_scale l 9Z } in
    first_reason_def [ c1; c2; c3; c4 ]; first_reason_def [ c2; c3; c4 ]; first_reason_def [ c3; c4 ]; first_reason_def [ c4 ]; first_reason_def []; say_one l a b)
