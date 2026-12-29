(* Section 5: the answer of month_spec.ml is right by month_plain.ml, and no other is. *)
open Bigint
open Word_spec
open Cell_spec
open Window_spec
open Figure_spec
open Month_spec
open Plain
open Common_plain
open Month_plain
open Common_laws

(* {1 Days} *)

let rec (days_are @ total) (first : t) (behind : t) (day : t) (n : {n : t | 0Z <= n}) :
    {u : unit | days_among first behind day n = larger 0Z (smaller (day + n) behind - larger day first)} =
  days_among_def first behind day n; flag_def (first <= day && day < behind); larger_def day first; smaller_def (day + n) behind; larger_def 0Z (smaller (day + n) behind - larger day first);
  if n = 0Z then () else begin days_are first behind (day + 1Z) (n - 1Z); larger_def (day + 1Z) first; larger_def 0Z (smaller (day + n) behind - larger (day + 1Z) first) end
[@@decreases n]
let[@def] same_frame (x : frame) (by : t) (w : window) : bool @ ghost = ghost_ ((x.by_days === (by = 1Z)) && x.start = w.from && x.stop = w.behind)
let (weight_is @ total) (x : frame) (by : t) (w : {w : window | same_frame x by w}) (s : {s : sum | 1Z <= s.span}) : {u : unit | weight x s.first_ s.span = days_counted by w s && 0Z <= days_counted by w s} =
  same_frame_def x by w; weight_def x s.first_ s.span; days_counted_def by w s; shared_days_def w s; days_are w.from w.behind s.first_ s.span; flag_def (w.from <= s.first_ && s.first_ < w.behind);
  larger_def 0Z (smaller (s.first_ + s.span) w.behind - larger s.first_ w.from)

(* {1 The sums} *)

(* A sum in parts of 840 and the same sum as a fraction. *)
let (share_added @ total) (s : {s : t | 1Z <= s && s <= 8Z}) (parts : t) (over : t) (under : {d : t | 1Z <= d && parts * d = 840Z * over}) (x : t) :
    {u : unit | 1Z <= under * s && (parts + x * (840Z / s)) * (under * s) = 840Z * (over * s + x * under)} =
  let _ : {u : unit | 840Z / s * s = 840Z} = (if s = 1Z then () else if s = 2Z then () else if s = 3Z then () else if s = 4Z then () else if s = 5Z then () else if s = 6Z then () else if s = 7Z then () else ()) in
  Quotient_laws.product_up under s;
  let _ : {u : unit | let h = 840Z / s in (parts + x * h) * (under * s) = parts * under * s + x * under * (h * s)} = () in ()
let[@def transparent] fine (w : word list) : bool = are_threes w && not (some_misplaced w)
let rec (sums_are @ total) (x : frame) (by : t) (win : {w : window | same_frame x by w}) (w : {w : word list | fine w}) :
    {u : unit | let f = found_in by win (sums_of w) in let g = sum_of_shares x w in
      f.belong = belonging x w && f.number_ = with_value x w && f.days = weights x w && 1Z <= g.below_ && f.parts * g.below_ = 840Z * g.above_ && 0Z <= f.number_ && f.number_ <= f.days && f.number_ <= f.belong} =
  are_threes_def w; some_misplaced_def w; let l = sums_of w in sums_of_def w; found_in_def by win l; belonging_def x w; with_value_def x w; weights_def x w; sum_of_shares_def x w;
  match w with
  | [] -> ()
  | Word (Some day) :: Word v :: Word (Some span) :: rest ->
    outside_def 1Z span 8Z; sums_are x by win rest; let s = { first_ = day; value_ = v; span } in weight_is x by win s; let c = days_counted by win s in flag_def (1Z <= c);
    let f = found_in by win (sums_of rest) in let g = sum_of_shares x rest in
    (match v with Some v -> share_added span f.parts g.above_ g.below_ (v * c) | None -> ())
  | _ -> ()

(* {1 Reading and refusals} *)

let rec (many_0 @ total) (l : sum list) : {u : unit | 0Z <= sums_many l} = sums_many_def l; match l with [] -> () | _ :: r -> many_0 r
let rec (threes_are @ total) (w : word list) : {u : unit | are_sums w === are_threes w && (not (are_threes w) || amount w = 3Z * sums_many (sums_of w))} =
  are_sums_def w; are_threes_def w; amount_def w; sums_of_def w; sums_many_def (sums_of w);
  match w with [] -> () | _ :: rest -> amount_def rest; (match rest with [] -> () | _ :: more -> amount_def more; (match more with [] -> () | _ :: last -> threes_are last))
let rec (fine_is @ total) (w : {w : word list | are_threes w}) : {u : unit | sums_fine (sums_of w) === not (some_misplaced w) && sums_within (sums_of w) === not (some_large w)} =
  are_threes_def w; sums_of_def w; let l = sums_of w in sums_fine_def l; sums_within_def l; some_misplaced_def w; some_large_def w;
  match w with
  | Word (Some day) :: Word v :: Word (Some span) :: rest ->
    fine_is rest; is_day_def day; range_is 0Z day 84_005Z; range_is 1Z span 8Z; (match v with Some v -> range_is (-1_000_000Z) v 1_000_000Z | None -> ()); sums_of_def rest; are_threes_def rest
  | _ -> ()
let (window_told @ total) (l : word list) :
    {u : unit | let x = month_ways (number_at l 1Z) (number_at l 2Z) (number_at l 3Z) in bad_ways x === month_window_wrong l && (bad_ways x || window_in x === { from = window_first l; behind = window_behind l })} =
  let way = number_at l 1Z in let p = number_at l 2Z in let q = number_at l 3Z in let x = month_ways way p q in month_ways_def way p q; bad_ways_def x; month_window_wrong_def l; window_in_def x; windows_of_def x; window_first_def l; window_behind_def l;
  if way = 0Z then window_is { from = p; behind = q }
  else begin let k = count_of p q in count_of_def p q; range_is 1_970Z p 2_199Z; range_is 1Z q 12Z; from_to_def 1_970Z p 2_199Z; from_to_def 1Z q 12Z; month_late (k + 1Z); months_from_def k 1Z; months_from_def (k + 1Z) 0Z; month_window_def k (k + 1Z); if bad_ways x then () else begin first_is k; month_longer k end end
let (all_nine @ total) (l : word list) : {u : unit | all_numbers l 1Z 9Z === (is_number l 1Z && is_number l 2Z && is_number l 3Z && is_number l 4Z && is_number l 5Z && is_number l 6Z && is_number l 7Z && is_number l 8Z && is_number l 9Z)} =
  all_numbers_def l 1Z 9Z; all_numbers_def l 2Z 8Z; all_numbers_def l 3Z 7Z; all_numbers_def l 4Z 6Z; all_numbers_def l 5Z 5Z; all_numbers_def l 6Z 4Z; all_numbers_def l 7Z 3Z; all_numbers_def l 8Z 2Z; all_numbers_def l 9Z 1Z; all_numbers_def l 10Z 0Z
let (checks_told @ total) (l : word list) :
    {u : unit | let w = words_from l 10Z in first_reason (month_checks l) =
      (if month_window_wrong l then 11Z else if 1_001Z <= number_at l 9Z then 13Z else if some_misplaced w then 19Z else if some_large w then 15Z else if outside 1Z (number_at l 6Z) 366Z then 20Z else if Figure_plain.odd_scale l 7Z then 17Z else 0Z)} =
  let w = words_from l 10Z in month_checks_def l; let c1 = { code = 11Z; holds_ = month_window_wrong l } in let c2 = { code = 13Z; holds_ = 1_001Z <= number_at l 9Z } in let c3 = { code = 19Z; holds_ = some_misplaced w } in let c4 = { code = 15Z; holds_ = some_large w } in
  let c5 = { code = 20Z; holds_ = outside 1Z (number_at l 6Z) 366Z } in let c6 = { code = 17Z; holds_ = Figure_plain.odd_scale l 7Z } in
  first_reason_def [ c1; c2; c3; c4; c5; c6 ]; first_reason_def [ c2; c3; c4; c5; c6 ]; first_reason_def [ c3; c4; c5; c6 ]; first_reason_def [ c4; c5; c6 ]; first_reason_def [ c5; c6 ]; first_reason_def [ c6 ]; first_reason_def []
let[@def] asked_in (l : word list) : month_asked = { ways = month_ways (number_at l 1Z) (number_at l 2Z) (number_at l 3Z); by = number_at l 4Z; what_ = number_at l 5Z; least = number_at l 6Z; a_ = number_at l 7Z; b_ = number_at l 8Z }
let (refusal_told @ total) (l : {l : word list | month_question l}) : {u : unit | month_refusal (asked_in l) (sums_of (words_from l 10Z)) = first_reason (month_checks l)} =
  let q = asked_in l in asked_in_def l; let w = words_from l 10Z in month_refusal_def q (sums_of w); checks_told l; window_told l; month_question_def l; threes_are w; words_up l; all_nine l; amount_from l (if 10Z <= amount l then 10Z else 0Z); word_on l 9Z; many_0 (sums_of w); fine_is w; range_is 1Z q.least 366Z;
  is_factor_def q.a_; is_factor_def q.b_; from_to_def 1Z q.a_ 100_000Z; from_to_def 1Z q.b_ 100_000Z; Figure_plain.odd_scale_def l 7Z

(* {1 The answer} *)

let (answer_told @ total) (l : {l : word list | month_question l && first_reason (month_checks l) = 0Z}) : {u : unit | month_say l (Some 0Z :: month_answer (asked_in l) (sums_of (words_from l 10Z)))} =
  let q = asked_in l in asked_in_def l; let w = words_from l 10Z in let sums = sums_of w in let win = window_in q.ways in let x = { by_days = number_at l 4Z = 1Z; start = window_first l; stop = window_behind l } in let a = Some 0Z :: month_answer q sums in
  month_question_def l; checks_told l; window_told l; same_frame_def x q.by win; is_switch_def l 4Z; is_switch_def l 5Z; sums_are x q.by win w; month_answer_def q sums; month_say_def l a; let f = found_in q.by win sums in let g = sum_of_shares x w in
  month_reason_def q.by q.least f; let why = month_reason q.by q.least f in let e = month_figure q.by q.what_ f in month_figure_def q.by q.what_ f; Figure_plain.odd_scale_def l 7Z;
  Figure_plain.is_value_def (Some why) why; Figure_plain.is_value_def (Some f.number_) f.number_; Figure_plain.is_value_def (Some f.days) f.days;
  if why <> 0Z then ()
  else begin
    let over = if q.what_ = 0Z then 1Z else if x.by_days then f.days else 8Z * f.number_ in let r = scaled q.a_ q.b_ e in
    Figure_laws.scaled_is q.a_ q.b_ e; Quotient_laws.product_up over q.b_; Quotient_laws.product_up g.below_ (over * q.b_);
    let _ : {u : unit | e.under = 840Z * over && e.under * q.b_ = 840Z * (over * q.b_)} = () in
    let _ : {u : unit | let m = q.a_ * (over * q.b_) in f.parts * q.a_ * (g.below_ * (over * q.b_)) = f.parts * g.below_ * m && g.above_ * q.a_ * (840Z * (over * q.b_)) = 840Z * g.above_ * m} = () in
    Quotient_laws.same_worth (f.parts * q.a_) (e.under * q.b_) (g.above_ * q.a_) (g.below_ * (over * q.b_)) r end
let (month_told @ total) (l : word list) : {u : unit | month_right l (month_reply l)} =
  let a = month_reply l in month_right_def l a; month_reply_def l; month_question_def l; all_nine l; ends_right_def (month_question l) (month_checks l) (month_say l a) a;
  alone_told 2Z; words_from_def l 0Z; words_up l; amount_from l (if 10Z <= amount l then 10Z else 0Z); is_switch_def l 1Z; is_switch_def l 4Z; is_switch_def l 5Z;
  is_choice_def (number_at l 1Z); is_choice_def (number_at l 4Z); is_choice_def (number_at l 5Z); from_to_def 0Z (number_at l 1Z) 1Z; from_to_def 0Z (number_at l 4Z) 1Z; from_to_def 0Z (number_at l 5Z) 1Z;
  word_on l 0Z; word_on l 1Z; word_on l 2Z; word_on l 3Z; word_on l 4Z; word_on l 5Z; word_on l 6Z; word_on l 7Z; word_on l 8Z; word_on l 9Z;
  match l with
  | _ :: Word (Some _) :: Word (Some _) :: Word (Some _) :: Word (Some _) :: Word (Some _) :: Word (Some _) :: Word (Some _) :: Word (Some _) :: Word (Some _) :: rest ->
    threes_are rest; asked_in_def l; if month_question l then begin refusal_told l; let why = month_refusal (asked_in l) (sums_of rest) in alone_told why; if why = 0Z then begin answer_told l; begins_told (month_answer (asked_in l) (sums_of rest)) end else () end else ()
  | _ -> ()

(* {1 No other answer} *)

let (month_one @ total) (l : word list) (a : {a : t option list | month_right l a}) (b : {b : t option list | month_right l b}) : {u : unit | a === b} =
  month_right_def l a; month_right_def l b; checks_told l;
  ends_one (month_question l) (month_checks l) a b (month_say l a) (month_say l b) (fun _ ->
    Window_laws.first_same a b; month_say_def l a; month_say_def l b; month_question_def l; is_switch_def l 4Z; is_switch_def l 5Z; Figure_plain.odd_scale_def l 7Z; window_told l;
    let w = words_from l 10Z in let x = { by_days = number_at l 4Z = 1Z; start = window_first l; stop = window_behind l } in let by = number_at l 4Z in let win = { from = window_first l; behind = window_behind l } in same_frame_def x by win; sums_are x by win w;
    let n = with_value x w in let c = weights x w in let f = sum_of_shares x w in let reason = if belonging x w = 0Z then 1Z else if n = 0Z then 2Z else if x.by_days && c < number_at l 6Z then 3Z else 0Z in
    let over = if number_at l 5Z = 0Z then 1Z else if x.by_days then c else 8Z * n in
    match a, b with
    | [ _; v; why; number; days ], [ _; v'; why'; number'; days' ] ->
      Figure_laws.value_same why why' reason; Figure_laws.value_same number number' n; Figure_laws.value_same days days' c;
      (match v, v' with
       | Some r, Some s -> Quotient_laws.product_up over (number_at l 8Z); Quotient_laws.product_up f.below_ (over * number_at l 8Z); Place_laws.nearest_one (f.above_ * number_at l 7Z) (f.below_ * (over * number_at l 8Z)) r s
       | _ -> ())
    | _ -> ())
