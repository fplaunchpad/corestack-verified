(* rule_2.md: the answer of gap_spec.ml is right by gap_plain.ml, and no other is. *)
open Bigint
open Word_spec
open Cell_spec
open Window_spec
open Figure_spec
open Gap_spec
open Plain
open Common_plain
open Gap_plain
open Common_laws

(* {1 Known dates in the words} *)

let[@def transparent] threes (w : word list) : bool = Month_plain.are_threes w
(* One of the known dates in [w] is [s]. *)
let[@def] rec has_spot (least : t) (s : spot) (w : word list) : bool =
  match w with Word (Some day) :: Word x :: Word (Some mark) :: rest -> (match x with Some v -> least <= mark && day = s.on_ && v = s.worth_ | None -> false) || has_spot least s rest | _ -> false
(* Without marks nothing is dropped. *)
let[@def] fits (q : series) (w : word list) : bool = q.marked = 1Z || (q.least_ = 0Z && not (some_mark w 0Z))
let[@def] points_in (q : series) (w : word list) : point list = points_of q (dates_of w)
let (points_first @ total) (q : series) (day : t) (x : t option) (mark : t) (rest : {r : word list | fits q (Word (Some day) :: Word x :: Word (Some mark) :: r)}) :
    {u : unit | fits q rest && kept_value q { day; worth = x; mark } === (if q.least_ <= mark then x else None)
      && points_in q (Word (Some day) :: Word x :: Word (Some mark) :: rest) === (match x with Some v_ -> if q.least_ <= mark then { on = day; v_ } :: points_in q rest else points_in q rest | None -> points_in q rest)} =
  let w = Word (Some day) :: Word x :: Word (Some mark) :: rest in fits_def q w; fits_def q rest; some_mark_def w 0Z; outside_def 0Z mark 0Z; let d = { day; worth = x; mark } in kept_value_def q d; points_in_def q w; points_in_def q rest; dates_of_def w; points_of_def q (dates_of w)
let (points_end @ total) (q : series) : {u : unit | points_in q [] === []} = points_in_def q []; dates_of_def []; points_of_def q []

(* A known date that lies between two others is one. *)
let rec (not_between @ total) (least : t) (s : spot) (u : t) (v : t) (w : {w : word list | has_spot least s w && none_between least u v w}) : {u_ : unit | s.on_ <= u || v <= s.on_} =
  has_spot_def least s w; none_between_def least u v w; match w with Word (Some _) :: Word _ :: Word (Some _) :: rest -> if has_spot least s rest then not_between least s u v rest else () | _ -> ()
(* No known date is there twice. *)
let rec (first_least @ total) (least : t) (s : spot) (w : {w : word list | has_spot least s w && not (wrong_days w)}) : {u : unit | match w with Word (Some day) :: _ -> day <= s.on_ | _ -> false} =
  has_spot_def least s w; wrong_days_def w; match w with Word (Some _) :: Word _ :: Word (Some _) :: rest -> if has_spot least s rest then first_least least s rest else () | _ -> ()
let rec (one_spot @ total) (least : t) (s : spot) (r : {r : spot | r.on_ = s.on_}) (w : {w : word list | has_spot least s w && has_spot least r w && not (wrong_days w)}) : {u : unit | r === s} =
  has_spot_def least s w; has_spot_def least r w; wrong_days_def w;
  match w with
  | Word (Some _) :: Word _ :: Word (Some _) :: rest -> (if has_spot least s rest then first_least least s rest else ()); (if has_spot least r rest then first_least least r rest else ()); if has_spot least s rest && has_spot least r rest then one_spot least s r rest else ()
  | _ -> ()

(* {1 The known date before a gap} *)

let rec (next_before_is @ total) (least : t) (all : word list) (day : t) (w : word list) :
    {u : unit | match next_before least all day w with Some s -> has_spot least s w && s.on_ < day && none_between least s.on_ day all | None -> true} =
  next_before_def least all day w; (match next_before least all day w with Some s -> has_spot_def least s w | None -> ()); match w with Word (Some _) :: Word _ :: Word (Some _) :: rest -> next_before_is least all day rest | _ -> ()
let rec (next_before_there @ total) (least : t) (all : word list) (day : t) (s : {s : spot | s.on_ < day && none_between least s.on_ day all}) (w : {w : word list | has_spot least s w}) :
    {u : unit | match next_before least all day w with Some _ -> true | None -> false} =
  next_before_def least all day w; has_spot_def least s w; match w with Word (Some _) :: Word _ :: Word (Some _) :: rest -> if has_spot least s rest then next_before_there least all day s rest else () | _ -> ()
(* What has nothing between [u] and [v] has nothing between a later day and [v]. *)
let rec (before_wider @ total) (least : t) (u : t) (u' : {u' : t | u <= u'}) (v : t) (w : {w : word list | none_between least u v w}) : {u_ : unit | none_between least u' v w} =
  none_between_def least u v w; none_between_def least u' v w; match w with Word (Some _) :: Word _ :: Word (Some _) :: rest -> before_wider least u u' v rest | _ -> ()
let rec (none_before @ total) (q : series) (low : t) (day : t) (u : {u : t | low <= u}) (w : {w : word list | threes w && fits q w && latest_before low day (points_in q w) === None}) : {u_ : unit | none_between q.least_ u day w} =
  Month_plain.are_threes_def w; let l = points_in q w in latest_before_def low day l; none_between_def q.least_ u day w;
  match w with [] -> () | Word (Some on) :: Word x :: Word (Some mark) :: rest -> points_first q on x mark rest; none_before q low day u rest | _ -> ()
let rec (latest_before_is @ total) (q : series) (low : t) (day : t) (w : {w : word list | threes w && fits q w}) :
    {u : unit | match latest_before low day (points_in q w) with
      | Some p -> has_spot q.least_ { on_ = p.on; worth_ = p.v_ } w && low <= p.on && p.on < day && none_between q.least_ p.on day w
      | None -> true} =
  Month_plain.are_threes_def w; let l = points_in q w in latest_before_def low day l;
  (match latest_before low day l with Some p -> has_spot_def q.least_ { on_ = p.on; worth_ = p.v_ } w; none_between_def q.least_ p.on day w | None -> ());
  match w with
  | [] -> points_end q
  | Word (Some on) :: Word x :: Word (Some mark) :: rest ->
    points_first q on x mark rest; latest_before_is q low day rest;
    (match latest_before low day (points_in q rest), latest_before low day l with
     | Some r, Some p -> before_wider q.least_ r.on p.on day rest
     | None, Some p -> none_before q low day p.on rest
     | _ -> ())
  | _ -> ()
let rec (before_low @ total) (q : series) (low : t) (day : t) (s : {s : spot | low <= s.on_ && s.on_ < day}) (w : {w : word list | threes w && fits q w && has_spot q.least_ s w}) : {u : unit | match latest_before low day (points_in q w) with Some _ -> true | None -> false} =
  Month_plain.are_threes_def w; has_spot_def q.least_ s w; latest_before_def low day (points_in q w);
  match w with Word (Some on) :: Word x :: Word (Some mark) :: rest -> points_first q on x mark rest; if has_spot q.least_ s rest then before_low q low day s rest else () | _ -> ()
(* Both find the same date, when it is not too far away. *)
let (before_same @ total) (q : series) (reach : t) (day : t) (w : {w : word list | threes w && fits q w && not (wrong_days w)}) :
    {u : unit | match latest_before (day - reach) day (points_in q w), next_before q.least_ w day w with
      | Some p, Some s -> s.on_ = p.on && s.worth_ = p.v_ && day - s.on_ <= reach && s.on_ < day
      | Some _, None -> false
      | None, Some s -> reach < day - s.on_ && s.on_ < day
      | None, None -> true} =
  let low = day - reach in let least = q.least_ in latest_before_is q low day w; next_before_is least w day w;
  match latest_before low day (points_in q w) with
  | Some p ->
    let r = { on_ = p.on; worth_ = p.v_ } in next_before_there least w day r w;
    (match next_before least w day w with Some s -> not_between least r s.on_ day w; not_between least s r.on_ day w; one_spot least r s w | None -> ())
  | None -> (match next_before least w day w with Some s -> if low <= s.on_ then before_low q low day s w else () | None -> ())

(* {1 The known date behind a gap} *)

let rec (next_behind_is @ total) (least : t) (all : word list) (day : t) (w : word list) :
    {u : unit | match next_behind least all day w with Some s -> has_spot least s w && day < s.on_ && none_between least day s.on_ all | None -> true} =
  next_behind_def least all day w; (match next_behind least all day w with Some s -> has_spot_def least s w | None -> ()); match w with Word (Some _) :: Word _ :: Word (Some _) :: rest -> next_behind_is least all day rest | _ -> ()
let rec (next_behind_there @ total) (least : t) (all : word list) (day : t) (s : {s : spot | day < s.on_ && none_between least day s.on_ all}) (w : {w : word list | has_spot least s w}) :
    {u : unit | match next_behind least all day w with Some _ -> true | None -> false} =
  next_behind_def least all day w; has_spot_def least s w; match w with Word (Some _) :: Word _ :: Word (Some _) :: rest -> if has_spot least s rest then next_behind_there least all day s rest else () | _ -> ()
let rec (behind_wider @ total) (least : t) (u : t) (v : t) (v' : {v' : t | v' <= v}) (w : {w : word list | none_between least u v w}) : {u_ : unit | none_between least u v' w} =
  none_between_def least u v w; none_between_def least u v' w; match w with Word (Some _) :: Word _ :: Word (Some _) :: rest -> behind_wider least u v v' rest | _ -> ()
let rec (none_behind @ total) (q : series) (day : t) (high : t) (v : {v : t | v <= high}) (w : {w : word list | threes w && fits q w && earliest_after day high (points_in q w) === None}) : {u_ : unit | none_between q.least_ day v w} =
  Month_plain.are_threes_def w; let l = points_in q w in earliest_after_def day high l; none_between_def q.least_ day v w;
  match w with [] -> () | Word (Some on) :: Word x :: Word (Some mark) :: rest -> points_first q on x mark rest; none_behind q day high v rest | _ -> ()
let rec (earliest_after_is @ total) (q : series) (day : t) (high : t) (w : {w : word list | threes w && fits q w}) :
    {u : unit | match earliest_after day high (points_in q w) with
      | Some p -> has_spot q.least_ { on_ = p.on; worth_ = p.v_ } w && day < p.on && p.on <= high && none_between q.least_ day p.on w
      | None -> true} =
  Month_plain.are_threes_def w; let l = points_in q w in earliest_after_def day high l;
  (match earliest_after day high l with Some p -> has_spot_def q.least_ { on_ = p.on; worth_ = p.v_ } w; none_between_def q.least_ day p.on w | None -> ());
  match w with
  | [] -> points_end q
  | Word (Some on) :: Word x :: Word (Some mark) :: rest ->
    points_first q on x mark rest; earliest_after_is q day high rest;
    (match earliest_after day high (points_in q rest), earliest_after day high l with
     | Some r, Some p -> behind_wider q.least_ day r.on p.on rest
     | None, Some p -> none_behind q day high p.on rest
     | _ -> ())
  | _ -> ()
let rec (behind_high @ total) (q : series) (day : t) (high : t) (s : {s : spot | day < s.on_ && s.on_ <= high}) (w : {w : word list | threes w && fits q w && has_spot q.least_ s w}) : {u : unit | match earliest_after day high (points_in q w) with Some _ -> true | None -> false} =
  Month_plain.are_threes_def w; has_spot_def q.least_ s w; earliest_after_def day high (points_in q w);
  match w with Word (Some on) :: Word x :: Word (Some mark) :: rest -> points_first q on x mark rest; if has_spot q.least_ s rest then behind_high q day high s rest else () | _ -> ()
let (behind_same @ total) (q : series) (reach : t) (day : t) (w : {w : word list | threes w && fits q w && not (wrong_days w)}) :
    {u : unit | match earliest_after day (day + reach) (points_in q w), next_behind q.least_ w day w with
      | Some p, Some s -> s.on_ = p.on && s.worth_ = p.v_ && s.on_ - day <= reach && day < s.on_
      | Some _, None -> false
      | None, Some s -> reach < s.on_ - day && day < s.on_
      | None, None -> true} =
  let high = day + reach in let least = q.least_ in earliest_after_is q day high w; next_behind_is least w day w;
  match earliest_after day high (points_in q w) with
  | Some p ->
    let r = { on_ = p.on; worth_ = p.v_ } in next_behind_there least w day r w;
    (match next_behind least w day w with Some s -> not_between least r day s.on_ w; not_between least s day r.on_ w; one_spot least r s w | None -> ())
  | None -> (match next_behind least w day w with Some s -> if s.on_ <= high then behind_high q day high s w else () | None -> ())

(* {1 The values that are near} *)

let rec (near_is @ total) (q : series) (day : t) (w : {w : word list | threes w && fits q w}) :
    {u : unit | let l = points_in q w in let low = day - q.x in let high = day + q.y in
      points_total low high l = near_sum q.least_ q.x q.y day w && points_count low high l = near_number q.least_ q.x q.y day w && 0Z <= points_count low high l} =
  Month_plain.are_threes_def w; let l = points_in q w in points_total_def (day - q.x) (day + q.y) l; points_count_def (day - q.x) (day + q.y) l; near_sum_def q.least_ q.x q.y day w; near_number_def q.least_ q.x q.y day w;
  match w with
  | [] -> points_end q
  | Word (Some on) :: Word x :: Word (Some mark) :: rest -> points_first q on x mark rest; near_is q day rest; is_near_def q.x q.y day on; flag_def (q.least_ <= mark && is_near q.x q.y day on)
  | _ -> ()

(* {1 One date} *)

let[@def] read_series (l : word list) : series = { method_ = number_at l 1Z; x = number_at l 2Z; y = number_at l 3Z; marked = number_at l 4Z; least_ = number_at l 5Z; by_ = number_at l 6Z; over_by = number_at l 7Z }
(* A question that is not refused. *)
let[@def] is_sound (l : word list) : bool = let w = words_from l 9Z in threes w && fits (read_series l) w && not (wrong_days w) && not (Figure_plain.odd_scale l 6Z) && (number_at l 1Z = 0Z || number_at l 1Z = 1Z)
let (worth_is @ total) (l : {l : word list | is_sound l}) (e : {e : exact | 1Z <= e.under}) (p : {p : t | p = e.over_}) : {u : unit | let q = read_series l in is_worth l (Some (scaled q.by_ q.over_by e)) p e.under} =
  let q = read_series l in is_sound_def l; read_series_def l; Figure_plain.odd_scale_def l 6Z; Figure_laws.scaled_is q.by_ q.over_by e; is_worth_def l (Some (scaled q.by_ q.over_by e)) p e.under
let (line_is @ total) (v : t) (w : t) (one : t) (day : t) (two : t) : {u : unit | v * (two - one) + (w - v) * (day - one) = v * (two - day) + w * (day - one)} = ()
let (fill_told @ total) (l : {l : word list | is_sound l}) (day : t) (worth : t option) (mark : {m : t | number_at l 4Z = 1Z || (number_at l 5Z = 0Z && m = 0Z)}) :
    {u : unit | let q = read_series l in let f = fill q (points_in q (words_from l 9Z)) { day; worth; mark } in date_says l day worth mark (result_of q f) (Some f.way) (Some f.number_of_days)} =
  let q = read_series l in read_series_def l; is_sound_def l; let w = words_from l 9Z in let k = points_in q w in let d = { day; worth; mark } in let f = fill q k d in let r = result_of q f in let way = Some f.way in let number = Some f.number_of_days in
  fill_def q k d; result_of_def q f; date_says_def l day worth mark r way number; kept_value_def q d; fits_def q w;
  is_said_def r way number true 0Z 0Z; is_said_def r way number false 4Z 0Z; is_said_def r way number false 5Z 0Z; nothing_def 4Z; nothing_def 5Z;
  (match f.result with Some e -> if 1Z <= e.under then worth_is l e e.over_ else () | None -> ());
  if q.method_ = 0Z then begin near_is q day w; by_mean_def q k day; mean_says_def l day r way number; is_said_def r way number true 1Z (near_number q.least_ q.x q.y day w) end
  else begin
    before_same q q.x day w; behind_same q q.x day w; by_line_def q k day; line_says_def l day r way number;
    match next_before q.least_ w day w, next_behind q.least_ w day w with
    | Some s, Some e ->
      line_is s.worth_ e.worth_ s.on_ day e.on_; is_said_def r way number true 1Z (e.on_ - s.on_); is_said_def r way number true 2Z (day - s.on_); is_said_def r way number true 3Z (e.on_ - day)
    | Some s, None -> is_said_def r way number true 2Z (day - s.on_)
    | None, Some e -> is_said_def r way number true 3Z (e.on_ - day)
    | None, None -> ()
  end

(* {1 All dates} *)

let rec (all_told @ total) (l : {l : word list | is_sound l}) (w : {w : word list | threes w && fits (read_series l) w}) :
    {u : unit | let q = read_series l in dates_say l w (fill_all q (points_in q (words_from l 9Z)) (dates_of w))} =
  Month_plain.are_threes_def w; let q = read_series l in let k = points_in q (words_from l 9Z) in dates_of_def w; let r = fill_all q k (dates_of w) in fill_all_def q k (dates_of w); dates_say_def l w r;
  match w with [] -> () | Word (Some day) :: Word x :: Word (Some mark) :: rest -> points_first q day x mark rest; all_told l rest; read_series_def l; fits_def q w; some_mark_def w 0Z; outside_def 0Z mark 0Z; fill_told l day x mark | _ -> ()

(* {1 Reading and refusals} *)

let rec (many_0 @ total) (l : dated list) : {u : unit | 0Z <= dates_many l} = dates_many_def l; match l with [] -> () | _ :: r -> many_0 r
let rec (dates_are @ total) (w : word list) : {u : unit | are_dates w === threes w && (not (threes w) || amount w = 3Z * dates_many (dates_of w))} =
  are_dates_def w; Month_plain.are_threes_def w; amount_def w; dates_of_def w; dates_many_def (dates_of w);
  match w with [] -> () | _ :: rest -> amount_def rest; (match rest with [] -> () | _ :: more -> amount_def more; (match more with [] -> () | _ :: last -> dates_are last))
let rec (dates_fine @ total) (w : {w : word list | threes w}) : {u : unit | days_rise (dates_of w) === not (wrong_days w) && worths_within (dates_of w) === not (wrong_worths w)} =
  Month_plain.are_threes_def w; dates_of_def w; let l = dates_of w in days_rise_def l; worths_within_def l; wrong_days_def w; wrong_worths_def w;
  match w with
  | Word (Some day) :: Word v :: Word (Some _) :: rest -> dates_fine rest; is_day_def day; range_is 0Z day 84_005Z; (match v with Some v -> range_is (-1_000_000_000Z) v 1_000_000_000Z | None -> ()); dates_of_def rest; Month_plain.are_threes_def rest
  | _ -> ()
let rec (marks_fine @ total) (high : t) (w : {w : word list | threes w}) : {u : unit | marks_within 0Z high (dates_of w) === not (some_mark w high)} =
  Month_plain.are_threes_def w; dates_of_def w; marks_within_def 0Z high (dates_of w); some_mark_def w high; match w with Word (Some _) :: Word _ :: Word (Some mark) :: rest -> marks_fine high rest; range_is 0Z mark high | _ -> ()
let (all_eight @ total) (l : word list) : {u : unit | all_numbers l 1Z 8Z === (is_number l 1Z && is_number l 2Z && is_number l 3Z && is_number l 4Z && is_number l 5Z && is_number l 6Z && is_number l 7Z && is_number l 8Z)} =
  all_numbers_def l 1Z 8Z; all_numbers_def l 2Z 7Z; all_numbers_def l 3Z 6Z; all_numbers_def l 4Z 5Z; all_numbers_def l 5Z 4Z; all_numbers_def l 6Z 3Z; all_numbers_def l 7Z 2Z; all_numbers_def l 8Z 1Z; all_numbers_def l 9Z 0Z
let (checks_told @ total) (l : word list) :
    {u : unit | let w = words_from l 9Z in first_reason (gap_checks l) =
      (if outside 1Z (number_at l 8Z) 1_000Z then 13Z else if wrong_days w then 21Z else if wrong_worths w then 15Z else if some_mark w 10Z || outside 0Z (number_at l 5Z) 10Z then 22Z
       else if outside 0Z (number_at l 2Z) 400Z || (number_at l 1Z = 0Z && outside 0Z (number_at l 3Z) 400Z) then 23Z else if Figure_plain.odd_scale l 6Z then 17Z else 0Z)} =
  let w = words_from l 9Z in gap_checks_def l; let c1 = { code = 13Z; holds_ = outside 1Z (number_at l 8Z) 1_000Z } in let c2 = { code = 21Z; holds_ = wrong_days w } in let c3 = { code = 15Z; holds_ = wrong_worths w } in
  let c4 = { code = 22Z; holds_ = some_mark w 10Z || outside 0Z (number_at l 5Z) 10Z } in let c5 = { code = 23Z; holds_ = outside 0Z (number_at l 2Z) 400Z || (number_at l 1Z = 0Z && outside 0Z (number_at l 3Z) 400Z) } in let c6 = { code = 17Z; holds_ = Figure_plain.odd_scale l 6Z } in
  first_reason_def [ c1; c2; c3; c4; c5; c6 ]; first_reason_def [ c2; c3; c4; c5; c6 ]; first_reason_def [ c3; c4; c5; c6 ]; first_reason_def [ c4; c5; c6 ]; first_reason_def [ c5; c6 ]; first_reason_def [ c6 ]; first_reason_def []
let (choice_is @ total) (v : t) : {u : unit | is_choice v === (v = 0Z || v = 1Z)} = is_choice_def v; from_to_def 0Z v 1Z
let (question_told @ total) (l : {l : word list | threes (words_from l 9Z) && all_numbers l 1Z 8Z}) :
    {u : unit | let w = words_from l 9Z in let q = read_series l in let d = dates_of w in
      gap_question l === (dates_many d = number_at l 8Z && is_series q d) && (not (gap_question l) || (gap_refusal q d = first_reason (gap_checks l) && (first_reason (gap_checks l) <> 0Z || is_sound l)))} =
  let w = words_from l 9Z in let q = read_series l in read_series_def l; let d = dates_of w in gap_question_def l; is_series_def q d; choice_is q.method_; choice_is q.marked; choice_is q.y; dates_are w; words_up l; all_eight l; word_on l 8Z; amount_from l 9Z; many_0 d;
  marks_fine 0Z w; gap_refusal_def q d; checks_told l; range_is 1Z (dates_many d) 1_000Z; dates_fine w; marks_fine 10Z w; range_is 0Z q.least_ 10Z; is_reach_def q.x; is_reach_def q.y; range_is 0Z q.x 400Z; range_is 0Z q.y 400Z;
  is_factor_def q.by_; is_factor_def q.over_by; from_to_def 1Z q.by_ 100_000Z; from_to_def 1Z q.over_by 100_000Z; Figure_plain.odd_scale_def l 6Z; fits_def q w; is_sound_def l
let (gap_told @ total) (l : word list) : {u : unit | gap_right l (gap_reply l)} =
  let a = gap_reply l in gap_right_def l a; gap_reply_def l; all_eight l; gap_question_def l; ends_right_def (gap_question l) (gap_checks l) (gap_say l a) a; alone_told 2Z; words_from_def l 0Z; words_up l; amount_from l (if 9Z <= amount l then 9Z else 0Z);
  word_on l 0Z; word_on l 1Z; word_on l 2Z; word_on l 3Z; word_on l 4Z; word_on l 5Z; word_on l 6Z; word_on l 7Z; word_on l 8Z; gap_say_def l a;
  match l with
  | _ :: Word (Some _) :: Word (Some _) :: Word (Some _) :: Word (Some _) :: Word (Some _) :: Word (Some _) :: Word (Some _) :: Word (Some _) :: rest ->
    dates_are rest; read_series_def l; let q = read_series l in
    if threes rest then begin question_told l; let why = gap_refusal q (dates_of rest) in alone_told why; if gap_question l && why = 0Z then begin is_sound_def l; points_in_def q rest; all_told l rest; begins_told (fill_all q (points_of q (dates_of rest)) (dates_of rest)) end else () end else ()
  | _ -> ()

(* {1 No other answer} *)

let (worth_one @ total) (l : {l : word list | is_sound l}) (v : t option) (v' : t option) (p : t) (q : {q : t | 1Z <= q && is_worth l v p q && is_worth l v' p q}) : {u : unit | v === v'} =
  is_worth_def l v p q; is_worth_def l v' p q; is_sound_def l; Figure_plain.odd_scale_def l 6Z; match v, v' with Some r, Some s -> Place_laws.nearest_one (p * number_at l 6Z) (q * number_at l 7Z) r s | _ -> ()
let (said_one @ total) (v : t option) (way : t option) (number : t option) (v' : t option) (way' : t option) (number' : t option) (value : bool) (a_way : t) (a_number : {n : t | is_said v way number value a_way n && is_said v' way' number' value a_way n}) :
    {u : unit | way === way' && number === number' && (value || v === v')} = is_said_def v way number value a_way a_number; is_said_def v' way' number' value a_way a_number
let (mean_one @ total) (l : {l : word list | is_sound l}) (day : t) (v : t option) (way : t option) (number : t option) (v' : t option) (way' : t option)
    (number' : {n : t option | mean_says l day v way number && mean_says l day v' way' n}) : {u : unit | v === v' && way === way' && number === number'} =
  let w = words_from l 9Z in let least = number_at l 5Z in let q = read_series l in read_series_def l; is_sound_def l; near_is q day w; mean_says_def l day v way number; mean_says_def l day v' way' number'; let k = near_number least q.x q.y day w in
  if k = 0Z then said_one v way number v' way' number' false 4Z 0Z else begin said_one v way number v' way' number' true 1Z k; worth_one l v v' (near_sum least q.x q.y day w) k end
let (line_one @ total) (l : {l : word list | is_sound l}) (day : t) (v : t option) (way : t option) (number : t option) (v' : t option) (way' : t option)
    (number' : {n : t option | line_says l day v way number && line_says l day v' way' n}) : {u : unit | v === v' && way === way' && number === number'} =
  let w = words_from l 9Z in let least = number_at l 5Z in let reach = number_at l 2Z in line_says_def l day v way number; line_says_def l day v' way' number'; next_before_is least w day w; next_behind_is least w day w;
  let mine (value : bool) (a_way : t) (a_number : {n : t | is_said v way number value a_way n && is_said v' way' number' value a_way n}) : {u : unit | way === way' && number === number' && (value || v === v')} = said_one v way number v' way' number' value a_way a_number in
  let one = (match next_before least w day w with Some s -> if day - s.on_ <= reach then Some s else None | None -> None) in
  let two = (match next_behind least w day w with Some s -> if s.on_ - day <= reach then Some s else None | None -> None) in
  match one, two with
  | None, None -> mine false 4Z 0Z
  | Some s, Some e -> mine true 1Z (e.on_ - s.on_); worth_one l v v' (s.worth_ * (e.on_ - day) + e.worth_ * (day - s.on_)) (e.on_ - s.on_)
  | Some s, None -> if number_at l 3Z = 1Z then mine false 5Z 0Z else begin mine true 2Z (day - s.on_); worth_one l v v' s.worth_ 1Z end
  | None, Some e -> if number_at l 3Z = 1Z then mine false 5Z 0Z else begin mine true 3Z (e.on_ - day); worth_one l v v' e.worth_ 1Z end
let (date_one @ total) (l : {l : word list | is_sound l}) (day : t) (x : t option) (mark : t) (v : t option) (way : t option) (number : t option) (v' : t option) (way' : t option)
    (number' : {n : t option | date_says l day x mark v way number && date_says l day x mark v' way' n}) : {u : unit | v === v' && way === way' && number === number'} =
  date_says_def l day x mark v way number; date_says_def l day x mark v' way' number'; let least = number_at l 5Z in
  let gap = (match x with Some _ -> mark < least | None -> true) in
  if not gap then begin said_one v way number v' way' number' true 0Z 0Z; match x with Some y -> worth_one l v v' y 1Z | None -> () end
  else if number_at l 1Z = 0Z then mean_one l day v way number v' way' number' else line_one l day v way number v' way' number'
let rec (dates_one @ total) (l : {l : word list | is_sound l}) (w : word list) (r : {r : t option list | dates_say l w r}) (s : {s : t option list | dates_say l w s}) : {u : unit | r === s} =
  dates_say_def l w r; dates_say_def l w s;
  match w with
  | Word (Some day) :: Word x :: Word (Some mark) :: rest -> (match r, s with v :: way :: number :: more, v' :: way' :: number' :: more' -> date_one l day x mark v way number v' way' number'; dates_one l rest more more' | _ -> ())
  | _ -> ()
let (gap_one @ total) (l : word list) (a : {a : t option list | gap_right l a}) (b : {b : t option list | gap_right l b}) : {u : unit | a === b} =
  gap_right_def l a; gap_right_def l b; gap_question_def l;
  ends_one (gap_question l) (gap_checks l) a b (gap_say l a) (gap_say l b) (fun _ ->
    Window_laws.first_same a b; gap_say_def l a; gap_say_def l b; question_told l; match a, b with _ :: r, _ :: s -> dates_one l (words_from l 9Z) r s | _ -> ())
