(* The two statements about the calendar, windows, words and refusals say the same. *)
open Bigint
open Word_spec
open Cell_spec
open Window_spec
open Plain
open Common_plain

(* {1 Words by their places} *)

let rec (words_up @ total) (l : word list) : {u : unit | 0Z <= amount l} = amount_def l; match l with [] -> () | _ :: r -> words_up r
(* The word at place [i] is the first of those from [i] on. *)
let rec (step_on @ total) (l : word list) (i : {i : t | 0Z <= i}) :
    {u : unit | match words_from l i with [] -> amount l <= i && words_from l (i + 1Z) === [] && word_at l i === Odd | w :: r -> i < amount l && word_at l i === w && words_from l (i + 1Z) === r} =
  words_from_def l i; words_from_def l (i + 1Z); word_at_def l i; amount_def l; words_up l;
  match l with [] -> () | _ :: r -> words_up r; if i = 0Z then words_from_def r 0Z else step_on r (i - 1Z)
let rec (amount_from @ total) (l : word list) (i : {i : t | 0Z <= i && i <= amount l}) : {u : unit | amount (words_from l i) = amount l - i} =
  words_from_def l i; amount_def l; match l with [] -> () | _ :: r -> words_up r; if i = 0Z then () else amount_from r (i - 1Z)
let (word_told @ total) (l : word list) (i : t) :
    {u : unit | match word_at l i with
      | Word (Some v) -> is_number l i && not (is_mark l i) && number_at l i = v
      | Word None -> not (is_number l i) && is_mark l i && number_at l i = 0Z
      | Odd -> not (is_number l i) && not (is_mark l i) && number_at l i = 0Z} =
  is_number_def l i; is_mark_def l i; number_at_def l i
(* The first word behind place [i], and what it is. *)
let (word_on @ total) (l : word list) (i : {i : t | 0Z <= i}) :
    {u : unit | match words_from l i with
      | [] -> amount l <= i && words_from l (i + 1Z) === [] && not (is_number l i) && number_at l i = 0Z
      | w :: r -> i < amount l && words_from l (i + 1Z) === r && (match w with Word (Some v) -> is_number l i && number_at l i = v | _ -> not (is_number l i) && number_at l i = 0Z)} =
  step_on l i; word_told l i

(* {1 Refusals} *)

let (alone_told @ total) (why : t) : {u : unit | alone (refuse why) why} =
  let a = refuse why in refuse_def why; alone_def a why; size_def a; size_def []; gives_def a 0Z why; out_def a 0Z
let (begins_told @ total) (r : t option list) : {u : unit | gives (Some 0Z :: r) 0Z 0Z} = let a = Some 0Z :: r in gives_def a 0Z 0Z; out_def a 0Z
let rec (values_up @ total) (a : t option list) : {u : unit | 0Z <= size a} = size_def a; match a with [] -> () | _ :: r -> values_up r
let (alone_one @ total) (why : t) (a : {a : t option list | alone a why}) (b : {b : t option list | alone b why}) : {u : unit | a === b} =
  alone_def a why; alone_def b why; size_def a; size_def b; gives_def a 0Z why; gives_def b 0Z why; out_def a 0Z; out_def b 0Z;
  match a, b with _ :: r, _ :: s -> values_up r; values_up s; size_def r; size_def s; (match r with [] -> () | _ :: r -> values_up r); (match s with [] -> () | _ :: s -> values_up s) | _ -> ()
(* A line that is no question or is refused has one answer, and any other has one when what is said of it allows one. *)
let (ends_one @ total) (question : bool) (reasons : check list) (a : t option list) (b : t option list) (in_a : bool) (in_b : {in_b : bool | ends_right question reasons in_a a && ends_right question reasons in_b b})
    (figures : {u : unit | question && first_reason reasons = 0Z && gives a 0Z 0Z && in_a && gives b 0Z 0Z && in_b} -> {u : unit | a === b}) : {u : unit | a === b} =
  ends_right_def question reasons in_a a; ends_right_def question reasons in_b b;
  if not question then alone_one 2Z a b else if first_reason reasons <> 0Z then alone_one (first_reason reasons) a b else figures ()
(* A right answer has a value. *)
let (ends_some @ total) (question : bool) (reasons : check list) (says : bool) (a : {a : t option list | ends_right question reasons says a}) : {u : unit | match a with [] -> false | _ :: _ -> true} =
  ends_right_def question reasons says a; size_def a; alone_def a 2Z; alone_def a (first_reason reasons); gives_def a 0Z 0Z; out_def a 0Z

(* {1 The calendar} *)

let (range_is @ total) (low : t) (v : t) (high : t) : {u : unit | from_to low v high === not (outside low v high)} = from_to_def low v high; outside_def low v high
let (leap_is @ total) (y : t) : {u : unit | is_leap y === (if y mod 100Z = 0Z then y mod 400Z = 0Z else y mod 4Z = 0Z)} =
  is_leap_def y; let _ : {u : unit | (y mod 400Z <> 0Z || y mod 100Z = 0Z)} = () in ()
let (year_longer @ total) (y : t) : {u : unit | year_start (y + 1Z) = year_start y + (if is_leap y then 366Z else 365Z)} =
  year_start_def y; year_start_def (y + 1Z); is_leap_def y;
  let _ : {u : unit | y / 4Z - (y - 1Z) / 4Z = (if y mod 4Z = 0Z then 1Z else 0Z)} = () in
  let _ : {u : unit | y / 100Z - (y - 1Z) / 100Z = (if y mod 100Z = 0Z then 1Z else 0Z)} = () in
  let _ : {u : unit | y / 400Z - (y - 1Z) / 400Z = (if y mod 400Z = 0Z then 1Z else 0Z)} = () in
  let _ : {u : unit | (y mod 400Z <> 0Z || y mod 100Z = 0Z) && (y mod 100Z <> 0Z || y mod 4Z = 0Z)} = () in ()
let (parts_of_month @ total) (y : t) (m : {m : t | 0Z <= m && m < 12Z}) : {u : unit | (12Z * y + m) / 12Z = y && (12Z * y + m) mod 12Z = m} = ()
let (month_longer @ total) (k : t) : {u : unit | month_start (k + 1Z) = month_start k + month_long k && 28Z <= month_long k} =
  let y = k / 12Z in let m = k mod 12Z in
  parts_of_month y m; (if m = 11Z then parts_of_month (y + 1Z) 0Z else parts_of_month y (m + 1Z));
  month_start_def k; month_start_def (k + 1Z); month_long_def k; leap_is y; year_longer y; days_before_def y (m + 1Z); days_before_def y (m + 2Z); days_before_def (y + 1Z) 1Z;
  if m = 0Z || m = 1Z || m = 2Z || m = 3Z || m = 4Z || m = 5Z then () else ()
let rec (first_is @ total) (k : {k : t | 23_640Z <= k}) : {u : unit | month_first k = month_start k} =
  month_first_def k; if k = 23_640Z then begin month_start_def k; year_start_def 1_970Z; days_before_def 1_970Z 1Z end else begin first_is (k - 1Z); month_longer (k - 1Z) end
[@@decreases k - 23_640Z]
let rec (months_rise @ total) (j : t) (k : {k : t | j <= k}) : {u : unit | month_start j + 28Z * (k - j) <= month_start k} =
  if j = k then () else begin months_rise j (k - 1Z); month_longer (k - 1Z) end
[@@decreases k - j]
(* A month begins after day 84,005 exactly when it comes after December 2199. *)
let (month_late @ total) (k : t) : {u : unit | (84_005Z < month_start k) === (26_400Z <= k)} =
  month_start_def 26_399Z; year_start_def 2_199Z; days_before_def 2_199Z 12Z; is_leap_def 2_199Z; month_longer 26_399Z; month_long_def 26_399Z;
  if 26_400Z <= k then months_rise 26_400Z k else months_rise k 26_399Z

(* {1 Windows} *)

let (local_is @ total) (time : t) (zone : t) (from : t) : {u : unit | (from <= local_day zone time) === (from * 86_400_000Z - zone * 60_000Z <= time)} =
  local_day_def zone time; let _ : {u : unit | (from <= (time + zone * 60_000Z) / 86_400_000Z) === (from * 86_400_000Z <= time + zone * 60_000Z)} = () in ()
let (in_is @ total) (zone : t) (w : window) (time : t) : {u : unit | is_in zone w time === falls_in w.from w.behind zone time} =
  is_in_def zone w time; falls_in_def w.from w.behind zone time; outside_def w.from (local_day zone time) (w.behind - 1Z); local_is time zone w.from; local_is time zone w.behind
let (window_is @ total) (w : window) : {u : unit | is_window w === not (no_window w.from w.behind)} =
  is_window_def w; is_day_def w.from; is_day_def w.behind; range_is 0Z w.from 84_005Z; range_is 0Z w.behind 84_005Z; no_window_def w.from w.behind
let (zone_is @ total) (z : t) : {u : unit | is_zone z === not (no_zone z)} = is_zone_def z; no_zone_def z; from_to_def (-720Z) z 840Z
