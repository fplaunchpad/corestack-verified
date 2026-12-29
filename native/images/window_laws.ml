(* Section 2: the answers of window_spec.ml are right by window_plain.ml, and no others are. *)
open Bigint
open Word_spec
open Cell_spec
open Window_spec
open Plain
open Place_laws
open Common_plain
open Window_plain
open Common_laws

(* {1 Quotients} *)

let (quotient_is @ total) (a : t) (b : {b : t | 1Z <= b}) (q : {q : t | q * b <= a && a < q * b + b}) : {u : unit | a / b = q} =
  let p = a / b in let _ : {u : unit | p * b <= a && a < p * b + b} = () in
  if p < q then apart p q b else if q < p then apart q p b else ()
let (one_less @ total) (a : t) (b : {b : t | 1Z <= b}) : {u : unit | a / b = (a - b) / b + 1Z} =
  let q = (a - b) / b in let _ : {u : unit | q * b <= a - b && a - b < q * b + b && (q + 1Z) * b = q * b + b} = () in quotient_is a b (q + 1Z)

(* {1 The windows of steps} *)

let rec (late_is @ total) (at : t) (last : {b : t | at <= b}) (step : {s : t | 1Z <= s}) (length : t) :
    {u : unit | some_late at last step length === (84_005Z < at + (last - at) / step * step + length)} =
  some_late_def at last step length; let _ : {u : unit | let q = (last - at) / step in q * step <= last - at && last - at < q * step + step} = () in
  if last < at + step then begin some_late_def (at + step) last step length; quotient_is (last - at) step 0Z end
  else begin late_is (at + step) last step length; one_less (last - at) step; let p = (last - at - step) / step in let _ : {u : unit | (p + 1Z) * step = p * step + step} = () in
    let _ : {u : unit | 0Z <= p} = () in if p * step < 0Z then () else () end
[@@decreases last - at]
let (begun_is @ total) (s : {s : steps | s.first <= s.last && 1Z <= s.step}) : {u : unit | 1Z <= begun s && (1_000Z < begun s) === (s.first + 1_000Z * s.step <= s.last)} =
  begun_def s; let q = (s.last - s.first) / s.step in let _ : {u : unit | q * s.step <= s.last - s.first && s.last - s.first < q * s.step + s.step} = () in
  (if q < 0Z then apart q 0Z s.step else ()); if q < 1_000Z then apart q 1_000Z s.step else if 1_000Z < q then apart 1_000Z q s.step else ()

let rec (amount_of_up @ total) (w : window list) : {u : unit | 0Z <= amount_of w && size (days_of w) = 2Z * amount_of w} =
  amount_of_def w; days_of_def w; size_def (days_of w); match w with [] -> () | x :: r -> amount_of_up r; size_def (Some x.behind :: days_of r)
(* With fit no window follows one that is left out. *)
let rec (none_fits @ total) (s : {s : steps | s.how = 2Z && 1Z <= s.step}) (at : {at : t | s.last < at + s.length}) : {u : unit | steps_from s at === []} =
  steps_from_def s at; if s.last < at then () else none_fits s (at + s.step)
[@@decreases if s.last < at then 0Z else s.last - at + 1Z]
(* The words of the line give the steps. *)
let[@def] same_steps (l : word list) (s : steps) : bool =
  s.first = number_at l 2Z && s.last = number_at l 3Z && s.step = number_at l 4Z && s.length = number_at l 5Z && s.how = number_at l 6Z && 1Z <= s.step && 1Z <= s.length
let (more_steps @ total) (i : t) (m : t) (s : t) : {u : unit | (i + 1Z) * s = i * s + s && (m + 1Z) * s = m * s + s} = ()
let[@def] room_of (s : steps) (at : t) : t = s.last - at - (if s.how = 2Z then s.length else 0Z)
let rec (steps_counted @ total) (s : {s : steps | 1Z <= s.step && 1Z <= s.length}) (at : t) :
    {u : unit | let m = amount_of (steps_from s at) in let room = room_of s at in 0Z <= m && room < m * s.step && (m = 0Z || (m - 1Z) * s.step <= room)} =
  let r = steps_from s at in steps_from_def s at; amount_of_def r; room_of_def s at;
  if s.last < at then ()
  else if s.how = 2Z && s.last < at + s.length then none_fits s at
  else begin
    steps_counted s (at + s.step); room_of_def s (at + s.step); let m = amount_of (steps_from s (at + s.step)) in more_steps 0Z m s.step; more_steps 0Z (m - 1Z) s.step end
[@@decreases if s.last < at then 0Z else s.last - at + 1Z]
let rec (steps_told @ total) (l : word list) (s : {s : steps | same_steps l s}) (i : {i : t | 0Z <= i}) (a : {a : t option list | tail a (2Z + 2Z * i) === days_of (steps_from s (s.first + i * s.step))}) :
    {u : unit | steps_say l i (i + amount_of (steps_from s (s.first + i * s.step))) a} =
  same_steps_def l s; let at = s.first + i * s.step in let r = steps_from s at in let o = 2Z + 2Z * i in
  steps_from_def s at; amount_of_def r; amount_of_up r; days_of_def r; more_steps i i s.step; steps_say_def l i (i + amount_of r) a;
  if s.last < at then ()
  else if s.how = 2Z && s.last < at + s.length then none_fits s at
  else begin
    let more = steps_from s (at + s.step) in amount_of_up more; tail_step a o; tail_step a (o + 1Z); steps_told l s (i + 1Z) a;
    gives_def a o at; let stop = at + s.length in gives_def a (3Z + 2Z * i) (if s.how = 0Z && s.last < stop then s.last else stop) end
[@@decreases if s.last < s.first + i * s.step then 0Z else s.last - (s.first + i * s.step) + 1Z]

let rec (months_told @ total) (k : {k : t | 23_640Z <= k}) (n : {n : t | 0Z <= n}) (a : t option list) (o : {o : t | 0Z <= o && tail a o === days_of (months_from k n)}) : {u : unit | months_say k n a o && amount_of (months_from k n) = n} =
  months_say_def k n a o; months_from_def k n; let r = months_from k n in amount_of_def r; days_of_def r;
  if n = 0Z then () else begin
    first_is k; month_longer k; month_window_def k (k + 1Z); tail_step a o; tail_step a (o + 1Z); months_told (k + 1Z) (n - 1Z) a (o + 2Z); gives_def a o (month_first k); gives_def a (o + 1Z) (month_first k + month_long k) end
[@@decreases n]
let (year_told @ total) (y : t) : {u : unit | let k = 12Z * y + 6Z in month_start (k + 12Z) = month_start k + (if month_long (12Z * y + 13Z) = 29Z then 366Z else 365Z)} =
  let k = 12Z * y + 6Z in let z = y + 1Z in parts_of_month y 6Z; parts_of_month z 6Z; parts_of_month z 1Z; month_start_def k; month_start_def (k + 12Z); year_longer y; days_before_def y 7Z; days_before_def z 7Z; month_long_def (12Z * y + 13Z); leap_is y; leap_is z; year_longer z

(* {1 A list of windows} *)

let (all_seven @ total) (l : word list) : {u : unit | all_numbers l 1Z 7Z === (is_number l 1Z && is_number l 2Z && is_number l 3Z && is_number l 4Z && is_number l 5Z && is_number l 6Z && is_number l 7Z)} =
  all_numbers_def l 1Z 7Z; all_numbers_def l 2Z 6Z; all_numbers_def l 3Z 5Z; all_numbers_def l 4Z 4Z; all_numbers_def l 5Z 3Z; all_numbers_def l 6Z 2Z; all_numbers_def l 7Z 1Z; all_numbers_def l 8Z 0Z
let (all_four @ total) (l : word list) : {u : unit | all_numbers l 1Z 4Z === (is_number l 1Z && is_number l 2Z && is_number l 3Z && is_number l 4Z)} =
  all_numbers_def l 1Z 4Z; all_numbers_def l 2Z 3Z; all_numbers_def l 3Z 2Z; all_numbers_def l 4Z 1Z; all_numbers_def l 5Z 0Z

(* The way that the words give. *)
let[@def] same_ways (l : word list) (x : ways) : bool @ ghost = ghost_ (
  let way = number_at l 1Z in let v (i : t) = number_at l i in
  match x with
  | One w -> way = 0Z && w === { from = v 2Z; behind = v 3Z }
  | Months (y, m, n) -> way = 1Z && y = v 2Z && m = v 3Z && n = v 4Z
  | Year y -> way = 2Z && y = v 2Z
  | Steps s -> way = 3Z && s === { first = v 2Z; last = v 3Z; step = v 4Z; length = v 5Z; how = v 6Z } && 0Z <= v 6Z && v 6Z <= 2Z)
let (count_is @ total) (y : t) (m : t) : {u : unit | count_of y m = 12Z * y + m - 1Z} = count_of_def y m
let (ways_window @ total) (l : word list) (x : {x : ways | same_ways l x}) : {u : unit | bad_ways x === windows_window l} =
  same_ways_def l x; bad_ways_def x; windows_window_def l;
  match x with
  | One w -> window_is w
  | Months (y, m, n) -> range_is 1_970Z y 2_199Z; range_is 1Z m 12Z; count_is y m; month_late (count_of y m + n)
  | Year y -> range_is 1_970Z y 2_199Z; range_is 1_970Z y 2_198Z; from_to_def 1_970Z y 2_199Z; from_to_def 1_970Z y 2_198Z; year_window_def y; count_is y 7Z; count_is (y + 1Z) 7Z; month_window_def (count_of y 7Z) (count_of (y + 1Z) 7Z); month_late (count_of (y + 1Z) 7Z)
  | Steps s -> let w = { from = s.first; behind = s.last } in window_is w; is_window_def w; range_is 1Z s.step 366Z; range_is 1Z s.length 366Z; from_to_def 1Z s.step 366Z; begun_def s;
    if s.first <= s.last && 1Z <= s.step then late_is s.first s.last s.step s.length else ()
let (ways_size @ total) (l : word list) (x : {x : ways | same_ways l x && not (bad_ways x)}) : {u : unit | bad_number x === windows_size l} =
  same_ways_def l x; bad_ways_def x; bad_number_def x; windows_size_def l;
  match x with
  | One _ | Year _ -> ()
  | Months (_, _, n) -> range_is 1Z n 1_000Z
  | Steps s -> let w = { from = s.first; behind = s.last } in is_window_def w; from_to_def 1Z s.step 366Z; from_to_def 1Z (begun s) 1_000Z; begun_is s
let (ways_told @ total) (l : word list) (x : {x : ways | same_ways l x && not (bad_ways x) && not (bad_number x)}) (a : {a : t option list | let w = windows_of x in a === Some 0Z :: Some (amount_of w) :: days_of w}) : {u : unit | windows_say l a} =
  let w = windows_of x in same_ways_def l x; bad_ways_def x; bad_number_def x; windows_of_def x; windows_say_def l a; amount_of_def w; amount_of_up w; let n = amount_of w in
  tail_def a 0Z; tail_step a 0Z; tail_step a 1Z; tail_step a 2Z; tail_step a 3Z; gives_def a 1Z n; value_def a 1Z; size_def a; size_def (Some n :: days_of w); amount_of_def []; days_of_def w; days_of_def [];
  gives_def a 2Z (number_at l 2Z); gives_def a 3Z (number_at l 3Z);
  match x with
  | One _ -> ()
  | Months (y, m, n) -> from_to_def 1_970Z y 2_199Z; from_to_def 1Z m 12Z; from_to_def 1Z n 1_000Z; count_is y m; months_told (count_of y m) n a 2Z
  | Year y -> from_to_def 1_970Z y 2_199Z; count_is y 7Z; count_is (y + 1Z) 7Z; let k = count_of y 7Z in year_window_def y; month_window_def k (k + 12Z); first_is k; year_told y; gives_def a 2Z (month_first k); gives_def a 3Z (month_first k + (if month_long (12Z * y + 13Z) = 29Z then 366Z else 365Z))
  | Steps s -> from_to_def 1Z s.step 366Z; from_to_def 1Z s.length 366Z; same_steps_def l s; steps_told l s 0Z a; steps_counted s s.first; room_of_def s s.first

let (windows_told @ total) (l : word list) : {u : unit | windows_right l (windows_reply l)} =
  let a = windows_reply l in windows_right_def l a; windows_reply_def l; windows_question_def l; all_seven l;
  let r = [ { code = 11Z; holds_ = windows_window l }; { code = 12Z; holds_ = no_zone (number_at l 7Z) }; { code = 13Z; holds_ = windows_size l } ] in
  ends_right_def (windows_question l) r (windows_say l a) a; first_reason_def r; first_reason_def [ { code = 12Z; holds_ = no_zone (number_at l 7Z) }; { code = 13Z; holds_ = windows_size l } ]; first_reason_def [ { code = 13Z; holds_ = windows_size l } ]; first_reason_def [];
  alone_told 2Z; alone_told 11Z; alone_told 12Z; alone_told 13Z; amount_def []; words_from_def l 0Z; words_up l; amount_from l (if 8Z <= amount l then 8Z else 0Z);
  (let rest = words_from l 8Z in amount_def rest; match rest with [] -> () | _ :: more -> words_up more);
  word_on l 0Z; word_on l 1Z; word_on l 2Z; word_on l 3Z; word_on l 4Z; word_on l 5Z; word_on l 6Z; word_on l 7Z; outside_def 0Z (number_at l 1Z) 3Z; range_is 0Z (number_at l 6Z) 2Z; from_to_def 0Z (number_at l 6Z) 2Z; zone_is (number_at l 7Z);
  match l with
  | [ _; Word (Some way); Word (Some p); Word (Some q); Word (Some r); Word (Some s); Word (Some how); Word (Some _) ] ->
    way_of_def way p q r s how; outside_def 0Z how 2Z;
    (match way_of way p q r s how with
     | None -> ()
     | Some x -> same_ways_def l x; ways_window l x; if bad_ways x then () else begin ways_size l x; let w = windows_of x in begins_told (Some (amount_of w) :: days_of w); if bad_number x then () else ways_told l x (Some 0Z :: Some (amount_of w) :: days_of w) end)
  | _ -> ()

let rec (months_one @ total) (k : t) (n : {n : t | 0Z <= n}) (a : t option list) (b : t option list) (o : {o : t | 0Z <= o && same_before a b o && months_say k n a o && months_say k n b o}) : {u : unit | same_before a b (o + 2Z * n)} =
  months_say_def k n a o; months_say_def k n b o;
  if n = 0Z then () else begin one_more a b o (month_first k); one_more a b (o + 1Z) (month_first k + month_long k); months_one (k + 1Z) (n - 1Z) a b (o + 2Z) end
[@@decreases n]
let rec (steps_one @ total) (l : word list) (i : {i : t | 0Z <= i}) (n : {n : t | i <= n}) (a : t option list) (b : {b : t option list | same_before a b (2Z + 2Z * i) && steps_say l i n a && steps_say l i n b}) : {u : unit | same_before a b (2Z + 2Z * n)} =
  steps_say_def l i n a; steps_say_def l i n b; let from = number_at l 2Z + i * number_at l 4Z in let stop = from + number_at l 5Z in
  if n = i then () else begin one_more a b (2Z + 2Z * i) from; one_more a b (3Z + 2Z * i) (if number_at l 6Z = 0Z && number_at l 3Z < stop then number_at l 3Z else stop); steps_one l (i + 1Z) n a b end
[@@decreases n - i]
let (at_most @ total) (m : t) (n : {n : t | m <= n}) (s : {s : t | 1Z <= s}) : {u : unit | m * s <= n * s} = if m = n then () else apart m n s
let (one_number @ total) (room : t) (s : {s : t | 1Z <= s}) (n : {n : t | 0Z <= n && room < n * s && (n = 0Z || (n - 1Z) * s <= room)}) (m : {m : t | 0Z <= m && room < m * s && (m = 0Z || (m - 1Z) * s <= room)}) : {u : unit | n = m} =
  if n < m then at_most n (m - 1Z) s else if m < n then at_most m (n - 1Z) s else ()
let (says_one @ total) (l : word list) (a : {a : t option list | gives a 0Z 0Z && windows_say l a}) (b : {b : t option list | gives b 0Z 0Z && windows_say l b && windows_question l && not (windows_window l) && not (windows_size l)}) : {u : unit | a === b} =
  windows_size_def l; outside_def 1Z (number_at l 4Z) 1_000Z;
  windows_say_def l a; windows_say_def l b; windows_question_def l; windows_window_def l; let way = number_at l 1Z in outside_def 0Z way 3Z; let n = value a 1Z in let m = value b 1Z in
  same_before_def a b 0Z; one_more a b 0Z 0Z; values_up a; values_up b; outside_def 1Z (number_at l 4Z) 366Z;
  (if way = 3Z then begin let room = number_at l 3Z - number_at l 2Z - (if number_at l 6Z = 2Z then number_at l 5Z else 0Z) in one_number room (number_at l 4Z) n m end else ());
  one_more a b 1Z n;
  (if way = 0Z then begin one_more a b 2Z (number_at l 2Z); one_more a b 3Z (number_at l 3Z) end
   else if way = 1Z then months_one (12Z * number_at l 2Z + number_at l 3Z - 1Z) n a b 2Z
   else if way = 2Z then begin let k = 12Z * number_at l 2Z + 6Z in one_more a b 2Z (month_first k); one_more a b 3Z (month_first k + (if month_long (12Z * number_at l 2Z + 13Z) = 29Z then 366Z else 365Z)) end
   else steps_one l 0Z n a b);
  same_list a b
let (windows_one @ total) (l : word list) (a : {a : t option list | windows_right l a}) (b : {b : t option list | windows_right l b}) : {u : unit | a === b} =
  windows_right_def l a; windows_right_def l b; let r = [ { code = 11Z; holds_ = windows_window l }; { code = 12Z; holds_ = no_zone (number_at l 7Z) }; { code = 13Z; holds_ = windows_size l } ] in
  first_reason_def r; first_reason_def [ { code = 12Z; holds_ = no_zone (number_at l 7Z) }; { code = 13Z; holds_ = windows_size l } ]; first_reason_def [ { code = 13Z; holds_ = windows_size l } ];
  ends_one (windows_question l) r a b (windows_say l a) (windows_say l b) (fun _ -> says_one l a b)

(* {1 The images of a window} *)

let rec (many_up @ total) (l : image list) : {u : unit | 0Z <= many l} = many_def l; match l with [] -> () | _ :: r -> many_up r
let rec (images_are @ total) (w : word list) : {u : unit | are_images w === are_pairs w && (not (are_pairs w) || amount w = 2Z * many (images_of w))} =
  are_images_def w; are_pairs_def w; amount_def w; images_of_def w; many_def (images_of w); match w with [] -> () | _ :: rest -> amount_def rest; (match rest with [] -> () | _ :: more -> images_are more)
let rec (times_are @ total) (w : {w : word list | are_pairs w}) : {u : unit | are_times (images_of w) === not (odd_time w)} =
  are_pairs_def w; images_of_def w; are_times_def (images_of w); odd_time_def w; match w with Word (Some time) :: _ :: rest -> is_time_def time; range_is 0Z time 10_000_000_000_000Z; times_are rest | _ -> ()
let rec (inside_are @ total) (zone : t) (win : window) (w : {w : word list | are_pairs w}) :
    {u : unit | let found = inside zone win (images_of w) in many found = number_in_window win.from win.behind zone w && stand_in win.from win.behind zone w (images_put found)} =
  are_pairs_def w; let l = images_of w in let found = inside zone win l in images_of_def w; inside_def zone win l; many_def found; number_in_window_def win.from win.behind zone w; images_put_def found; stand_in_def win.from win.behind zone w (images_put found);
  match w with
  | Word (Some time) :: Word v :: rest -> in_is zone win time; flag_def (falls_in win.from win.behind zone time); same_value_def v v; inside_are zone win rest
  | _ -> ()
let (images_told @ total) (l : word list) : {u : unit | images_right l (images_reply l)} =
  let a = images_reply l in images_right_def l a; images_reply_def l; images_question_def l; all_four l; let w = words_from l 5Z in
  let c1 = { code = 11Z; holds_ = no_window (number_at l 1Z) (number_at l 2Z) } in let c2 = { code = 12Z; holds_ = no_zone (number_at l 3Z) } in let c3 = { code = 13Z; holds_ = 100_001Z <= number_at l 4Z } in let c4 = { code = 14Z; holds_ = odd_time w } in
  ends_right_def (images_question l) [ c1; c2; c3; c4 ] (images_say l a) a; first_reason_def [ c1; c2; c3; c4 ]; first_reason_def [ c2; c3; c4 ]; first_reason_def [ c3; c4 ]; first_reason_def [ c4 ]; first_reason_def [];
  alone_told 2Z; alone_told 11Z; alone_told 12Z; alone_told 13Z; alone_told 14Z; words_from_def l 0Z; words_up l; amount_from l (if 5Z <= amount l then 5Z else 0Z);
  word_on l 0Z; word_on l 1Z; word_on l 2Z; word_on l 3Z; word_on l 4Z; amount_def [];
  match l with
  | _ :: Word (Some from) :: Word (Some behind) :: Word (Some zone) :: Word (Some n) :: rest ->
    let win = { from; behind } in window_is win; zone_is zone; images_are rest;
    if are_pairs rest then begin times_are rest; inside_are zone win rest; let found = inside zone win (images_of rest) in let v = Some (many found) in begins_told (v :: images_put found); images_say_def l (Some 0Z :: v :: images_put found); same_value_def v v end else ()
  | _ -> ()

let (value_one @ total) (v : t option) (w : t option) (x : {x : t option | same_value v x && same_value w x}) : {u : unit | v === w} = same_value_def v x; same_value_def w x
let rec (stand_one @ total) (from : t) (behind : t) (zone : t) (w : word list) (r : {r : t option list | stand_in from behind zone w r}) (s : {s : t option list | stand_in from behind zone w s}) : {u : unit | r === s} =
  stand_in_def from behind zone w r; stand_in_def from behind zone w s;
  match w with
  | Word (Some time) :: Word v :: rest ->
    if falls_in from behind zone time then (match r, s with _ :: x :: r, _ :: y :: s -> value_one x y v; stand_one from behind zone rest r s | _ -> ()) else stand_one from behind zone rest r s
  | _ -> ()
let (first_same @ total) (a : {a : t option list | gives a 0Z 0Z}) (b : {b : t option list | gives b 0Z 0Z}) : {u : unit | match a, b with x :: _, y :: _ -> x === Some 0Z && y === x | _ -> false} = gives_def a 0Z 0Z; gives_def b 0Z 0Z; out_def a 0Z; out_def b 0Z
let (images_one @ total) (l : word list) (a : {a : t option list | images_right l a}) (b : {b : t option list | images_right l b}) : {u : unit | a === b} =
  images_right_def l a; images_right_def l b; let from = number_at l 1Z in let behind = number_at l 2Z in let zone = number_at l 3Z in let w = words_from l 5Z in
  let r = [ { code = 11Z; holds_ = no_window from behind }; { code = 12Z; holds_ = no_zone zone }; { code = 13Z; holds_ = 100_001Z <= number_at l 4Z }; { code = 14Z; holds_ = odd_time w } ] in
  ends_one (images_question l) r a b (images_say l a) (images_say l b) (fun _ ->
    first_same a b; images_say_def l a; images_say_def l b; match a, b with _ :: n :: r, _ :: m :: s -> value_one n m (Some (number_in_window from behind zone w)); stand_one from behind zone w r s | _ -> ())
