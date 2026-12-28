(* Section 3: the figures of rule_spec.ml are those that plain.ml says of the numbers of the line. *)
open Bigint
open Rule_spec
open Question_spec
open Plain
open Place_laws

(* {1 Rounding, the correction and the days} *)

let (rounds_is @ total) (a : t) (b : {b : t | 0Z < b}) : {u : unit | rounds a b (nearest a b)} =
  nearest_def a b; rounds_def a b (nearest a b);
  let _ : {u : unit | let m = nearest a b in m * (2Z * b) <= 2Z * a + b && 2Z * a + b < m * (2Z * b) + 2Z * b && m * (2Z * b) = 2Z * (m * b)} = () in ()

(* The table of the rule is the formula. The root of 3 lies between the two numbers that the last law puts into it, and both give the same. *)
let[@def] is_formula (root3 : t) (m : t) : bool = rate m = formula root3 m
let (rate_told @ total) (root3 : {r : t | r = 17_320_508_075_688_772Z || r = 17_320_508_075_688_773Z}) (m : {m : t | 1Z <= m && m <= 12Z}) : {u : unit | is_formula root3 m} =
  is_formula_def root3 m; rate_def m; formula_def root3 m; cosine_def m; sine_def m; sine_def (m + 3Z); sine_def (m - 9Z);
  if m = 1Z then () else if m = 2Z then () else if m = 3Z then () else if m = 4Z then () else if m = 5Z then () else if m = 6Z then () else if m = 7Z then ()
  else if m = 8Z then () else if m = 9Z then () else if m = 10Z then () else if m = 11Z then () else ()
let (root_told @ total) (u : unit) : {u : unit | let tens = 10_000_000_000_000_000Z in let low = 17_320_508_075_688_772Z in let high = 17_320_508_075_688_773Z in low * low < 3Z * (tens * tens) && 3Z * (tens * tens) < high * high} = ()
let (factor_is @ total) (i : {i : t | 1Z <= i && i <= 12Z}) : {u : unit | factor i = rate (calendar_month i)} =
  factor_def i; calendar_month_def i; let m = calendar_month i in rate_told 17_320_508_075_688_772Z m; is_formula_def 17_320_508_075_688_772Z m

let (leap_is @ total) (y : {y : t | 1_900Z <= y && y <= 2_098Z}) : {u : unit | is_leap (y + 1Z) === (leap_day y = 1Z) && year_days y = 365Z + leap_day y && 0Z <= leap_day y && leap_day y <= 1Z} =
  is_leap_def (y + 1Z); leap_day_def y; year_days_def y
let (days_are @ total) (y : {y : t | 1_900Z <= y && y <= 2_098Z}) (i : {i : t | 1Z <= i && i <= 12Z}) : {u : unit | month_days y i = month_length y i && 28Z <= month_length y i} =
  month_days_def y i; month_length_def y i; calendar_month_def i; leap_is y; let m = calendar_month i in days_in_def y m; days_in_def (y + 1Z) m
(* The months of a crop year have all its days. *)
let[@def] rec days_from (y : t) (i : t) : t = if 12Z < i then 0Z else month_days y i + days_from y (i + 1Z)
[@@decreases if i <= 12Z then 13Z - i else 0Z]
let (all_days @ total) (y : {y : t | 1_900Z <= y && y <= 2_098Z}) : {u : unit | days_from y 1Z = year_days y} =
  let d (i : {i : t | 1Z <= i && i <= 13Z}) : {u : unit | days_from y i = (if 12Z < i then 0Z else month_length y i + days_from y (i + 1Z))} = days_from_def y i; if i <= 12Z then days_are y i else () in
  let m (i : t) : {u : unit | month_length y i = (if i = 8Z then 28Z + leap_day y else if i = 3Z || i = 5Z || i = 10Z || i = 12Z then 30Z else 31Z)} = month_length_def y i in
  leap_is y; d 1Z; d 2Z; d 3Z; d 4Z; d 5Z; d 6Z; d 7Z; d 8Z; d 9Z; d 10Z; d 11Z; d 12Z; d 13Z; m 1Z; m 2Z; m 3Z; m 4Z; m 5Z; m 6Z; m 7Z; m 8Z; m 9Z; m 10Z; m 11Z; m 12Z

(* {1 The months} *)

(* The exact months from place [i] on. *)
let[@def] months_from (l : t list) (i : t) : t list = corrected_all (number_at l 3Z) i (rest_at l (3Z + i))
let (month_is @ total) (l : {l : t list | amount l = 16Z}) (i : {i : t | 1Z <= i && i <= 13Z}) :
    {u : unit | match months_from l i with [] -> i = 13Z | w :: rest -> i <= 12Z && w = corrected (number_at l 3Z) i (number_at l (3Z + i)) && rest === months_from l (i + 1Z)} =
  months_from_def l i; months_from_def l (i + 1Z); step l (3Z + i); corrected_all_def (number_at l 3Z) i (rest_at l (3Z + i)); amount_rest l (3Z + i); amount_def (rest_at l (3Z + i))

let rec (after_months @ total) (l : {l : t list | amount l = 16Z}) (a : t list) (tail : t list) (i : {i : t | 1Z <= i && i <= 13Z && rest_at a i === months_in_units (months_from l i) tail}) : {u : unit | rest_at a 13Z === tail} =
  month_is l i; months_in_units_def (months_from l i) tail; step a i; if i = 13Z then () else after_months l a tail (i + 1Z)
[@@decreases 13Z - i]
let rec (after_exact @ total) (l : {l : t list | amount l = 16Z}) (a : t list) (tail : t list) (i : {i : t | 1Z <= i && i <= 13Z && rest_at a (14Z + i) === put_before (months_from l i) tail}) : {u : unit | rest_at a 27Z === tail} =
  month_is l i; put_before_def (months_from l i) tail; step a (14Z + i); if i = 13Z then () else after_exact l a tail (i + 1Z)
[@@decreases 13Z - i]

let[@def] is_input (l : t list) : bool =
  amount l = 16Z && 1_900Z <= number_at l 2Z && number_at l 2Z <= 2_098Z && not (some_odd l 4Z 16Z 1Z 0Z 1_000_000Z) && not (odd 0Z 30_000Z (number_at l 3Z))
let rec (none_odd @ total) (l : t list) (i : t) (stop : t) (step : {s : t | 1Z <= s}) (low : t) (high : {h : t | not (some_odd l i stop step low h)}) (k : {k : t | 0Z <= k && i + k * step < stop}) :
    {u : unit | not (odd low high (number_at l (i + k * step)))} =
  some_odd_def l i stop step low high;
  if k = 0Z then () else begin let _ : {u : unit | i + k * step = i + step + (k - 1Z) * step && 0Z <= (k - 1Z) * step} = () in none_odd l (i + step) stop step low high (k - 1Z) end
[@@decreases if 0Z <= k then k else 0Z]
let (water_is @ total) (l : {l : t list | is_input l}) (i : {i : t | 1Z <= i && i <= 12Z}) :
    {u : unit | let aet = number_at l (3Z + i) in let x = number_at l 3Z in let w = corrected x i aet in
      if gone aet || gone x then gone w && is_missing w else not (gone w) && not (is_missing w) && 0Z <= w && w = 10_000_000_000Z * aet + factor i * x} =
  let aet = number_at l (3Z + i) in let x = number_at l 3Z in
  is_input_def l; none_odd l 4Z 16Z 1Z 0Z 1_000_000Z (i - 1Z); odd_def 0Z 1_000_000Z aet; odd_def 0Z 30_000Z x; corrected_def x i aet; is_missing_def aet; is_missing_def x; is_missing_def (corrected x i aet); missing_def (); fine_def ();
  factor_is i; rate_def (calendar_month i);
  if gone aet || gone x then () else begin let _ : {u : unit | 0Z <= factor i * x} = () in () end

let rec (months_told @ total) (l : {l : t list | is_input l}) (a : t list) (tail : t list) (more : t list)
    (i : {i : t | 1Z <= i && i <= 13Z && rest_at a i === months_in_units (months_from l i) tail && rest_at a (14Z + i) === put_before (months_from l i) more}) :
    {u : unit | let y = number_at l 2Z in let r = months_from l i in
      months_say l a i && known a i = months_there r && known_days y a i = days_sum y i r && known_water y a i = water_sum y i r && 0Z <= known a i && known a i <= 13Z - i && (known a i = 0Z || 28Z <= known_days y a i) && 0Z <= known_days y a i && 0Z <= known_water y a i} =
  let y = number_at l 2Z in let r = months_from l i in
  is_input_def l; month_is l i; months_in_units_def r tail; put_before_def r more; step a i; step a (14Z + i);
  months_say_def l a i; known_def a i; known_days_def y a i; known_water_def y a i; months_there_def r; days_sum_def y i r; water_sum_def y i r;
  if i = 13Z then () else begin
    months_told l a tail more (i + 1Z); water_is l i; days_are y i; month_says_def l a i; exact_at_def a i; one_if_def true; one_if_def false; fine_def ();
    let w = exact_at a i in in_units_def { over = w; under = 1Z }; is_missing_def w; missing_def (); rounds_is w 10_000_000_000Z;
    if gone w then () else begin let _ : {u : unit | 0Z <= month_length y i * w && month_length y i * w = w * month_days y i} = () in () end
  end
[@@decreases 13Z - i]

let (correct_told @ total) (l : t list) (gaps : gaps) (y : t) (x : t) (aets : {b : t list | let q = Correct (gaps, y, x, b) in stands l q && refusal q = 0Z}) :
    {u : unit | correct_answer l (0Z :: corrected_figures gaps y x aets)} =
  let q = Correct (gaps, y, x, aets) in let f = corrected_figures gaps y x aets in let a = 0Z :: f in
  stands_def l q; refusal_def q; is_input_def l; amount_up aets; in_range_def 1_900Z 2_098Z y; Refusal_laws.odd_is 0Z 30_000Z x; Refusal_laws.all_are l 4Z 0Z 1_000_000Z;
  corrected_figures_def gaps y x aets; correct_answer_def l a; months_from_def l 1Z; start a; step a 0Z;
  let r = months_from l 1Z in let year = corrected_year gaps y r in
  let more = [ year.over; year.under ] in let exact = put_before r more in let tail = in_units year :: months_there r :: exact in
  after_months l a tail 1Z; step a 13Z; step a 14Z; after_exact l a more 1Z; step a 27Z; step a 28Z; step a 29Z;
  months_told l a tail more 1Z; corrected_year_def gaps y r; gaps_of_def (number_at l 1Z); leap_is y;
  in_units_def year; is_missing_def year.over; missing_def (); fine_def ();
  let _ : {u : unit | let days = 365Z + leap_day y in let w = known_water y a 1Z in 0Z <= days * w && days * w = w * days && w * days = w * year_days y} = () in
  if is_missing year.over then () else rounds_is year.over (year.under * 10_000_000_000Z)
