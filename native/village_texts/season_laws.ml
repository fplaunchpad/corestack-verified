(* Section 4: the sums of the definition, over spans of day numbers, are those of plain_answers.ml, which goes from day to day. *)
open Bigint
open Cell_spec
open Rule_spec
open Question_spec
open Plain
open Plain_answers
open Place_laws
open Refusal_laws
open Cell_laws

(* {1 A sum of fractions}  [common_length] is a common denominator. *)

let (divides @ total) (n : {n : t | 1Z <= n && n <= 31Z}) : {u : unit | common_length () / n * n = common_length ()} =
  common_length_def (); if n = 1Z then () else if n = 2Z then () else if n = 3Z then () else if n = 4Z then () else if n = 5Z then () else if n = 6Z then () else if n = 7Z then () else if n = 8Z then () else if n = 9Z then () else if n = 10Z then () else if n = 11Z then () else if n = 12Z then () else if n = 13Z then () else if n = 14Z then () else if n = 15Z then () else if n = 16Z then () else if n = 17Z then () else if n = 18Z then () else if n = 19Z then () else if n = 20Z then () else if n = 21Z then () else if n = 22Z then () else if n = 23Z then () else if n = 24Z then () else if n = 25Z then () else if n = 26Z then () else if n = 27Z then () else if n = 28Z then () else if n = 29Z then () else if n = 30Z then () else ()
let (three @ total) (a : t) (b : t) (c : t) : {u : unit | (a * b) * c = a * (b * c) && (a * b) * c = (a * c) * b} = ()
let (spread @ total) (a : t) (b : t) (c : t) : {u : unit | (a + b) * c = a * c + b * c} = ()
(* When top / under = sum / whole, then so with v * d / n added on the left and v * d * part / whole on the right, where part = whole / n. *)
let (cross @ total) (top : t) (under : t) (sum : t) (whole : {w : t | top * w = sum * under}) (n : t) (part : {p : t | p * n = whole}) (v : t) (d : t) : {u : unit | (top * n + v * d * under) * whole = (sum + v * (d * part)) * (under * n)} =
  let e = v * d * under in let f = v * (d * part) in let g = under * n in
  let _ : {u : unit | (top * n + e) * whole = (sum * under) * n + e * whole} = spread (top * n) e whole; three top n whole in
  let _ : {u : unit | (sum + f) * g = (sum * under) * n + f * g} = spread sum f g; three sum under n in
  let _ : {u : unit | f = (v * d) * part} = three v d part in
  let _ : {u : unit | f * g = (v * d) * (part * g)} = three (v * d) part g in
  let _ : {u : unit | part * g = under * whole} = three part n under; three n part under in
  three (v * d) under whole
let (positive @ total) (a : {a : t | 0Z < a}) (b : {b : t | 0Z < b}) : {u : unit | 0Z < a * b} = ()
let (smaller_than @ total) (a : t) (b : {b : t | b <= a}) (k : {k : t | 0Z < k}) : {u : unit | b * k <= a * k} = ()
(* Two equal fractions have the same nearest whole number. *)
let (nearest_same @ total) (p : t) (q : {q : t | 0Z < q}) (s : t) (k : {k : t | 0Z < k && p * k = s * q}) (r : {r : t | is_nearest p q r}) : {u : unit | is_nearest s k r} =
  is_nearest_def p q r; is_nearest_def s k r;
  let x = 2Z * s - k in let y = 2Z * (r * k) in let e = 2Z * p - q in let f = 2Z * (r * q) in
  let _ : {u : unit | x * q = e * k && y * q = f * k && (2Z * s + k) * q = (2Z * p + q) * k} = () in
  let _ : {u : unit | e * k < f * k} = positive (f - e) k in
  (if y <= x then smaller_than x y q else ()); (if 2Z * s + k < y then begin positive (y - (2Z * s + k)) q; smaller_than (2Z * p + q) f k end else ())

(* {1 The places of a season} *)

(* Periods with a day that there is and from 1 to 31 days. *)
let[@def] rec are_right (xs : line list) : bool = match xs with [] -> true | x :: r -> Words_spec.is_date (field x.nums 0Z) (field x.nums 1Z) (field x.nums 2Z) && 1Z <= field x.nums 3Z && field x.nums 3Z <= 31Z && are_right r
let rec (right_told @ total) (last : t) (xs : {xs : line list | lines_right 4Z 1Z last xs && dates_right xs}) (l : word list) (p : {p : t | lines_stand l p 5Z 0Z xs}) : {u : unit | are_right xs} =
  first_line l p 5Z 0Z xs; lines_right_def 4Z 1Z last xs; dates_right_def xs; are_right_def xs;
  match xs with
  | [] -> ()
  | x :: r ->
    period_is l p x; right_told last r l (p + 5Z); let a = x.nums in length_def a; field_def a 3Z; numbers_right_def 4Z 1Z 0Z a;
    (match a with [] -> () | _ :: a -> length_def a; field_def a 2Z; numbers_right_def 4Z 1Z 1Z a; (match a with [] -> () | _ :: a -> length_def a; field_def a 1Z; numbers_right_def 4Z 1Z 2Z a;
      (match a with [] -> () | _ :: a -> length_def a; field_def a 0Z; numbers_right_def 4Z 1Z 3Z a; (match a with [] -> () | v :: _ -> range_of_def 4Z 1Z 3Z; fits_def (range_of 4Z 1Z 3Z) v; from_to_def 1Z v 31Z))))

type which = { y : t; s : t; by_days : bool }
let[@def transparent] is_which (l : word list) (w : which) : bool = (w.s = 0Z || w.s = 1Z || w.s = 2Z) && (if w.by_days then shares_out l else not (shares_out l))
(* The period [x] at place [p] in the season. *)
let (one_place @ total) (l : word list) (w : {w : which | is_which l w}) (p : t) (x : {x : line | line_stands l p 5Z 0Z x && Words_spec.is_date (field x.nums 0Z) (field x.nums 1Z) (field x.nums 2Z) && 1Z <= field x.nums 3Z}) :
    {u : unit | let z = season w.y w.s in let d = (period x).days in common d z = days_of l w.y w.s p && is_place l w.y w.s p === (if w.by_days then common d z > 0Z else begins_in d z)
      && (period x).value.why = (if number_at l (p + 4Z) = gone () then 4Z else 0Z) && (period x).value.v = number_at l (p + 4Z) && d.behind - d.first = number_at l (p + 3Z)} =
  period_is l p x; let b = day_at l p in Calendar_laws.day_is b; Calendar_laws.days_are w.y w.s b (number_at l (p + 3Z)); Calendar_laws.season_is w.y w.s b; is_place_def l w.y w.s p; days_of_def l w.y w.s p; begins_in_def (period x).days (season w.y w.s); period_def x; plain_is (field x.nums 4Z)

let rec (places_told @ total) (l : word list) (w : {w : which | is_which l w}) (p : t) (xs : {xs : line list | lines_stand l p 5Z 0Z xs && are_right xs}) :
    {u : unit | let z = season w.y w.s in let ps = periods xs in let c = values (places w.by_days z ps) in let m = how_many xs in let sum (what : t) = added l w.y w.s what p m in
      count c = sum 1Z && knowns c = sum 2Z && first_missing c = (if knowns c = count c then 0Z else 4Z) && known_days z ps = sum 4Z && (w.by_days || known_sum c = sum 3Z)} =
  let y = w.y in let s = w.s in let z = season y s in let ps = periods xs in let q = places w.by_days z ps in let c = values q in let m = how_many xs in
  first_line l p 5Z 0Z xs; are_right_def xs; periods_def xs; places_def w.by_days z ps; values_def q; count_def c; knowns_def c; first_missing_def c; known_sum_def c; known_days_def z ps; count_up c;
  added_def l y s 1Z p m; added_def l y s 2Z p m; added_def l y s 3Z p m; added_def l y s 4Z p m;
  match xs with
  | [] -> ()
  | x :: r ->
    one_place l w p x; period_is l p x; places_told l w (p + 5Z) r; adds_def l y s 1Z p; adds_def l y s 2Z p; adds_def l y s 3Z p; adds_def l y s 4Z p; count_up (values (places w.by_days z (periods r))); one_if_def ((period x).value.why = 0Z)
let rec (last_told @ total) (l : word list) (w : {w : which | is_which l w}) (p : t) (xs : {xs : line list | lines_stand l p 5Z 0Z xs && are_right xs}) (v : t) :
    {u : unit | let c = values (places w.by_days (season w.y w.s) (periods xs)) in last_value l w.y w.s p (how_many xs) v = (if knowns c = 0Z then v else last_known c)} =
  let y = w.y in let s = w.s in let z = season y s in let ps = periods xs in let q = places w.by_days z ps in let c = values q in
  first_line l p 5Z 0Z xs; are_right_def xs; periods_def xs; places_def w.by_days z ps; values_def q; knowns_def c; last_known_def c; last_value_def l y s p (how_many xs) v;
  match xs with
  | [] -> ()
  | x :: r -> one_place l w p x; period_is l p x; let d = values (places w.by_days z (periods r)) in count_up d; one_if_def ((period x).value.why = 0Z);
    last_told l w (p + 5Z) r (if is_place l y s p && number_at l (p + 4Z) <> gone () then number_at l (p + 4Z) else v)
(* One more period in the sum: [g] and [e] are the sums with it, and [f] and [d] those without. *)
let (one_more @ total) (f : {f : fraction | 0Z < f.under}) (d : {d : t | f.over_ * common_length () = d * f.under}) (n : {n : t | 1Z <= n && n <= 31Z}) (v : t) (days : t)
    (g : {g : fraction | g.over_ = f.over_ * n + v * days * f.under && g.under = f.under * n}) (e : {e : t | e = d + v * (days * (common_length () / n))}) : {u : unit | 0Z < g.under && g.over_ * common_length () = e * g.under} =
  divides n; positive f.under n; cross f.over_ f.under d (common_length ()) n (common_length () / n) v days
let rec (shares_told @ total) (l : word list) (w : {w : which | is_which l w && w.by_days}) (p : t) (xs : {xs : line list | lines_stand l p 5Z 0Z xs && are_right xs}) :
    {u : unit | let z = season w.y w.s in let f = by_days_sum z (places true z (periods xs)) in 0Z < f.under && f.over_ * common_length () = added l w.y w.s 3Z p (how_many xs) * f.under} =
  let y = w.y in let s = w.s in let z = season y s in
  first_line l p 5Z 0Z xs; are_right_def xs;
  match xs with
  | [] -> periods_def xs; places_def true z []; by_days_sum_def z []; added_def l y s 3Z p 0Z
  | x :: r ->
    one_place l w p x; period_is l p x; shares_told l w (p + 5Z) r; let ps = periods xs in let q = places true z ps in let f = by_days_sum z (places true z (periods r)) in let g = by_days_sum z q in
    let d = added l y s 3Z (p + 5Z) (how_many r) in let e = added l y s 3Z p (how_many xs) in
    let n = number_at l (p + 3Z) in let v = number_at l (p + 4Z) in let days = days_of l y s p in
    if not (is_place l y s p) || v = gone () then begin
      let _ : {u : unit | g === f && e = d} = periods_def xs; places_def true z ps; by_days_sum_def z q; added_def l y s 3Z p (how_many xs); adds_def l y s 3Z p in () end
    else begin
      let _ : {u : unit | g.over_ = f.over_ * n + v * days * f.under && g.under = f.under * n && e = d + v * (days * (common_length () / n))} = periods_def xs; places_def true z ps; by_days_sum_def z q; added_def l y s 3Z p (how_many xs); adds_def l y s 3Z p in
      one_more f d n v days g e end

(* {1 The figures} *)

let (season_told @ total) (l : word list) (y : t) (s : {s : t | s = 0Z || s = 1Z || s = 2Z}) (xs : {xs : line list | lines_stand l 8Z 5Z 0Z xs && are_right xs && number_at l 7Z = how_many xs && 0Z <= number_at l 3Z && number_at l 3Z <= 1Z && 0Z <= number_at l 4Z && number_at l 4Z <= 1Z})
    (a : t list) (o : t) (rest : {r : t list | is_tail a o (season_figure (number_at l 3Z) (number_at l 4Z) (number_at l 5Z) (season y s) (periods xs) r)}) : {u : unit | season_says l y s a o && is_tail a (o + 6Z) rest} =
  let set = number_at l 3Z in let take = number_at l 4Z in let gaps = number_at l 5Z in let z = season y s in let ps = periods xs in let by_days = set = 1Z && take = 0Z in let w = { y; s; by_days } in
  shares_out_def l; season_figure_def set take gaps z ps rest; season_says_def l y s a o; let p = places by_days z ps in let c = values p in let f = by_days_sum z p in let m = how_many xs in
  places_told l w 8Z xs; gaps_are gaps c; count_up c; let why = gap_reason gaps c in let v = if take = 1Z then last_known c else if by_days then nearest f.over_ f.under else known_sum c in over_is why v;
  let r4 = z.behind - z.first :: rest in let r3 = known_days z ps :: r4 in let r2 = count c :: r3 in let r1 = knowns c :: r2 in let sum = added l y s 3Z 8Z m in
  (if take = 1Z then begin last_told l w 8Z xs 0Z; figure_told a o (over why v) r1 why (last_value l y s 8Z m 0Z) end
   else begin
     let q = if by_days then common_length () else 1Z in common_length_def ();
     (if by_days then begin shares_told l w 8Z xs; nearest_is f.over_ f.under; nearest_same f.over_ f.under sum q v end else is_nearest_def sum 1Z v); quotient_told a o (over why v) r1 why sum q end);
  one_told a (o + 2Z) (knowns c) r2; one_told a (o + 3Z) (count c) r3; one_told a (o + 4Z) (known_days z ps) r4; one_told a (o + 5Z) (z.behind - z.first) rest; Calendar_laws.season_long y s
let rec (seasons_told @ total) (l : word list) (y : t) (xs : {xs : line list | lines_stand l 8Z 5Z 0Z xs && are_right xs && number_at l 7Z = how_many xs && 0Z <= number_at l 3Z && number_at l 3Z <= 1Z && 0Z <= number_at l 4Z && number_at l 4Z <= 1Z})
    (a : t list) (o : {o : t | is_tail a o (seasons (number_at l 3Z) (number_at l 4Z) (number_at l 5Z) (periods xs) y (number_at l 2Z))}) : {u : unit | seasons_say l y 0Z a o} =
  let set = number_at l 3Z in let take = number_at l 4Z in let gaps = number_at l 5Z in let last = number_at l 2Z in let ps = periods xs in
  seasons_def set take gaps ps y last; is_tail_def a o []; seasons_say_def l y 0Z a o; seasons_say_def l y 1Z a (o + 6Z); seasons_say_def l y 2Z a (o + 12Z);
  if y <= last then begin
    let r3 = seasons set take gaps ps (y + 1Z) last in let r2 = season_figure set take gaps (season y 2Z) ps r3 in let r1 = season_figure set take gaps (season y 1Z) ps r2 in
    season_told l y 0Z xs a o r1; season_told l y 1Z xs a (o + 6Z) r2; season_told l y 2Z xs a (o + 12Z) r3; seasons_told l (y + 1Z) xs a (o + 18Z) end
  else ()
[@@decreases if y <= number_at l 2Z then number_at l 2Z - y + 1Z else 0Z]
