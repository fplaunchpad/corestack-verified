(* The answers of question_spec.ml to sections 4 and 6 are right by plain_answers.ml. *)
open Bigint
open Crop_spec
open Plain
open Plain_answers
open Read_laws

(* What a division gives. *)
let (between @ total) (x : t) (s : {s : t | 0Z < s}) (h : t) : {u : unit | (x / s = h) === (h * s <= x && x < h * s + s) && x mod s = x - x / s * s} =
  let q = x / s in let _ : {u : unit | q * s <= x && x < q * s + s} = () in if q < h then Point_laws.product (h - 1Z - q) s else if h < q then Point_laws.product (q - 1Z - h) s else ()

(* {1 The calendar} *)

let (january_is @ total) (y : t) : {u : unit | first_day y = january y && first_day (y + 1Z) = first_day y + days_in y} =
  january_def y; Seasons.first_is y; Seasons.first_is (y + 1Z); Seasons.one_more y; Seasons.days_before_def y; Seasons.leaps_before_def y
let (july_is @ total) (y : t) : {u : unit | first_of_july y = july y} =
  july_def y; first_of_july_def y; january_is y; january_is (y + 1Z); january_def (y + 1Z); days_in_def y

(* {1 Section 4} *)

let (shared_is @ total) (start : t) (stop : t) (shift : t) (y : t) : {u : unit | overlap shift start stop y = shared start stop shift y} =
  shared_def start stop shift y; overlap_def shift start stop y; begins_def shift y; begins_def shift (y + 1Z); july_is y; july_is (y + 1Z)
(* What holds for a year holds for one with a larger part, when all years looked at come later. *)
let rec (as_large @ total) (start : t) (stop : t) (shift : t) (y : t) (z : t) (from : {f : t | y < f && y < z && shared start stop shift z <= shared start stop shift y && none_larger start stop shift z f}) :
    {u : unit | none_larger start stop shift y from} =
  none_larger_def start stop shift y from; none_larger_def start stop shift z from; if from <= 2099Z then as_large start stop shift y z (from + 1Z) else ()
[@@decreases if from <= 2099Z then 2100Z - from else 0Z]
let rec (season_right @ total) (start : t) (stop : t) (shift : t) (y : {y : t | y <= 2099Z}) :
    {u : unit | let s = season_from shift start stop y 2099Z in y <= s.year && s.year <= 2099Z && s.part = shared start stop shift s.year && none_larger start stop shift s.year y} =
  let s = season_from shift start stop y 2099Z in season_from_def shift start stop y 2099Z; shared_is start stop shift y; none_larger_def start stop shift s.year y; none_larger_def start stop shift s.year (y + 1Z);
  if y < 2099Z then begin
    season_right start stop shift (y + 1Z); let later = season_from shift start stop (y + 1Z) 2099Z in if later.part <= s.part && s.year = y then as_large start stop shift y later.year (y + 1Z) else () end
  else ()
[@@decreases 2099Z - y]
(* Only one year is right. *)
let rec (looked_at @ total) (start : t) (stop : t) (shift : t) (y : t) (from : {f : t | none_larger start stop shift y f}) (z : {z : t | from <= z && z <= 2099Z}) :
    {u : unit | if z < y then shared start stop shift z < shared start stop shift y else shared start stop shift z <= shared start stop shift y} =
  none_larger_def start stop shift y from; if from < z then looked_at start stop shift y (from + 1Z) z else ()
[@@decreases z - from]
let (one_year @ total) (start : t) (stop : t) (shift : t) (y : {y : t | is_crop_year start stop shift y}) (z : {z : t | is_crop_year start stop shift z}) : {u : unit | y = z} =
  is_crop_year_def start stop shift y; is_crop_year_def start stop shift z; looked_at start stop shift y 1899Z z; looked_at start stop shift z 1899Z y
let (season_is @ total) (start : t) (stop : t) (shift : t) :
    {u : unit | let s = season_of shift start stop in 1899Z <= s.year && s.year <= 2099Z && is_crop_year start stop shift s.year && s.part = shared start stop shift s.year} =
  let s = season_of shift start stop in season_of_def shift start stop; season_right start stop shift 1899Z; is_crop_year_def start stop shift s.year
let (year_is @ total) (start : t) (stop : t) (shift : t) (y : t) : {u : unit | is_crop_year start stop shift y === ((season_of shift start stop).year = y)} =
  season_is start stop shift; if is_crop_year start stop shift y then one_year start stop shift y (season_of shift start stop).year else ()

(* {1 Section 6} *)

let rec (year_of_day @ total) (y : t) (day : {d : t | first_day y <= d}) : {u : unit | let r = year_from y (first_day y) day in january r <= day && day < january (r + 1Z)} =
  let next = first_day y + days_in y in year_from_def y (first_day y) day; january_is y; january_is (y + 1Z); days_in_def y; if next <= day then year_of_day (y + 1Z) day else ()
[@@decreases if first_day y < day then day - first_day y else 0Z]
let (cover_is @ total) (day : {d : t | -25_567Z <= d}) : {u : unit | let r = calendar_year day in january r <= day && day < january (r + 1Z)} =
  calendar_year_def day; january_is 1900Z; january_def 1900Z; year_of_day 1900Z day

let rec (counted @ total) (l : window list) : {u : unit | 0Z <= amount_of l && (amount_of l = 0Z) === (match l with [] -> true | _ -> false)} = amount_of_def l; match l with [] -> () | _ :: rest -> counted rest
(* The windows from the one with the number [m] on, counted from 0. *)
let rec (windows_right @ total) (first : {f : t | -25_567Z <= f}) (last : t) (a : t list) (n : t) (m : {m : t | 0Z <= m && n = m + amount_of (windows (first + 364Z * m) last)})
    (later : {r : t list | rest_at a (2Z + 3Z * m) === Question_spec.windows_out (windows (first + 364Z * m) last) r}) :
    {u : unit | m <= n && windows_are first a n m && rest_at a (2Z + 3Z * n) === later && (n = 0Z || first + 364Z * n <= last || n = m) && last < first + 364Z * n + 364Z
      && reached (first + 364Z * m) (windows (first + 364Z * m) last) = first + 364Z * n} =
  let s = first + 364Z * m in let l = windows s last in let p = 2Z + 3Z * m in
  windows_def s last; amount_of_def l; Question_spec.windows_out_def l later; reached_def s l; windows_are_def first a n m; counted (windows (s + 364Z) last);
  if s + 364Z <= last then begin step a p; step a (p + 1Z); step a (p + 2Z); cover_is s; windows_right first last a n (m + 1Z) later end else ()
[@@decreases let s = first + 364Z * m in if s <= last then last - s + 1Z else 0Z]

(* The dates: [m] of them from the one with the number [j] on. *)
let rec (skipped @ total) (a : t list) (p : {p : t | 0Z <= p}) (day : t) (m : {m : t | 0Z <= m}) (later : {r : t list | rest_at a p === steps day m r}) : {u : unit | rest_at a (p + m) === later} =
  steps_def day m later; step a p; if 0Z < m then skipped a (p + 1Z) (day + 14Z) (m - 1Z) later else ()
[@@decreases m]
let rec (steps_right @ total) (first : t) (a : t list) (p : {p : t | 0Z <= p}) (n : t) (j : {j : t | 0Z <= j}) (m : {m : t | 0Z <= m && j + m <= n && dates_are first a p n (j + m)})
    (later : {r : t list | rest_at a (p + j) === steps (first + 14Z * j) m r}) : {u : unit | dates_are first a p n j} =
  steps_def (first + 14Z * j) m later; step a (p + j); dates_are_def first a p n j; if 0Z < m then steps_right first a p n (j + 1Z) (m - 1Z) later else ()
[@@decreases m]
let rec (dates_right @ total) (first : t) (last : t) (a : t list) (p : {p : t | 0Z <= p}) (n : t) (m : {m : t | 0Z <= m && n = m + amount_of (windows (first + 364Z * m) last) && 1Z <= n - m && rest_at a (p + 26Z * m) === dates (windows (first + 364Z * m) last)}) :
    {u : unit | dates_are first a p (26Z * n + 1Z) (26Z * m) && amount a = p + 26Z * n + 1Z} =
  let s = first + 364Z * m in let l = windows s last in let j = 26Z * m in let all = 26Z * n + 1Z in
  windows_def s last; amount_of_def l; dates_def l;
  match l with [] -> () | w :: rest ->
    let later = (match rest with [] -> [ w.closes ] | _ -> dates rest) in amount_of_def rest; counted rest;
    skipped a (p + j) s 26Z later;
    (match rest with
     | [] -> step a (p + j + 26Z); step a (p + j + 27Z); dates_are_def first a p all (j + 26Z); dates_are_def first a p all (j + 27Z)
     | _ -> dates_right first last a p n (m + 1Z));
    steps_right first a p all j 26Z later
[@@decreases let s = first + 364Z * m in if s <= last then last - s + 1Z else 0Z]
let (series_right @ total) (first : {f : t | -25_567Z <= f}) (last : t) (a : {a : t list | let w = windows first last in rest_at a 1Z === amount_of w :: Question_spec.windows_out w (reached first w :: dates w)}) :
    {u : unit | series_is first last a} =
  let w = windows first last in let n = amount_of w in let later = reached first w :: dates w in
  step a 1Z; series_is_def first last a; windows_right first last a n 0Z later; counted w; let q = 2Z + 3Z * n in step a q; step a (q + 1Z);
  amount_of_def w; dates_def w; dates_are_def first a (3Z + 3Z * n) 0Z 0Z; windows_def first last;
  if n = 0Z then () else dates_right first last a (3Z + 3Z * n) n 0Z
