(* What the definition says in other words. *)
open Values
open Indices_spec
open Onset_spec

type day = {d : int | 0 <= d && d <= 116}

(* {1 Two days in a row} *)

(* A day that is found is the second of two wet days, and none before it from [d] on is. When none is found, no day is. *)
let rec (first_is_pair @ total) (i : input) (w : where) (y : int) (d : {d : int | 0 <= d && d <= 117}) :
    {u : unit | d <= first i w y d && first i w y d <= 117 && (first i w y d = 117 || pair i w y (first i w y d))} =
  first_def i w y d; if d = 117 || pair i w y d then () else first_is_pair i w y (d + 1)
[@@decreases let d : int = d in 117 - d]

let rec (none_before @ total) (i : input) (w : where) (y : int) (d : day) (j : {j : int | d <= j && j < first i w y d}) :
    {u : unit | not (is_wet i w y (j - 1) && is_wet i w y j) || j = 0} =
  first_def i w y d; pair_def i w y j; first_is_pair i w y d;
  if pair i w y d then () else if j = d then () else none_before i w y (d + 1) j
[@@decreases let d : int = d in 117 - d]

(* So the day found from a later day on is not earlier, and it is the same when it lies after that day. *)
let rec (later_start @ total) (i : input) (w : where) (y : int) (d : {d : int | 0 <= d && d <= 117}) (e : {e : int | d <= e && e
    <= 117}) :
    {u : unit | first i w y d <= first i w y e && (first i w y d < e || first i w y e = first i w y d)} =
  first_def i w y d; first_is_pair i w y e;
  if d = e then () else if pair i w y d then () else later_start i w y (d + 1) e
[@@decreases let d : int = d in 117 - d]

(* {1 Rounding, latitude and dates} *)

let (least_2 @ total) (a : {a : int | -1_000_000 <= a && a <= 1_000_000}) :
    {u : unit | 0 <= up a 2 && a <= 2 * up a 2 && (up a 2 = 0 || 2 * (up a 2 - 1) < a) && up a 2 <= 1_000_000} =
  up_def a 2
let (least_20 @ total) (a : {a : int | -1_000_000 <= a && a <= 1_000_000}) :
    {u : unit | 0 <= up a 20 && a <= 20 * up a 20 && (up a 20 = 0 || 20 * (up a 20 - 1) < a) && up a 20 <= 1_000_000} =
  up_def a 20

(* Row [r] is centred on 50 - (r + 1/2) / 20 degrees. The days of travel are twice its degrees beyond 10, rounded up: with
   [n] fortieths of a degree for the latitude, the least whole number with n / 40 - 10 <= travel / 2. *)
let (travels @ total) (r : {r : int | 0 <= r && r < 3_600}) :
    {u : unit | 20 * latitude r = 40 * (20 * 50 - r) - 20 && latitude r - 400 <= 20 * travel r
      && (travel r = 0 || 20 * (travel r - 1) < latitude r - 400) && 0 <= travel r && travel r <= 80} =
  latitude_def r; travel_def r; least_20 (latitude r - 400)

(* Day 0 is 7 May, day 15 is 22 May and day 116 is 31 August: the months before have 31, 28 or 29, 31 and 30 days, and May, June
   and July 31, 30 and 31. *)
let (dates @ total) (year : int) :
    {u : unit | day_of_year year 0 = 31 + (28 + leap_day year) + 31 + 30 + 7 && day_of_year year 15 = 31 + (28 + leap_day year)
    + 31 + 30 + 22
      && day_of_year year 116 = 31 + (28 + leap_day year) + 31 + 30 + 31 + 30 + 31 + 31} =
  day_of_year_def year 0; day_of_year_def year 15; day_of_year_def year 116

(* The week is the standard week of the drought indices that has the day. *)
let (in_week @ total) (year : int) (d : day) :
    {u : unit | week_start (leap_day year) (week_of d) <= day_of_year year d && day_of_year year d < week_start (leap_day year)
    (week_of d + 1)
      && 19 <= week_of d && week_of d <= 35} =
  let l = leap_day year in
  week_of_def d; day_of_year_def year d; leap_day_def year; week_start_def l (week_of d); week_start_def l (week_of d + 1)

(* {1 The onset of a cell} *)

type year = {y : int | 0 <= y && y <= 119}

(* In a good input each of the first [n] years has a Kerala date, and it is 22 May or later. *)
let rec (has_date @ total) (i : input) (n : {n : int | 0 <= n && kerala_dates i n}) (y : {y : int | 0 <= y && y < n}) :
    {u : unit | 15 <= kerala i y && kerala i y <= 116 && pair i Kerala y (kerala i y)} =
  kerala_dates_def i n; kerala_def i y; first_is_pair i Kerala y 15; if y = n - 1 then () else has_date i (n - 1) y
[@@decreases let n : int = n in n]

(* An onset with rain is a second wet day not before the earliest day. One without is the earliest day, or 31 August when
   that is past it, and no pair of wet days ends between the two. *)
let (from_means @ total) (i : input) (y : int) (r : int) (c : int) (e : {e : int | 0 <= e && e <= 100_000}) :
    {u : unit | let f : found = from i y r c e in 0 <= f.at && f.at <= 116
      && (if f.dry then f.at = smaller e 116 && (116 < e || first i (Cell (r, c)) y e = 117) else e <= f.at && pair i (Cell (r,
      c)) y f.at)} =
  from_def i y r c e; smaller_def e 116; if e <= 116 then first_is_pair i (Cell (r, c)) y e else ()

let (lag_range @ total) (i : input) (r : {r : int | 0 <= r && r < 3_600}) (c : int) (y : {y : int | 15 <= kerala i y && kerala i
    y <= 116}) :
    {u : unit | 0 <= lag i r c y && lag i r c y <= 101} =
  travels r; lag_def i r c y; smaller_def (kerala i y + travel r) 116; from_means i y r c (kerala i y + travel r)

(* {1 The median} *)

let rec (lags_range @ total) (i : input) (r : int) (c : int) (v : int) (n : {n : int | 0 <= n && n <= 200}) :
    {u : unit | 0 <= lags_to i r c v n && lags_to i r c v n <= n} =
  lags_to_def i r c v n; if n = 0 then () else lags_range i r c v (n - 1)
[@@decreases let n : int = n in n]

(* All lags are at most 101, and none is negative. *)
let rec (lags_all @ total) (i : input) (r : {r : int | 0 <= r && r < 3_600}) (c : int) (n : {n : int | 0 <= n && n <= 200 &&
    kerala_dates i n}) :
    {u : unit | lags_to i r c 116 n = n && lags_to i r c (-1) n = 0} =
  lags_to_def i r c 116 n; lags_to_def i r c (-1) n; kerala_dates_def i n;
  if n = 0 then () else begin has_date i n (n - 1); lag_range i r c (n - 1); lags_all i r c (n - 1) end
[@@decreases let n : int = n in n]

(* The number in place [k]: [k] lags or more are at most this, and fewer than [k] are lower. *)
let rec (ranked_from @ total) (i : input) (r : {r : int | 0 <= r && r < 3_600}) (c : int) (n : {n : int | 0 <= n && n <= 200 &&
    kerala_dates i n})
    (k : {k : int | 1 <= k && k <= n}) (v : {v : int | 0 <= v && v <= 116 && lags_to i r c (v - 1) n < k}) :
    {u : unit | let m : int = ranked i r c n k v in v <= m && m <= 116 && k <= lags_to i r c m n && lags_to i r c (m - 1) n < k} =
  ranked_def i r c n k v; lags_all i r c n;
  if v = 116 || k <= lags_to i r c v n then () else ranked_from i r c n k (v + 1)
[@@decreases let v : int = v in 116 - v]

(* The usual lag. For each of its two parts, half of the years or more are not above it, and half or more are not below it. *)
let (usual @ total) (i : input) (r : {r : int | 0 <= r && r < 3_600}) (c : int) (n : {n : int | 1 <= n && n <= 200 &&
    kerala_dates i n}) :
    {u : unit |
      let a : int = ranked i r c n (halved (n + 1)) 0 in let b : int = ranked i r c n (halved (n + 2)) 0 in
      twice_usual i r c n = a + b && 0 <= a && a <= 116 && 0 <= b && b <= 116
      && n <= 2 * lags_to i r c a n && n <= 2 * (n - lags_to i r c (a - 1) n)
      && n <= 2 * lags_to i r c b n && n <= 2 * (n - lags_to i r c (b - 1) n)} =
  twice_usual_def i r c n; halved_def (n + 1); halved_def (n + 2); lags_all i r c n;
  let g = halved (n + 1) in let h = halved (n + 2) in
  ranked_from i r c n g 0; ranked_from i r c n h 0;
  let a = ranked i r c n g 0 in let b = ranked i r c n h 0 in
  lags_range i r c a n; lags_range i r c (a - 1) n; lags_range i r c b n; lags_range i r c (b - 1) n

(* {1 The watershed} *)

let rec (tally_range @ total) (i : input) (y : int) (v : day) (n : {n : int | 0 <= n && n <= 100_000}) :
    {u : unit | let t : tally = tally i y v n in let s : tally = tally i y (v - 1) n in
      t.by = s.by + t.on && 0 <= s.by && s.by <= n && t.on <= n && 0 <= t.on_dry && t.on_dry <= t.on && t.on_dry <= t.dry_all &&
      t.by <= n && t.dry_all <= n} =
  tally_def i y v n; tally_def i y (v - 1) n;
  if n = 0 then () else tally_range i y v (n - 1)
[@@decreases let n : int = n in n]

(* The day of the watershed is the first by which half of its pixels have their onset, and some pixel has it on that day. *)
let rec (half_from @ total) (i : {i : input | 1 <= Iarray.length i.cells && Iarray.length i.cells <= 100_000}) (y : int)
    (all : {u : unit | (tally i y 116 (Iarray.length i.cells)).by = Iarray.length i.cells})
    (v : {v : int | 0 <= v && v <= 116 && 2 * (tally i y (v - 1) (Iarray.length i.cells)).by < Iarray.length i.cells}) :
    {u : unit | let m : int = half i y v in let n : int = Iarray.length i.cells in
      v <= m && m <= 116 && n <= 2 * (tally i y m n).by && 2 * (tally i y (m - 1) n).by < n && 1 <= (tally i y m n).on} =
  let n = Iarray.length i.cells in
  half_def i y v; tally_range i y v n;
  if v = 116 then () else if n <= 2 * (tally i y v n).by then () else half_from i y all (v + 1)
[@@decreases let v : int = v in 116 - v]

(* No pixel has its onset before the Kerala date, or after 31 August. *)
let (pixel_range @ total) (i : input) (y : {y : int | 1 <= y && y <= 119 && kerala_dates i (y + 1)}) (p : int)
    (r : {r : int | 0 <= r && r < 3_600 && r = pixel_row i p}) :
    {u : unit | let f : found = of_pixel i y p in kerala i y <= f.at && f.at <= 116} =
  let c = pixel_col i p in
  of_pixel_def i y p; onset_def i r c y; has_date i (y + 1) y; kerala_dates_def i (y + 1); travels r; usual i r c y;
  least_2 (twice_usual i r c y - 10); let m = up (twice_usual i r c y - 10) 2 in larger_def (travel r) m;
  let e = kerala i y + larger (travel r) m in smaller_def e 116; from_means i y r c e

type sound = {i : input | good i}

let rec (one_of @ total) (a : int iarray) (across : int) (down : int) (n : {n : int | 0 <= n && all_cells a across down n})
    (p : {p : int | 0 <= p && p < n}) : {u : unit | 0 <= item a p && row_in across (item a p) < down} =
  all_cells_def a across down n; if p = n - 1 then () else one_of a across down (n - 1) p
[@@decreases let n : int = n in n]

let rec (dates_before @ total) (i : input) (n : {n : int | 0 <= n && kerala_dates i n}) (m : {m : int | 0 <= m && m <= n}) :
    {u : unit | kerala_dates i m} =
  kerala_dates_def i n; if m = n then () else dates_before i (n - 1) m
[@@decreases let n : int = n in n]

let rec (tally_ends @ total) (i : sound) (y : {y : int | 1 <= y && y < year_count i}) (v : int) (n : {n : int | 0 <= n && n <=
    Iarray.length i.cells}) :
    {u : unit | (tally i y 116 n).by = n && (kerala i y <= v || (tally i y v n).by = 0)} =
  good_def i; satisfies_def i Years; satisfies_def i Place; satisfies_def i Pixels; satisfies_def i Kerala_date; year_count_def i;
  tally_def i y 116 n; tally_def i y v n;
  if n = 0 then () else begin
    let p : {p : int | p = n - 1 && 0 <= p} = n - 1 in
    one_of i.cells i.across i.down (Iarray.length i.cells) p; row_in_def i.across (item i.cells p); pixel_row_def i p;
    dates_before i (year_count i) (y + 1);
    pixel_range i y p (pixel_row i p); tally_ends i y v p
  end
[@@decreases let n : int = n in n]

(* The season in other words. Its day lies from the Kerala date, which is 22 May or later, to 31 August; some pixel has its
    onset on that day; half of the pixels or more have it by then, and less than half by the day before. *)
let (season_means @ total) (i : sound) (y : {y : int | 1 <= y && y < year_count i}) :
    {u : unit | let s : season = season i y in let m : int = half i y 0 in let n : int = Iarray.length i.cells in
      let l : int = leap_day s.year in
      142 + l <= s.kerala_day && s.kerala_day <= s.day && s.day <= 243 + l && s.day = day_of_year s.year m && s.week = week_of m
      && 21 <= s.week && s.week <= 35 && n <= 2 * (tally i y m n).by && 2 * (tally i y (m - 1) n).by < n && 1 <= s.on &&
      s.on_dry <= s.on} =
  good_def i; satisfies_def i Years; satisfies_def i Pixels; satisfies_def i Kerala_date; year_count_def i;
  let n = Iarray.length i.cells in
  has_date i (year_count i) y; tally_ends i y (-1) n; half_from i y () 0;
  let m = half i y 0 in
  tally_ends i y m n; season_def i y; week_of_def m; day_of_year_def (1981 + y) m; day_of_year_def (1981 + y) (kerala i y);
  leap_day_def (1981 + y); tally_range i y m n
