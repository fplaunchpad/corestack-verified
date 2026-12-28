(* The onset a second time, on the numbers of the file.

   Of an accepted file number 1 is Y, 2 the season, 3 and 4 the first row and column of the part, 5 and 6 its rows H and columns W. With N = H W:
   number 16 + 3 (g - 1) is the limit of region g, and the next two are its speed and its margin;
   number 37 + p is the region of cell p and number 37 + N + p says whether it is in India, where p = W r + c for row r and column c of the part;
   number 37 + 2 N + 1404 y + 12 d + i is the rain at station i on day d of year y;
   number 37 + 2 N + 1404 Y + N (117 y + d) + p is the rain of cell p on that day.
   Year 0 is 1981, day 0 is 7 May and day 116 is 31 August. Rain is in micrometres, and so is a limit. *)
open Numbers
open Sums
open Common_spec
open Onset_spec
open Common_told

module Says = struct
  let[@def] area (b : bytes) = num b 5 * num b 6
  let[@def] station (b : bytes) (y : int) (d : int) (i : int) = num b (37 + 2 * area b + 1_404 * y + 12 * d + i)
  let[@def] rain (b : bytes) (y : int) (d : int) (r : int) (c : int) = num b (37 + 2 * area b + 1_404 * num b 1 + (117 * y + d) * area b + r * num b 6 + c)
  let[@def] region_of (b : bytes) (r : int) (c : int) = num b (37 + (r * num b 6 + c))
  let[@def] in_india (b : bytes) (r : int) (c : int) = num b (37 + area b + r * num b 6 + c) = 1
  let[@def] limit (b : bytes) (g : int) = num b (16 + 3 * (g - 1))
  let[@def] speed (b : bytes) (g : int) = num b (17 + 3 * (g - 1))
  let[@def] margin (b : bytes) (g : int) = num b (18 + 3 * (g - 1))

  (* {2 Kerala}  Stations with 15 mm or more are not counted one by one but as 12 less those with less rain or without a number. *)
  let[@def] rec dry_stations (b : bytes) (y : int) (d : int) (i : int) : int = if 0 < i then dry_stations b y d (i - 1) + (if station b y d (i - 1) < 15_000 then 1 else 0) else 0
  [@@decreases let i : int = i in if 0 < i then i else 0]
  type a_year = { of_ : bytes; no : int }
  (* The second of two days on each of which not more than 6 stations are dry. *)
  let[@def] pair_in_kerala : a_year @ total immutable -> (int -> bool) @ total = fun k d -> dry_stations k.of_ k.no d 12 <= 6 && dry_stations k.of_ k.no (d - 1) 12 <= 6
  (* 22 May is day 15. *)
  let[@def] kerala_day (b : bytes) (y : int) (k : int) = k <= 116 && is_first (pair_in_kerala { of_ = b; no = y }) 15 k

  (* {2 The rain around a cell}  Over all cells of the part: those of India that are at most 10 rows and 10 columns away. *)
  type around = { b_ : bytes; y_ : int; d_ : int; r_ : int; c_ : int }
  let[@def] close (a : int) (b : int) = a - b <= 10 && b - a <= 10
  type its_row = { k : around; row_ : int }
  let[@def] one_of_row : its_row @ total immutable -> (int -> int) @ total = fun q c -> if close q.row_ q.k.r_ && close c q.k.c_ && in_india q.k.b_ q.row_ c then 1 else 0
  let[@def] rain_of_row : its_row @ total immutable -> (int -> int) @ total = fun q c ->
    if close q.row_ q.k.r_ && close c q.k.c_ && in_india q.k.b_ q.row_ c then larger 0 (rain q.k.b_ q.k.y_ q.k.d_ q.row_ c) else 0
  let[@def] ones : around @ total immutable -> (int -> int) @ total = fun k r -> sum (one_of_row { k; row_ = r }) 0 (num k.b_ 6)
  let[@def] rains : around @ total immutable -> (int -> int) @ total = fun k r -> sum (rain_of_row { k; row_ = r }) 0 (num k.b_ 6)
  let[@def] how_many (k : around) = sum (ones k) 0 (num k.b_ 5)
  let[@def] how_much (k : around) = sum (rains k) 0 (num k.b_ 5)

  (* The mean of these cells is at least the limit. *)
  let[@def] wet (b : bytes) (l : int) (r : int) (c : int) (y : int) (d : int) = let k = { b_ = b; y_ = y; d_ = d; r_ = r; c_ = c } in 1 <= how_many k && l * how_many k <= how_much k
  type a_cell = { bb : bytes; l : int; rr : int; cc : int; yy : int }
  let[@def] pair : a_cell @ total immutable -> (int -> bool) @ total = fun k d -> wet k.bb k.l k.rr k.cc k.yy d && wet k.bb k.l k.rr k.cc k.yy (d - 1)

  (* {2 The search}  From day [e] on, for region [g]: the day given out, and its mark. *)
  let[@def] outcome (b : bytes) (g : int) (r : int) (c : int) (y : int) (e : int) (day : int) (mark : int) =
    let p = pair { bb = b; l = limit b g; rr = r; cc = c; yy = y } in
    if limit b g = -1 then mark = 2 && day <= e && day <= 116 && (day = e || day = 116)
    else (mark = 1 && day <= 116 && is_first p e day) || (mark = 3 && none p e 117 && day <= e && day <= 116 && (day = e || day = 116))

  (* {2 The lag of a year}  [n] whole days are enough for the way north when 10 speed n reaches 1599 - 2 row. *)
  let[@def] enough (b : bytes) (g : int) (r : int) (n : int) = 1_599 - 2 * (num b 3 + r) <= 10 * speed b g * n
  let[@def] is_way (b : bytes) (g : int) (r : int) (w : int) = 0 <= w && w <= 1_600 && enough b g r w && (w = 0 || not (enough b g r (w - 1)))
  (* [l] has a lag for each year from [y] up to and without [n]: the day of the search from the Kerala day and the way on, less the Kerala day. *)
  let[@def] rec are_lags (b : bytes) (g : int) (r : int) (c : int) (w : int) (y : int) (n : int) (l : (int * int * int) list) =
    match l with
    | [] -> n <= y
    | (k, day, mark) :: later -> y < n && kerala_day b y k && outcome b g r c y (k + w) day mark && are_lags b g r c w (y + 1) n later
  let[@def] rec lags_in (l : (int * int * int) list) : int list = match l with [] -> [] | (k, day, _) :: later -> (day - k) :: lags_in later

  (* {2 The line of a cell}  [w] is the way, [l] the earlier years, and [lo] and [hi] the two middle lags, which are one for an odd number of years. *)
  let[@def] middle (l : int list) (n : int) (lo : int) (hi : int) = if n <= 0 then lo = 0 && hi = 0 else at_place l (Int.Refined.div (n + 1) 2) lo && at_place l (Int.Refined.div (n + 2) 2) hi
  (* Day [e] is late enough: after the way north, and not more than the margin before the median of the lags. *)
  let[@def] late_enough (b : bytes) (g : int) (r : int) (k : int) (lo : int) (hi : int) (e : int) = k <= e && enough b g r (e - k) && lo + hi <= 2 * (e - k + margin b g)
  let[@def] is_line (b : bytes) (g : int) (r : int) (c : int) (k : int) (w : int) (l : (int * int * int) list) (lo : int) (hi : int) (e : int) (day : int) (week : int) (mark : int) =
    let n = num b 2 - 1_981 in
    kerala_day b n k && is_way b g r w && are_lags b g r c w 0 n l && middle (lags_in l) n lo hi
    && late_enough b g r k lo hi e && not (late_enough b g r k lo hi (e - 1)) && outcome b g r c n e day mark && 7 * (week - 19) <= day && day < 7 * (week - 18)
end
open Says

(* {1 The places} *)

type accepted = {b : bytes | refused b (job_of b) === None}
let (parts @ total) (b : accepted) : {u : unit | let j = job_of b in let n = num b 5 * num b 6 in
      1 <= num b 1 && num b 1 <= 120 && 1_981 <= num b 2 && num b 2 <= 1_980 + num b 1 && 0 <= num b 3 && num b 3 <= 4_000 && 1 <= num b 5 && num b 5 <= 1_000 && 1 <= num b 6 && num b 6 <= 1_000
      && 1 <= n && n <= 1_000_000 && cells j = n && area b = n && regions_at j = 37 && marks_at j = 37 + n && stations_at j = 37 + 2 * n && rain_at j = 37 + 2 * n + 1_404 * num b 1
      && j.years = num b 1 && j.season = num b 2 && j.row = num b 3 && j.down = num b 5 && j.across = num b 6 && table_right b 1 && marks_fit b j 0 n && dates_right b j 0 j.years
      && all_in b (-1) 2_000_000 (stations_at j) (count b)} =
  let j = job_of b in job_of_def b; refused_def b j; on_grid_def j.row j.col j.down j.across; cells_right_def b j; cells_def j; regions_at_def j; marks_at_def j; stations_at_def j; rain_at_def j; area_def b;
  if 1 <= j.down && j.down <= 1_000 && 1 <= j.across && j.across <= 1_000 then Place.inside 0 0 j.down j.across else ()

(* {1 The Kerala day} *)

type year_no = {y : int | 0 <= y && y <= 119}
type day_no = {d : int | 0 <= d && d <= 116}

let[@def] stations_right (b : bytes) = stations_at (job_of b) = 37 + 2 * area b
let rec (wet_stations @ total) (b : {b : bytes | stations_right b}) (y : year_no) (d : day_no) (i : {i : int | 0 <= i && i <= 12}) :
    {u : unit | sum (is_heavy { file = b; at = stations_at (job_of b) + 1_404 * y + 12 * d }) 0 i = i - dry_stations b y d i && 0 <= dry_stations b y d i && dry_stations b y d i <= i} =
  stations_right_def b; let q = { file = b; at = stations_at (job_of b) + 1_404 * y + 12 * d } in let f = is_heavy q in dry_stations_def b y d i; sum_def f 0 i;
  if 0 < i then begin wet_stations b y d (i - 1); split f 0 (i - 1) i; sum_def f (i - 1) i; sum_def f i i; is_heavy_def q (i - 1); station_def b y d (i - 1) end else ()
[@@decreases let i : int = i in i]

let (kerala_pair @ total) (b : {b : bytes | stations_right b}) (y : year_no) (d : {d : int | 1 <= d && d <= 116}) :
    {u : unit | let w = wet_in_kerala { b; j = job_of b; y } in (w (d - 1) && w d) = pair_in_kerala { of_ = b; no = y } d} =
  let k = { b; j = job_of b; y } in wet_in_kerala_def k d; wet_in_kerala_def k (d - 1); wet_stations b y d 12; wet_stations b y (d - 1) 12; pair_in_kerala_def { of_ = b; no = y } d

(* The first of two wet days, for the two ways to say what such days are. *)
let rec (first_is @ total) : (w : (int -> bool)) @ total -> (p : (int -> bool)) @ total -> (d : {d : int | 1 <= d && d <= 117}) ->
    (fact : ((d : {d : int | 1 <= d && d <= 116}) -> {u : unit | (w (d - 1) && w d) = p d})) @ total ->
    {u : unit | let f = first w d in d <= f && f <= 117 && (if f = 117 then none p d 117 else is_first p d f)} =
  fun w p d fact ->
  first_def w d; none_def p d d; is_first_def p d d;
  if d = 117 then () else begin
    fact d;
    if p d then () else begin first_is w p (d + 1) (fun d -> fact d); let f = first w (d + 1) in is_first_def p (d + 1) f; is_first_def p d f; none_front p d f end end
[@@decreases let d : int = d in 117 - d]

let (kerala_told @ total) (b : accepted) (y : {y : int | 0 <= y && y < num b 1}) : {u : unit | let k = kerala b (job_of b) y in 15 <= k && k <= 116 && kerala_day b y k} =
  let j = job_of b in parts b; stations_right_def b; kerala_def b j y; let k = { b; j; y } in let q = { of_ = b; no = y } in
  first_is (wet_in_kerala k) (pair_in_kerala q) 15 (fun d -> kerala_pair b y d);
  Onset_code.date_in b j 0 j.years y; kerala_day_def b y (kerala b j y)

(* {1 The box} *)

type row_no = {r : int | 0 <= r && r < 1_000}
let[@def] on_part (b : bytes) (r : int) (c : int) = 0 <= r && r < num b 5 && 0 <= c && c < num b 6

(* How many numbers the file has. *)
let (length_is @ total) (b : accepted) : {u : unit | let n = Bigint.of_int (num b 5 * num b 6) in let y = Bigint.of_int (num b 1) in
      Bigint.of_int (count b) = Bigint.add (Bigint.add 37Z (Bigint.mul 2Z n)) (Bigint.add (Bigint.mul 1_404Z y) (Bigint.mul (Bigint.mul 117Z y) n))} =
  let j = job_of b in parts b; job_of_def b; refused_def b j; fits_def b j; Size.wanted_def j; cells_right_def b j;
  let days (y : Bigint.t) (d : Bigint.t) (m : Bigint.t) (e : Bigint.t) :
      {u : unit | (d <> 117Z || Bigint.mul (Bigint.mul y d) m = Bigint.mul (Bigint.mul 117Z y) m) && (d <> 117Z || e <> 12Z || Bigint.mul (Bigint.mul y d) e = Bigint.mul 1_404Z y)} = () in
  days (Bigint.of_int j.rain_years) (Bigint.of_int j.rain_days) (Bigint.of_int j.rain_cells) (Bigint.of_int j.stations);
  days (Bigint.of_int j.station_years) (Bigint.of_int j.station_days) (Bigint.of_int j.stations) (Bigint.of_int j.stations)
(* The rain of a cell is a number of the file. *)
let (rain_place @ total) (b : accepted) (t : {t : int | 0 <= t && t < 117 * num b 1}) (p : {p : int | 0 <= p && p < num b 5 * num b 6}) :
    {u : unit | let n = num b 5 * num b 6 in let at = 37 + 2 * n + 1_404 * num b 1 + t * n + p in 37 + 2 * n <= at && at < count b && 0 <= t * n && t * n <= 14_040_000_000} =
  let n = num b 5 * num b 6 in parts b; Place.exact t n; length_is b;
  let x = Bigint.of_int t in let m = Bigint.of_int n in
  one_more x m; grow (Bigint.add x 1Z) (Bigint.mul 117Z (Bigint.of_int (num b 1))) m; grow x 14_040Z m

(* One cell of a row, in the definition and here. *)
type a_spot = {y : int | 0 <= y && y <= 119}
let (cell_is @ total) (b : accepted) (y : {y : a_spot | y < num b 1}) (d : day_no) (r : int) (c : {c : int | on_part b r c}) :
    {u : unit | let s = strip b (job_of b) (117 * y + d) r in is_heard s c = (if in_india b r c then 1 else 0) && rain_heard s c = (if in_india b r c then larger 0 (rain b y d r c) else 0)
      && 0 <= larger 0 (rain b y d r c) && larger 0 (rain b y d r c) <= 2_000_000} =
  let j = job_of b in let t = 117 * y + d in let s = strip b j t r in parts b; on_part_def b r c; Place.inside r c (num b 5) (num b 6);
  let p = r * num b 6 + c in rain_place b t p;
  strip_def b j t r; is_heard_def s c; rain_heard_def s c; in_india_def b r c; rain_def b y d r c;
  let at = 37 + 2 * area b + 1_404 * num b 1 + t * area b + r * num b 6 + c in larger_def 0 (num b at);
  Common.in_range b (-1) 2_000_000 (stations_at j) (count b) at

let[@def] spot_of (b : bytes) (l : int) (r : int) (c : int) (y : int) : spot = { f = b; q = job_of b; year = y; r; c; least = l }

(* Over the whole part, the cells that are not close count nothing. *)
let (box_told @ total) (b : accepted) (l : int) (r : int) (c : {c : int | on_part b r c}) (y : {y : a_spot | y < num b 1}) (d : day_no) :
    {u : unit | let k = { b_ = b; y_ = y; d_ = d; r_ = r; c_ = c } in counted (spot_of b l r c y) d = how_many k && fallen (spot_of b l r c y) d = how_much k} =
  let j = job_of b in parts b; let s = spot_of b l r c y in spot_of_def b l r c y; let k = { b_ = b; y_ = y; d_ = d; r_ = r; c_ = c } in
  how_many_def k; how_much_def k; counted_def s d; fallen_def s d; let x = box_of s d in box_of_def s d; on_part_def b r c;
  let down = num b 5 in let across = num b 6 in
  let from = low_side r in let upto = high_side r down in let west = low_side c in let east = high_side c across in
  low_side_def r; larger_def 0 (r - 10); high_side_def r down; smaller_def down (r + 11); low_side_def c; larger_def 0 (c - 10); high_side_def c across; smaller_def across (c + 11);
  let row (a : {a : int | 0 <= a && a < down}) : {u : unit | ones k a = (if from <= a && a < upto then row_count x a else 0) && rains k a = (if from <= a && a < upto then row_rain x a else 0)} =
    ones_def k a; rains_def k a; row_count_def x a; row_rain_def x a; let q = { k; row_ = a } in let t = strip b j x.image a in
    let one (e : {e : int | 0 <= e && e < across}) : {u : unit | one_of_row q e = (if from <= a && a < upto && west <= e && e < east then is_heard t e else 0) && rain_of_row q e = (if from <= a && a < upto && west <= e && e < east then rain_heard t e else 0)} =
      one_of_row_def q e; rain_of_row_def q e; close_def a r; close_def e c; on_part_def b a e; cell_is b y d a e in
    if from <= a && a < upto then begin only (is_heard t) (one_of_row q) west east across (fun e -> one e); only (rain_heard t) (rain_of_row q) west east across (fun e -> one e) end
    else begin all_zero (one_of_row q) 0 across (fun e -> one e); all_zero (rain_of_row q) 0 across (fun e -> one e) end in
  only (row_count x) (ones k) from upto down (fun a -> row a); only (row_rain x) (rains k) from upto down (fun a -> row a)

let (wet_told @ total) (b : accepted) (l : int) (r : int) (c : {c : int | on_part b r c}) (y : {y : a_spot | y < num b 1}) (d : day_no) : {u : unit | is_wet (spot_of b l r c y) d = wet b l r c y d} =
  let s = spot_of b l r c y in spot_of_def b l r c y; is_wet_def s d; wet_def b l r c y d; box_told b l r c y d

(* {1 The search} *)

let (outcome_told @ total) (b : accepted) (g : {g : int | 1 <= g && g <= 7}) (r : int) (c : {c : int | on_part b r c}) (y : {y : a_spot | y < num b 1}) (e : {e : int | 15 <= e}) :
    {u : unit | let f = search (spot_of b (limit b g) r c y) e in outcome b g r c y e f.day f.mark && 15 <= f.day && f.day <= 116} =
  let l = limit b g in let s = spot_of b l r c y in spot_of_def b l r c y; search_def s e; let f = search s e in outcome_def b g r c y e f.day f.mark; smaller_def e 116;
  let p = { bb = b; l; rr = r; cc = c; yy = y } in
  if l = -1 then () else if 116 < e then none_def (pair p) e 117 else
    first_is (is_wet s) (pair p) e (fun d -> pair_def p d; wet_told b l r c y d; wet_told b l r c y (d - 1))

(* {1 The way, the lags and the median} *)

let (setting_told @ total) (b : accepted) (g : {g : int | 1 <= g && g <= 7}) : {u : unit | let s = setting b g in s.limit = limit b g && s.speed = speed b g && s.margin = margin b g && setting_right s} =
  parts b; setting_def b g; limit_def b g; speed_def b g; margin_def b g; Onset_code.setting_in b 1 g

let (way_told @ total) (b : accepted) (g : {g : int | 1 <= g && g <= 7}) (r : {r : int | 0 <= r && r < num b 5}) : {u : unit | is_way b g r (way (num b 3 + r) (speed b g))} =
  parts b; setting_told b g; let s = speed b g in setting_right_def (setting b g); way_def (num b 3 + r) s; let w = way (num b 3 + r) s in
  up_told (1_599 - 2 * (num b 3 + r)) (10 * s); is_way_def b g r w; enough_def b g r w; enough_def b g r (w - 1); Place.exact (10 * s) w; if 0 < w then Place.exact (10 * s) (w - 1) else ();
  up_def (1_599 - 2 * (num b 3 + r)) (10 * s); if 1_600 < w then begin Place.exact (10 * s) (w - 1); grow 10Z (Bigint.of_int (10 * s)) (Bigint.of_int (w - 1)) end else ()

(* {1 The lags} *)

(* [n] lags from 0 to 116. *)
let[@def] rec are_small (l : int list) (n : int) = match l with [] -> n = 0 | x :: later -> 0 < n && 0 <= x && x <= 116 && are_small later (n - 1)

let rec (lags_told @ total) (b : accepted) (g : {g : int | 1 <= g && g <= 7}) (r : int) (c : {c : int | on_part b r c}) (k : {k : spot | k === spot_of b (limit b g) r c k.year}) (y : {y : int | 0 <= y}) (n : {n : int | y <= n && n < num b 1}) :
    {l : (int * int * int) list | let w = way (num b 3 + r) (speed b g) in are_lags b g r c w y n l && lags_in l === lags k w y n && are_small (lags_in l) (n - y)} =
  let w = way (num b 3 + r) (speed b g) in parts b; lags_def k w y n; on_part_def b r c; way_told b g r; is_way_def b g r w;
  if y < n then begin
    let s = { k with year = y } in spot_of_def b (limit b g) r c k.year; spot_of_def b (limit b g) r c y;
    let kd = kerala b (job_of b) y in kerala_told b y; outcome_told b g r c y (kd + w); let f = search s (kd + w) in
    outcome_def b g r c y (kd + w) f.day f.mark; is_first_def (pair { bb = b; l = limit b g; rr = r; cc = c; yy = y }) (kd + w) f.day;
    let later = lags_told b g r c k (y + 1) n in let l = (kd, f.day, f.mark) :: later in
    are_lags_def b g r c w y n l; lags_in_def l; are_small_def (lags_in l) (n - y); l end
  else begin let l : (int * int * int) list = [] in are_lags_def b g r c w y n l; lags_in_def l; are_small_def (lags_in l) (n - y); l end
[@@decreases let y : int = y in let n : int = n in if y < n then n - y else 0]

(* {1 The median} *)

let rec (ranks @ total) (l : int list) (n : {n : int | 0 <= n && n <= 119 && are_small l n}) (v : {v : int | 0 <= v && v <= 116}) :
    {u : unit | at_most l v = below l (v + 1) && 0 <= at_most l v && at_most l v <= n && (v < 116 || at_most l v = n) && below l 0 = 0} =
  are_small_def l n; at_most_def l v; below_def l (v + 1); below_def l 0; match l with [] -> () | _ :: later -> ranks later (n - 1) v
let rec (ranked_told @ total) (l : int list) (n : {n : int | 1 <= n && n <= 119 && are_small l n}) (k : {k : int | 1 <= k && k <= n}) (v : {v : int | 0 <= v && v <= 116 && below l v < k}) :
    {u : unit | at_place l k (ranked l k v) && 0 <= ranked l k v && ranked l k v <= 116} =
  ranked_def l k v; ranks l n v; at_place_def l k v; if v < 116 && at_most l v < k then ranked_told l n k (v + 1) else ()
[@@decreases let v : int = v in 116 - v]

(* {1 The line of a cell} *)

type lag = {v : int | 0 <= v && v <= 116}
type start = {e : int | 0 <= e && e <= 3_000}
type told = { e : start; day : lag; week : lag; mark : int; k : int; w : int; years_ : (int * int * int) list; lo : lag; hi : lag }

let (late_is @ total) (b : accepted) (g : {g : int | 1 <= g && g <= 7}) (r : {r : int | 0 <= r && r < num b 5}) (k : {k : int | 15 <= k && k <= 116}) (lo : {v : int | 0 <= v && v <= 116}) (hi : {v : int | 0 <= v && v <= 116}) :
    {u : unit | let e = k + larger (way (num b 3 + r) (speed b g)) (up (lo + hi - 2 * margin b g) 2) in late_enough b g r k lo hi e && not (late_enough b g r k lo hi (e - 1)) && k <= e && e <= 3_000} =
  let w = way (num b 3 + r) (speed b g) in way_told b g r; is_way_def b g r w; setting_told b g; setting_right_def (setting b g); parts b;
  let n = lo + hi - 2 * margin b g in let q = up n 2 in up_told n 2; up_def n 2; let m = larger w q in larger_def w q; let e = k + m in
  late_enough_def b g r k lo hi e; late_enough_def b g r k lo hi (e - 1); enough_def b g r w; enough_def b g r m; enough_def b g r (w - 1);
  let s = 10 * speed b g in Place.exact s m; Place.exact s w; grow (Bigint.of_int w) (Bigint.of_int m) (Bigint.of_int s);
  let turn (a : Bigint.t) (b : Bigint.t) : {u : unit | Bigint.mul a b = Bigint.mul b a} = () in turn (Bigint.of_int w) (Bigint.of_int s); turn (Bigint.of_int m) (Bigint.of_int s)

let (region_is @ total) (b : accepted) (r : int) (c : {c : int | on_part b r c}) : {u : unit | let g = region_of b r c in g = num b (regions_at (job_of b) + (r * num b 6 + c)) && 0 <= g && g <= 7} =
  parts b; region_of_def b r c; on_part_def b r c; Place.inside r c (num b 5) (num b 6); Onset_code.region_in b (job_of b) 0 (num b 5 * num b 6) (r * num b 6 + c)

let (line_told @ total) (b : accepted) (r : int) (c : {c : int | on_part b r c && region_of b r c <> 0}) :
    {t : told | cell_line b (job_of b) (num b 2 - 1_981) r c === Numbers [Bigint.of_int t.e; Bigint.of_int t.day; Bigint.of_int t.week; Bigint.of_int t.mark]
      && is_line b (region_of b r c) r c t.k t.w t.years_ t.lo t.hi t.e t.day t.week t.mark} =
  let g = region_of b r c in let j = job_of b in let n = num b 2 - 1_981 in parts b; region_is b r c; on_part_def b r c; setting_told b g;
  cell_line_def b j n r c; let s = setting b g in onset_def b j s n r c; let o = onset b j s n r c in
  let sp = { f = b; q = j; year = n; r; c; least = s.limit } in spot_of_def b (limit b g) r c n;
  let w = way (num b 3 + r) (speed b g) in way_told b g r; let k = kerala b j n in kerala_told b n;
  let years_ = lags_told b g r c sp 0 n in let l = lags_in years_ in twice_usual_def l n;
  let lo = if n = 0 then 0 else ranked l (Int.Refined.div (n + 1) 2) 0 in let hi = if n = 0 then 0 else ranked l (Int.Refined.div (n + 2) 2) 0 in
  middle_def l n lo hi; if 0 < n then begin ranks l n 0; ranked_told l n (Int.Refined.div (n + 1) 2) 0; ranked_told l n (Int.Refined.div (n + 2) 2) 0 end else ();
  late_is b g r k lo hi; outcome_told b g r c n o.e; let d = o.found.day in week_def d; big_def [o.e; d; week d; o.found.mark];
  let t = { e = o.e; day = d; week = week d; mark = o.found.mark; k; w; years_; lo; hi } in is_line_def b g r c k w years_ lo hi t.e t.day t.week t.mark; t

(* {1 The lines and their places} *)

let rec (in_row @ total) (b : bytes) (j : {j : job | 1 <= j.across && j.across <= 1_000}) (n : int) (r : int) (c : {c : int | 0 <= c && c <= j.across}) (rest : line list) (i : {i : int | 0 <= i && i <= 2_000_000}) :
    {u : unit | let l = row_lines b j n r c rest in nth l i === (if i < j.across - c then cell_line b j n r (c + i) else nth rest (i - (j.across - c))) && long l = Bigint.add (Bigint.of_int (j.across - c)) (long rest)} =
  row_lines_def b j n r c rest; let l = row_lines b j n r c rest in
  if c < j.across then begin nth_def l i; long_def l; in_row b j n r (c + 1) rest (if i = 0 then 0 else i - 1) end else ()
[@@decreases let c : int = c in let w : int = j.across in if c < w then w - c else 0]
let rec (in_part @ total) (b : bytes) (j : {j : job | 1 <= j.across && j.across <= 1_000 && 1 <= j.down && j.down <= 1_000}) (n : int) (a : {a : int | 0 <= a && a <= j.down}) (r : {r : int | a <= r && (r < j.down || a = j.down)}) (c : {c : int | 0 <= c && c < j.across}) :
    {u : unit | let l = all_lines b j n a in (a = j.down || nth l (r * j.across + c - a * j.across) === cell_line b j n r c) && long l = Bigint.sub (Bigint.of_int (j.down * j.across)) (Bigint.of_int (a * j.across))} =
  all_lines_def b j n a; let l = all_lines b j n a in long_def l; next_row j.down j.across;
  if a < j.down then begin
    next_row a j.across; next_row r j.across; let rest = all_lines b j n (a + 1) in Place.exact r j.across; Place.exact (a + 1) j.across; Place.exact a j.across; Place.exact j.down j.across;
    if a < r then grow (Bigint.of_int (a + 1)) (Bigint.of_int r) (Bigint.of_int j.across) else ();
    grow (Bigint.of_int a) (Bigint.of_int r) (Bigint.of_int j.across);
    in_part b j n (a + 1) (if a < r then r else if a + 1 < j.down then a + 1 else j.down) c; in_row b j n a 0 rest (r * j.across + c - a * j.across) end else ()
[@@decreases let a : int = a in let h : int = j.down in if a < h then h - a else 0]

(* The first line is the Kerala day of the season, and then comes a line for each cell and no other. *)
let (first_line @ total) (b : accepted) : {k : int | nth (answer b) 0 === Numbers [Bigint.of_int k] && kerala_day b (num b 2 - 1_981) k && long (answer b) = Bigint.add 1Z (Bigint.of_int (num b 5 * num b 6))} =
  let j = job_of b in parts b; answer_def b; let n = num b 2 - 1_981 in kerala_told b n; let k = kerala b j n in big_def [k]; nth_def (answer b) 0; long_def (answer b); in_part b j n 0 0 0; Place.exact 0 j.across; k
let (place_told @ total) (b : accepted) (r : int) (c : {c : int | on_part b r c}) : {u : unit | nth (answer b) (1 + (r * num b 6 + c)) === cell_line b (job_of b) (num b 2 - 1_981) r c} =
  let j = job_of b in parts b; answer_def b; on_part_def b r c; Place.inside r c (num b 5) (num b 6); nth_def (answer b) (1 + (r * num b 6 + c)); in_part b j (num b 2 - 1_981) 0 r c; Place.exact 0 j.across

(* The line of cell (r, c) stands at place 1 + W r + c, from 0 on. It has no numbers when the cell has no region. *)
let (no_region_told @ total) (b : accepted) (r : int) (c : {c : int | on_part b r c && region_of b r c = 0}) : {u : unit | nth (answer b) (1 + (r * num b 6 + c)) === Nothing} =
  place_told b r c; region_is b r c; cell_line_def b (job_of b) (num b 2 - 1_981) r c; parts b
let (cell_told @ total) (b : accepted) (r : int) (c : {c : int | on_part b r c && region_of b r c <> 0}) :
    {t : told | nth (answer b) (1 + (r * num b 6 + c)) === Numbers [Bigint.of_int t.e; Bigint.of_int t.day; Bigint.of_int t.week; Bigint.of_int t.mark]
      && is_line b (region_of b r c) r c t.k t.w t.years_ t.lo t.hi t.e t.day t.week t.mark} =
  place_told b r c; line_told b r c
