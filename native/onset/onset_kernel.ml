(* The onset of every season of a watershed. *)
open Values
open Indices_spec
open Onset_spec
open Onset_laws

(* {1 Rain} *)

let[@inline] (read_of @ total) (m : images) (k : int) (p : int) : {v : int | v = read m k p} =
  ghost_ (read_def m k p);
  if 0 <= k && k < Iarray.length m then begin
    let row : int iarray = Iarray.Refined.get m k in
    if 0 <= p && p < Iarray.length row then get row p else -1_000_000
  end else -1_000_000

(* A row of the box from its place [at] in the image on. *)
let rec (across_of @ total) (i : input) (k : int) (r : int) (c : int)
    (at : {a : int | a = (i.across + 20) * (r - (i.row - 10)) + (c - i.col)}) (n : {n : int | 0 <= n && n <= 21})
    (s : {s : int | s = rain_across i k r c n}) : {s : int | s = rain_across i k r c 21} =
  if n = 21 then s
  else begin
    ghost_ (rain_across_def i k r c (n + 1); cell_rain_def i k r (c - 10 + n));
    across_of i k r c at (n + 1) (s + read_of i.rain k (at + n))
  end
[@@decreases let n : int = n in 21 - n]

let rec (down_of @ total) (i : input) (k : int) (r : int) (c : int) (n : {n : int | 0 <= n && n <= 21})
    (s : {s : int | s = rain_down i k r c n}) : {s : int | s = rain_down i k r c 21} =
  if n = 21 then s
  else begin
    let q : {q : int | q = r - 10 + n} = r - 10 + n in
    ghost_ (rain_down_def i k r c (n + 1); rain_across_def i k q c 0);
    let at : {a : int | a = (i.across + 20) * (q - (i.row - 10)) + (c - i.col)} = (i.across + 20) * (q - (i.row - 10)) + (c -
    i.col) in
    down_of i k r c (n + 1) (s + across_of i k q c at 0 0)
  end
[@@decreases let n : int = n in 21 - n]

let rec (stations_of @ total) (i : input) (k : int) (n : {n : int | 0 <= n}) : {s : int | s = wet_stations i k n} =
  ghost_ (wet_stations_def i k n);
  if n = 0 then 0 else let s = stations_of i k (n - 1) in if 15_000 <= read_of i.stations k (n - 1) then s + 1 else s
[@@decreases let n : int = n in n]

let (wet_of @ total) (i : input) (w : where) (y : int) (d : int) : {b : bool | b = is_wet i w y d} =
  ghost_ (is_wet_def i w y d; image_def y d);
  let k : {k : int | k = image y d} = 117 * y + d in
  match w with
  | Kerala -> 6 <= stations_of i k 12
  | Cell (r, c) -> ghost_ (rain_down_def i k r c 0); 220_500 <= down_of i k r c 0 0

(* [b] says whether the day before [d] is wet, so that no day is added up twice. *)
let rec (first_of @ total) (i : input) (w : where) (y : int) (d : {d : int | 1 <= d && d <= 117}) (b : {b : bool | b = is_wet i
    w y (d - 1)}) :
    {f : int | f = first i w y d} =
  ghost_ (first_def i w y d; pair_def i w y d);
  if d = 117 then 117 else let now = wet_of i w y d in if b && now then d else first_of i w y (d + 1) now
[@@decreases let d : int = d in 117 - d]

let (kerala_of @ total) (i : input) (y : int) : {k : int | k = kerala i y && 15 <= k && k <= 117} =
  ghost_ (kerala_def i y; first_is_pair i Kerala y 15); first_of i Kerala y 15 (wet_of i Kerala y 14)

let (from_of @ total) (i : input) (y : int) (r : int) (c : int) (e : {e : int | 15 <= e && e <= 2_000_000}) : {f : found | f ===
    from i y r c e} =
  ghost_ (from_def i y r c e);
  if 116 < e then { at = 116; dry = true }
  else begin
    let f = first_of i (Cell (r, c)) y e (wet_of i (Cell (r, c)) y (e - 1)) in
    if f <= 116 then { at = f; dry = false } else { at = e; dry = true }
  end

let (up_of @ total) (a : {a : int | -1_000_000 <= a && a <= 1_000_000}) (b : {b : int | b = 2 || b = 20}) :
    {u : int | u = up a b && 0 <= u && u <= 1_000_000} =
  ghost_ (up_def a b; if b = 2 then least_2 a else least_20 a); if a <= 0 then 0 else if b = 2 then Int.Refined.div (a + 1) 2
      else Int.Refined.div (a + 19) 20

let (halved_of @ total) (n : int) : {h : int | h = halved n} = ghost_ (halved_def n); Int.Refined.div n 2

(* {1 What is worked out once} *)

type years = {n : int | 1 <= n && n <= 120}

(* The Kerala date of each year. *)
module Dates_ = struct
  type key = { i : input }
  type elem = int
  let[@def] test (k : key) (y : int) (v : int) = v = kerala k.i y
end
module Dates = Filled.Filled (Dates_)

(* The lags of a cell. *)
module Lags_ = struct
  type key = { i : input; r : int; c : int }
  type elem = int
  let[@def] test (k : key) (y : int) (v : int) = v = lag k.i k.r k.c y
end
module Lags = Filled.Filled (Lags_)

(* The onsets of a pixel in the seasons, from year [from_] on, and those of all pixels. *)
module Onsets_ = struct
  type key = { i : input; p : int; from_ : int }
  type elem = found
  let[@def] test (k : key) (j : int) (v : found) = v.at = (of_pixel k.i (k.from_ + j) k.p).at && v.dry = (of_pixel k.i (k.from_
      + j) k.p).dry
end
module Onsets_of = Filled.Filled (Onsets_)

module Table_ = struct
  type key = { i : input; from_ : int; n : int }
  type elem = found iarray
  let[@def] test (k : key) (p : int) (l : found iarray) = Iarray.length l = k.n && Onsets_of.all { i = k.i; p; from_ = k.from_ }
      0 l k.n
end
module Table = Filled.Filled (Table_)

let (date_at @ total) (i : input) (n : years) (dates : {a : int iarray | Iarray.length a = n && Dates.all { i } 0 a n})
    (y : {y : int | 0 <= y && y < n}) : {k : int | k = kerala i y} =
  ghost_ (let key : Dates_.key = { i } in Dates.at key 0 dates n y; Dates.good_def key 0 dates y; Dates_.test_def key y
      (Iarray.Refined.get dates y));
  Iarray.Refined.get dates y

let rec (lags_count @ total) (i : input) (r : int) (c : int) (m : years) (a : {a : int iarray | Iarray.length a = m && Lags.all
    { i; r; c } 0 a m})
    (v : int) (n : {n : int | 0 <= n && n <= m}) (y : {y : int | 0 <= y && y <= n}) (s : {s : int | s = lags_to i r c v y}) :
    {s : int | s = lags_to i r c v n} =
  if y = n then s
  else begin
    ghost_ (let key : Lags_.key = { i; r; c } in Lags.at key 0 a m y; Lags.good_def key 0 a y; Lags_.test_def key y
    (Iarray.Refined.get a y);
      lags_to_def i r c v (y + 1));
    lags_count i r c m a v n (y + 1) (if Iarray.Refined.get a y <= v then s + 1 else s)
  end
[@@decreases let y : int = y in let n : int = n in n - y]

let rec (ranked_of @ total) (i : input) (r : int) (c : int) (m : years) (a : {a : int iarray | Iarray.length a = m && Lags.all {
    i; r; c } 0 a m})
    (n : {n : int | 0 <= n && n <= m}) (k : int) (v : {v : int | 0 <= v && v <= 116}) :
    {u : int | u = ranked i r c n k v && 0 <= u && u <= 116} =
  ghost_ (ranked_def i r c n k v; lags_to_def i r c v 0);
  if v = 116 then 116 else if k <= lags_count i r c m a v n 0 0 then v else ranked_of i r c m a n k (v + 1)
[@@decreases let v : int = v in 116 - v]

(* {1 The table of onsets} *)

type fit = {i : input | good i}

let (sizes @ total) (i : fit) :
    {u : unit | 1981 < i.first_season && i.first_season <= i.last && i.last <= 2100 && year_count i = i.last - 1980 &&
    kerala_dates i (year_count i)
      && 0 <= i.row && i.row <= 3_600 - i.down && 1 <= i.across && i.across <= 1_000 && 1 <= i.down && i.down <= 1_000
      && 1 <= Iarray.length i.cells && Iarray.length i.cells <= 100_000 && all_cells i.cells i.across i.down (Iarray.length
      i.cells)} =
  good_def i; satisfies_def i Years; satisfies_def i Place; satisfies_def i Pixels; satisfies_def i Kerala_date; year_count_def i

let rec (cell_in @ total) (a : int iarray) (across : int) (down : int) (n : {n : int | 0 <= n && all_cells a across down n})
    (p : {p : int | 0 <= p && p < n}) : {u : unit | 0 <= item a p && row_in across (item a p) < down} =
  all_cells_def a across down n; if p = n - 1 then () else cell_in a across down (n - 1) p
[@@decreases let n : int = n in n]

type dates = { list : int iarray }
let[@def] are_dates (i : input) (d : dates) = Iarray.length d.list = year_count i && Dates.all { i } 0 d.list (year_count i)

(* The onsets of pixel [p] in [n] seasons. *)
let row_of_pixel (i : fit) (d : {d : dates | are_dates i d}) (n : {n : years | n = i.last - i.first_season + 1})
    (p : {p : int | 0 <= p && p < Iarray.length i.cells}) :
    {l : found iarray | Table_.test { i; from_ = i.first_season - 1981; n } p l} =
  ghost_ (sizes i; are_dates_def i d; pixel_row_def i p; pixel_col_def i p; cell_in i.cells i.across i.down (Iarray.length
      i.cells) p;
    row_in_def i.across (item i.cells p); col_in_def i.across (item i.cells p));
  let all : {m : years | m = year_count i} = i.last - 1980 in
  let place = get i.cells p in
  let down : {q : int | 0 <= q && q < i.down && i.row + q = pixel_row i p} = Int.Refined.div place i.across in
  let r : {r : int | r = pixel_row i p && 0 <= r && r < 3_600} = i.row + down in
  let c : {c : int | c = pixel_col i p} = i.col + Int.Refined.rem place i.across in
  ghost_ (travel_def r; travels r; latitude_def r);
  let t : {t : int | t = travel r && 0 <= t && t <= 80} = up_of (2_000 - (2 * r + 1) - 400) 20 in
  let key : Lags_.key = { i; r; c } in
  let one (y : {y : int | 0 <= y && y < all}) : {v : int | Lags_.test key y v} =
    ghost_ (has_date i all y; lag_def i r c y);
    let k = date_at i all d.list y in
    let v = (from_of i y r c (k + t)).at - k in ghost_ (Lags_.test_def key y v); v in
  let lags = Lags.fill key all one 0 all in
  let first : {f : int | f = i.first_season - 1981} = i.first_season - 1981 in
  let line : Onsets_.key = { i; p; from_ = first } in
  let season (j : {j : int | 0 <= j && j < n}) : {f : found | Onsets_.test line j f} =
    let y : {y : int | y = first + j && 1 <= y && y < all} = first + j in
    ghost_ (has_date i all y; onset_def i r c y; of_pixel_def i y p; twice_usual_def i r c y);
    let k = date_at i all d.list y in
    let a = ranked_of i r c all lags y (halved_of (y + 1)) 0 in
    let b = ranked_of i r c all lags y (halved_of (y + 2)) 0 in
    let u = up_of (a + b - 10) 2 in
    ghost_ (larger_def t u);
    let f = from_of i y r c (k + (if t < u then u else t)) in ghost_ (Onsets_.test_def line j f); f in
  let l = Onsets_of.fill line n season 0 n in
  ghost_ (Table_.test_def { i; from_ = first; n } p l); l

(* {1 The watershed} *)

let[@def] is_table (i : input) (t : found iarray iarray) =
  Iarray.length t = Iarray.length i.cells
  && Table.all { i; from_ = i.first_season - 1981; n = i.last - i.first_season + 1 } 0 t (Iarray.length i.cells)

let (at_place @ total) (i : fit) (t : {t : found iarray iarray | is_table i t})
    (n : {n : years | n = i.last - i.first_season + 1}) (p : {p : int | 0 <= p && p < Iarray.length i.cells}) (j : {j : int | 0
    <= j && j < n}) :
    {f : found | f.at = (of_pixel i (i.first_season - 1981 + j) p).at && f.dry = (of_pixel i (i.first_season - 1981 + j) p).dry} =
  ghost_ (sizes i; is_table_def i t);
  let l : found iarray = Iarray.Refined.get t p in
  let from_ : {f : int | f = i.first_season - 1981} = i.first_season - 1981 in
  let key : Table_.key = { i; from_; n } in let line : Onsets_.key = { i; p; from_ } in
  ghost_ (Table.at key 0 t (Iarray.length i.cells) p; Table.good_def key 0 t p; Table_.test_def key p l);
  let f : found = Iarray.Refined.get l j in
  ghost_ (Onsets_of.at line 0 l n j; Onsets_of.good_def line 0 l j; Onsets_.test_def line j f);
  f

let rec (tally_of @ total) (i : fit) (t : {t : found iarray iarray | is_table i t}) (n : {n : years | n = i.last -
    i.first_season + 1})
    (j : {j : int | 0 <= j && j < n}) (v : int) (p : {p : int | 0 <= p && p <= Iarray.length i.cells})
    (s : {s : tally | s === tally i (i.first_season - 1981 + j) v p}) :
    {s : tally | s === tally i (i.first_season - 1981 + j) v (Iarray.length i.cells)} =
  if p = Iarray.length i.cells then s
  else begin
    let f = at_place i t n p j in
    ghost_ (tally_def i (i.first_season - 1981 + j) v (p + 1));
    let s' : tally = { by = (if f.at <= v then s.by + 1 else s.by); on = (if f.at = v then s.on + 1 else s.on);
      on_dry = (if f.at = v && f.dry then s.on_dry + 1 else s.on_dry); dry_all = (if f.dry then s.dry_all + 1 else s.dry_all) } in
    tally_of i t n j v (p + 1) s'
  end
[@@decreases let p : int = p in Iarray.length i.cells - p]

let (tally_all @ total) (i : fit) (t : {t : found iarray iarray | is_table i t}) (n : {n : years | n = i.last - i.first_season +
    1})
    (j : {j : int | 0 <= j && j < n}) (v : int) : {s : tally | s === tally i (i.first_season - 1981 + j) v (Iarray.length
    i.cells)} =
  ghost_ (tally_def i (i.first_season - 1981 + j) v 0); tally_of i t n j v 0 { by = 0; on = 0; on_dry = 0; dry_all = 0 }

let rec (half_of @ total) (i : fit) (t : {t : found iarray iarray | is_table i t}) (n : {n : years | n = i.last - i.first_season
    + 1})
    (j : {j : int | 0 <= j && j < n}) (v : {v : int | 0 <= v && v <= 116}) :
    {m : int | m = half i (i.first_season - 1981 + j) v && 0 <= m && m <= 116} =
  ghost_ (sizes i; half_def i (i.first_season - 1981 + j) v);
  if v = 116 then 116
  else if Iarray.length i.cells <= 2 * (tally_all i t n j v).by then v else half_of i t n j (v + 1)
[@@decreases let v : int = v in 116 - v]

let (leap_of @ total) (year : int) : {l : int | l = leap_day year} =
  ghost_ (leap_day_def year);
  if Int.Refined.rem year 4 = 0 && (Int.Refined.rem year 100 <> 0 || Int.Refined.rem year 400 = 0) then 1 else 0

let (season_of @ total) (i : fit) (d : {d : dates | are_dates i d}) (t : {t : found iarray iarray | is_table i t})
    (n : {n : years | n = i.last - i.first_season + 1}) (j : {j : int | 0 <= j && j < n}) :
    {s : season | same s (season i (i.first_season - 1981 + j))} =
  ghost_ (sizes i; are_dates_def i d);
  let y : {y : int | y = i.first_season - 1981 + j && 0 <= y && y < year_count i} = i.first_season - 1981 + j in
  let v = half_of i t n j 0 in
  let s = tally_all i t n j v in
  let k = date_at i (i.last - 1980) d.list y in
  let l = leap_of (1981 + y) in
  let mark = if s.on_dry = 0 then Rain else if s.on_dry = s.on then Fallback else Rain_and_fallback in
  ghost_ (season_def i y; day_of_year_def (1981 + y) k; day_of_year_def (1981 + y) v; week_of_def v; mark_of_def s.on s.on_dry);
  let a : season = { year = 1981 + y; kerala_day = 127 + l + k; day = 127 + l + v; week = 19 + Int.Refined.div v 7; mark; on =
      s.on;
    on_dry = s.on_dry; dry = s.dry_all } in
  ghost_ (same_def a (season i y)); a

module Seasons_ = struct
  type key = { i : input }
  type elem = season
  let[@def] test (k : key) (j : int) (s : season) = same s (season k.i (k.i.first_season - 1981 + j))
end
module Seasons = Filled.Filled (Seasons_)

let rec (all_seasons @ total) (i : input) (l : season iarray) (n : {n : int | 0 <= n && n <= Iarray.length l && Seasons.all { i
    } 0 l n}) :
    {u : unit | seasons i l n} =
  let key : Seasons_.key = { i } in
  Seasons.all_def key 0 l n; seasons_def i l n;
  if n = 0 then () else begin
    Seasons.good_def key 0 l (n - 1); season_at_def l (n - 1); Seasons_.test_def key (n - 1) (Iarray.Refined.get l (n - 1));
    all_seasons i l (n - 1)
  end
[@@decreases let n : int = n in n]

let onsets (i : fit) (d : {d : dates | are_dates i d}) : {l : season iarray | Iarray.length l = i.last - i.first_season + 1 &&
    seasons i l (Iarray.length l)} =
  ghost_ (sizes i);
  let n : {n : years | n = i.last - i.first_season + 1} = i.last - i.first_season + 1 in
  let size : {m : int | m = Iarray.length i.cells && 1 <= m && m <= 100_000} = Iarray.length i.cells in
  let key : Table_.key = { i; from_ = i.first_season - 1981; n } in
  let line (p : {p : int | 0 <= p && p < size}) : {l : found iarray | Table_.test key p l} = row_of_pixel i d n p in
  let t = Table.fill key size line 0 size in
  ghost_ (is_table_def i t);
  let all : Seasons_.key = { i } in
  let one (j : {j : int | 0 <= j && j < n}) : {s : season | Seasons_.test all j s} =
    let s = season_of i d t n j in ghost_ (Seasons_.test_def all j s); s in
  let l = Seasons.fill all n one 0 n in
  ghost_ (all_seasons i l n); l

(* {1 What is refused} *)

let (length_at @ total) (x : images) (k : int) : {n : int | n = length_of x k} =
  ghost_ (length_of_def x k); if 0 <= k && k < Iarray.length x then Iarray.length (Iarray.Refined.get x k) else -1

let rec (check_long @ total) (x : images) (size : int) (n : {n : int | 0 <= n}) : {b : bool | b = all_long x size n} =
  ghost_ (all_long_def x size n); if n = 0 then true else length_at x (n - 1) = size && check_long x size (n - 1)
[@@decreases let n : int = n in n]
let rec (check_rain @ total) (x : images) (k : int) (n : int) : {b : bool | b = all_rain x k n} =
  ghost_ (all_rain_def x k n);
  if n <= 0 then true else begin let v = read_of x k (n - 1) in 0 <= v && v <= 2_000_000 && check_rain x k (n - 1) end
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (check_full @ total) (x : images) (size : int) (n : {n : int | 0 <= n}) : {b : bool | b = full x size n} =
  ghost_ (full_def x size n); if n = 0 then true else check_rain x (n - 1) size && check_full x size (n - 1)
[@@decreases let n : int = n in n]
let rec (check_cells @ total) (a : int iarray) (across : {w : int | 1 <= w}) (down : int) (n : {n : int | 0 <= n}) :
    {b : bool | b = all_cells a across down n} =
  ghost_ (all_cells_def a across down n; row_in_def across (item a (n - 1)));
  if n = 0 then true
  else begin let v = get a (n - 1) in 0 <= v && Int.Refined.div v across < down && check_cells a across down (n - 1) end
[@@decreases let n : int = n in n]

let rec (check_dates @ total) (i : input) (a : {a : int iarray | Iarray.length a = year_count i && Dates.all { i } 0 a
    (year_count i)})
    (n : {n : int | 0 <= n && n <= year_count i}) : {b : bool | b = kerala_dates i n} =
  ghost_ (kerala_dates_def i n);
  if n = 0 then true else begin
    let key : Dates_.key = { i } in
    let y : {y : int | y = n - 1 && 0 <= y && y < year_count i} = n - 1 in
    ghost_ (Dates.at key 0 a (year_count i) y; Dates.good_def key 0 a y; Dates_.test_def key y (Iarray.Refined.get a y));
    Iarray.Refined.get a y <= 116 && check_dates i a (n - 1)
  end
[@@decreases let n : int = n in n]

let onset (i : input) : {a : answer | right i a} =
  let refuse (c : {c : condition | not (satisfies i c)}) : {a : answer | right i a} =
    let a = Refused c in ghost_ (right_def i a); a in
  ghost_ (satisfies_def i Years; satisfies_def i Place; satisfies_def i Images; satisfies_def i Values; satisfies_def i Pixels;
    satisfies_def i Kerala_date; year_count_def i; width_def i; height_def i; good_def i);
  if not (1981 < i.first_season && i.first_season <= i.last && i.last <= 2100) then refuse Years
  else if not (0 <= i.row && 1 <= i.down && i.down <= 1_000 && i.row <= 3_600 - i.down && 0 <= i.col && 1 <= i.across &&
      i.across <= 1_000
    && i.col <= 7_200 - i.across) then refuse Place
  else begin
    let size : {s : int | s = width i * height i} = (i.across + 20) * (i.down + 20) in
    let days : {d : int | d = 117 * year_count i} = 117 * (i.last - 1980) in
    if not (Iarray.length i.rain = days && Iarray.length i.stations = days && check_long i.rain size days && check_long
    i.stations 12 days)
    then refuse Images
    else if not (check_full i.rain size days && check_full i.stations 12 days) then refuse Values
    else if not (1 <= Iarray.length i.cells && Iarray.length i.cells <= 100_000 && check_cells i.cells i.across i.down
    (Iarray.length i.cells))
    then refuse Pixels
    else begin
      let n : {n : years | n = year_count i} = i.last - 1980 in
      let key : Dates_.key = { i } in
      let one (y : {y : int | 0 <= y && y < n}) : {k : int | Dates_.test key y k} =
        let k = kerala_of i y in ghost_ (Dates_.test_def key y k); k in
      let list = Dates.fill key n one 0 n in
      if not (check_dates i list n) then refuse Kerala_date
      else begin
        let d : dates = { list } in ghost_ (are_dates_def i d);
        let l = onsets i d in
        let a = Onsets l in ghost_ (right_def i a); a
      end
    end
  end
