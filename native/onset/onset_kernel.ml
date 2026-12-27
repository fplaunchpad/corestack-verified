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

type fit = {i : input | good i}
type years = {n : int | 1 <= n && n <= 120}

let (sizes @ total) (i : fit) :
    {u : unit | 1981 < i.first_season && i.first_season <= i.last && i.last <= 2100 && year_count i = i.last - 1980
      && kerala_dates i (year_count i) && 10 <= i.row && i.row <= 2_790 - i.down && 1 <= i.across && i.across <= 1_000
        && 1 <= i.down
      && 1 <= Iarray.length i.cells && Iarray.length i.cells <= 100_000
        && all_cells i.cells i.across i.down (Iarray.length i.cells)} =
  good_def i; satisfies_def i Years; satisfies_def i Place; satisfies_def i Pixels; satisfies_def i Kerala_date; year_count_def i

(* The Kerala date of each year. *)
module Dates_ = struct
  type key = { i : input }
  type elem = int
  let[@def] test (k : key) (y : int) (v : int) = v = kerala k.i y
end
module Dates = Listed.Listed (Dates_)

let rec (date_at @ total) (i : input) (n : int) (from : int) (l : {l : int list | Dates.all { i } from n l})
    (y : {y : int | from <= y && y < n}) : {k : int | k = kerala i y} =
  ghost_ (let key : Dates_.key = { i } in Dates.all_def key from n l);
  match l with
  | [] -> 0
  | v :: rest -> ghost_ (let key : Dates_.key = { i } in Dates_.test_def key from v);
      if y = from then v else date_at i n (from + 1) rest y

(* The lags of a cell in all years. *)
module Lags_ = struct
  type key = { i : input; r : int; c : int }
  type elem = int
  let[@def] test (k : key) (y : int) (v : int) = v = lag k.i k.r k.c y
end
module Lags = Listed.Listed (Lags_)

(* Goes on from year [y] to [n]. [l] can have later years, which do not count. *)
let rec (lags_count @ total) (i : input) (r : int) (c : int) (m : int) (v : int) (n : {n : int | n <= m}) (y : {y : int | 0 <= y
    && y <= n})
    (l : {l : int list | Lags.all { i; r; c } y m l}) (s : {s : int | s = lags_to i r c v y}) : {s : int | s
      = lags_to i r c v n} =
  if y = n then s
  else begin
    ghost_ (let key : Lags_.key = { i; r; c } in Lags.all_def key y m l; lags_to_def i r c v (y + 1));
    match l with
    | [] -> s
    | a :: rest ->
      ghost_ (let key : Lags_.key = { i; r; c } in Lags_.test_def key y a);
      lags_count i r c m v n (y + 1) rest (if a <= v then s + 1 else s)
  end

let rec (ranked_of @ total) (i : input) (r : int) (c : int) (m : int) (l : {l : int list | Lags.all { i; r; c } 0 m l})
    (n : {n : int | 0 <= n && n <= m}) (k : int) (v : {v : int | 0 <= v && v <= 116}) :
    {u : int | u = ranked i r c n k v && 0 <= u && u <= 116} =
  ghost_ (ranked_def i r c n k v; lags_to_def i r c v 0);
  if v = 116 then 116 else if k <= lags_count i r c m v n 0 l 0 then v else ranked_of i r c m l n k (v + 1)
[@@decreases let v : int = v in 116 - v]

(* The place of each pixel, with the days of travel and the lags there. *)
type own = { r : int; c : int; days : int; lags : int list }
module Owns_ = struct
  type key = { i : input; n : int }
  type elem = own
  let[@def] test (k : key) (p : int) (v : own) =
    v.r = pixel_row k.i p && v.c = pixel_col k.i p && v.days = travel v.r && 0 <= v.days && v.days <= 80 && 0 <= v.r
      && v.r < 3_600
    && Lags.all { i = k.i; r = v.r; c = v.c } 0 k.n v.lags
end
module Owns = Listed.Listed (Owns_)

(* The onsets of the pixels in year [y]. *)
module Onsets_ = struct
  type key = { i : input; y : int }
  type elem = found
  let[@def] test (k : key) (p : int) (v : found) = v.at = (of_pixel k.i k.y p).at && v.dry = (of_pixel k.i k.y p).dry
end
module Onsets_of = Listed.Listed (Onsets_)

let rec (cell_in @ total) (a : int iarray) (across : int) (down : int) (n : {n : int | 0 <= n && all_cells a across down n})
    (p : {p : int | 0 <= p && p < n}) : {u : unit | 0 <= item a p && row_in across (item a p) < down} =
  all_cells_def a across down n; if p = n - 1 then () else cell_in a across down (n - 1) p
[@@decreases let n : int = n in n]

let (own_of @ total) (i : fit) (n : {n : years | n = year_count i}) (dates : {l : int list | Dates.all { i } 0 n l})
    (p : {p : int | 0 <= p && p < Iarray.length i.cells}) : {v : own | Owns_.test { i; n } p v} =
  ghost_ (sizes i; pixel_row_def i p; pixel_col_def i p; cell_in i.cells i.across i.down (Iarray.length i.cells) p;
    row_in_def i.across (item i.cells p); col_in_def i.across (item i.cells p));
  let place = get i.cells p in
  let down : {q : int | 0 <= q && q < i.down && i.row + q = pixel_row i p} = Int.Refined.div place i.across in
  let r : {r : int | r = pixel_row i p && 0 <= r && r < 3_600} = i.row + down in
  let c : {c : int | c = pixel_col i p} = i.col + Int.Refined.rem place i.across in
  ghost_ (travel_def r; travels r; latitude_def r);
  let days : {t : int | t = travel r && 0 <= t && t <= 80} = up_of (2_000 - (2 * r + 1) - 400) 20 in
  let key : Lags_.key = { i; r; c } in
  let (one @ total) (y : {y : int | 0 <= y && y < n}) : {v : int | Lags_.test key y v} =
    ghost_ (has_date i n y; lag_def i r c y);
    let k = date_at i n 0 dates y in
    let v = (from_of i y r c (k + days)).at - k in ghost_ (Lags_.test_def key y v); v in
  let v : own = { r; c; days; lags = Lags.make key n one 0 } in
  ghost_ (Owns_.test_def { i; n } p v); v

(* The onset of a pixel in year [y], from its lags. *)
let (onset_of @ total) (i : fit) (n : {n : years | n = year_count i}) (y : {y : int | 1 <= y
    && y < n}) (k : {k : int | k = kerala i y})
    (p : int) (v : {v : own | Owns_.test { i; n } p v}) : {f : found | Onsets_.test { i; y } p f} =
  ghost_ (sizes i; has_date i n y; Owns_.test_def { i; n } p v; onset_def i v.r v.c y; of_pixel_def i y p;
      twice_usual_def i v.r v.c y);
  let a = ranked_of i v.r v.c n v.lags y (halved_of (y + 1)) 0 in
  let b = ranked_of i v.r v.c n v.lags y (halved_of (y + 2)) 0 in
  let u = up_of (a + b - 10) 2 in
  ghost_ (larger_def v.days u);
  let f = from_of i y v.r v.c (k + (if v.days < u then u else v.days)) in ghost_ (Onsets_.test_def { i; y } p f); f

let rec (onsets_of @ total) (i : fit) (n : {n : years | n = year_count i}) (y : {y : int | 1 <= y
    && y < n}) (k : {k : int | k = kerala i y})
    (p : int) (m : int) (l : {l : own list | Owns.all { i; n } p m l}) : {o : found list | Onsets_of.all { i; y } p m o} =
  ghost_ (Owns.all_def { i; n } p m l);
  match l with
  | [] -> let o : found list = [] in ghost_ (Onsets_of.all_def { i; y } p m o); o
  | v :: rest ->
    let f = onset_of i n y k p v in let o = f :: onsets_of i n y k (p + 1) m rest in
    ghost_ (Onsets_of.all_def { i; y } p m o); o

(* {1 The watershed} *)

(* Goes on from pixel [p], with the tally of those before it. *)
let rec (tally_of @ total) (i : input) (y : int) (m : int) (v : int) (p : {p : int | 0 <= p})
    (l : {l : found list | Onsets_of.all { i; y } p m l})
    (s : {s : tally | s === tally i y v p}) : {s : tally | s === tally i y v m} =
  ghost_ (Onsets_of.all_def { i; y } p m l);
  match l with
  | [] -> s
  | f :: rest ->
    ghost_ (Onsets_.test_def { i; y } p f; tally_def i y v (p + 1));
    tally_of i y m v (p + 1) rest { by = (if f.at <= v then s.by + 1 else s.by); on = (if f.at = v then s.on + 1 else s.on);
      on_dry = (if f.at = v && f.dry then s.on_dry + 1 else s.on_dry); dry_all = (if f.dry then s.dry_all + 1 else s.dry_all) }

let (tally_all @ total) (i : input) (y : int) (l : {l : found list | Onsets_of.all { i;
    y } 0 (Iarray.length i.cells) l}) (v : int) :
    {s : tally | s === tally i y v (Iarray.length i.cells)} =
  ghost_ (tally_def i y v 0); tally_of i y (Iarray.length i.cells) v 0 l { by = 0; on = 0; on_dry = 0; dry_all = 0 }

let rec (half_of @ total) (i : fit) (y : int) (l : {l : found list | Onsets_of.all { i; y } 0 (Iarray.length i.cells) l})
    (v : {v : int | 0 <= v && v <= 116}) : {m : int | m = half i y v && 0 <= m && m <= 116} =
  ghost_ (half_def i y v);
  if v = 116 then 116 else if Iarray.length i.cells <= 2 * (tally_all i y l v).by then v else half_of i y l (v + 1)
[@@decreases let v : int = v in 116 - v]

let (leap_of @ total) (year : int) : {l : int | l = leap_day year} =
  ghost_ (leap_day_def year);
  if Int.Refined.rem year 4 = 0 && (Int.Refined.rem year 100 <> 0 || Int.Refined.rem year 400 = 0) then 1 else 0

let (season_of @ total) (i : fit) (n : {n : years | n = year_count i}) (y : {y : int | 1 <= y
    && y < n}) (k : {k : int | k = kerala i y})
    (owns : {l : own list | Owns.all { i; n } 0 (Iarray.length i.cells) l}) : {s : season | same s (season i y)} =
  ghost_ (sizes i; has_date i n y);
  let l = onsets_of i n y k 0 (Iarray.length i.cells) owns in
  let v = half_of i y l 0 in
  let s = tally_all i y l v in
  let leap = leap_of (1981 + y) in
  let mark = if s.on_dry = 0 then Rain else if s.on_dry = s.on then Fallback else Rain_and_fallback in
  ghost_ (season_def i y; day_of_year_def (1981 + y) k; day_of_year_def (1981 + y) v; week_of_def v; mark_of_def s.on s.on_dry);
  let a : season = { year = 1981 + y; kerala_day = 127 + leap + k; day = 127 + leap + v; week = 19 + Int.Refined.div v 7; mark;
      on = s.on;
    on_dry = s.on_dry; dry = s.dry_all } in
  ghost_ (same_def a (season i y)); a

let rec (seasons_from @ total) (i : fit) (n : {n : years | n = year_count i}) (dates : {l : int list | Dates.all { i } 0 n l})
    (owns : {l : own list | Owns.all { i; n } 0 (Iarray.length i.cells) l}) (y : {y : int | 1 <= y && y <= n}) :
    {l : season list | seasons i y l} =
  if y = n then begin let l : season list = [] in ghost_ (seasons_def i y l); l end
  else begin
    let s = season_of i n y (date_at i n 0 dates y) owns in
    let rest = seasons_from i n dates owns (y + 1) in
    let l = s :: rest in ghost_ (seasons_def i y l); l
  end
[@@decreases let y : int = y in let n : int = n in n - y]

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

let rec (check_days @ total) (a : int iarray) (n : {n : int | 0 <= n && n <= 20_000}) : {b : bool | b = dated a n} =
  ghost_ (dated_def a n; name_of_def (n - 1));
  if n = 0 then true
  else begin
    let y = 1981 + Int.Refined.div (n - 1) 117 in let d = Int.Refined.rem (n - 1) 117 in
    ghost_ (day_of_year_def y d);
    n <= Iarray.length a && get a (n - 1) = 1_000 * y + (127 + leap_of y + d) && check_days a (n - 1)
  end
[@@decreases let n : int = n in n]

(* From the last year on, as [kerala_dates] goes. *)
let rec (check_dates @ total) (i : input) (m : int) (l : {l : int list | Dates.all { i } 0 m l}) (n : {n : int | 0 <= n
    && n <= m}) :
    {b : bool | b = kerala_dates i n} =
  ghost_ (kerala_dates_def i n);
  if n = 0 then true else date_at i m 0 l (n - 1) <= 116 && check_dates i m l (n - 1)
[@@decreases let n : int = n in n]

(* Total: each input has an answer, with the lists of OCaml as they are and memory enough. *)
let (onset @ total) (i : input) : {a : answer | right i a} =
  let (refuse @ total) (c : {c : condition | not (satisfies i c)}) : {a : answer | right i a} =
    let a = Refused c in ghost_ (right_def i a); a in
  ghost_ (satisfies_def i Years; satisfies_def i Place; satisfies_def i Images; satisfies_def i Dates; satisfies_def i Values;
    satisfies_def i Pixels; satisfies_def i Kerala_date; year_count_def i; width_def i; height_def i; good_def i);
  if not (1981 < i.first_season && i.first_season <= i.last && i.last <= 2100) then refuse Years
  else if not (10 <= i.row && 1 <= i.down && i.down <= 1_000 && i.row <= 2_790 - i.down && 10 <= i.col && 1 <= i.across
      && i.across <= 1_000
    && i.col <= 7_190 - i.across) then refuse Place
  else begin
    let size : {s : int | s = width i * height i} = (i.across + 20) * (i.down + 20) in
    let days : {d : int | d = 117 * year_count i && 0 <= d && d <= 20_000} = 117 * (i.last - 1980) in
    if not (Iarray.length i.rain = days && Iarray.length i.stations = days && check_long i.rain size days
      && check_long i.stations 12 days)
    then refuse Images
    else if not (check_days i.rain_days days && check_days i.station_days days) then refuse Dates
    else if not (check_full i.rain size days && check_full i.stations 12 days) then refuse Values
    else if not (1 <= Iarray.length i.cells && Iarray.length i.cells <= 100_000
      && check_cells i.cells i.across i.down (Iarray.length i.cells))
    then refuse Pixels
    else begin
      let n : {n : years | n = year_count i} = i.last - 1980 in
      let key : Dates_.key = { i } in
      let (one @ total) (y : {y : int | 0 <= y && y < n}) : {k : int | Dates_.test key y k} =
        let k = kerala_of i y in ghost_ (Dates_.test_def key y k); k in
      let dates = Dates.make key n one 0 in
      if not (check_dates i n dates n) then refuse Kerala_date
      else begin
        let g : fit = i in
        let m : {m : int | m = Iarray.length i.cells && 0 <= m} = Iarray.length i.cells in
        let all : Owns_.key = { i; n } in
        let (own @ total) (p : {p : int | 0 <= p && p < m}) : {v : own | Owns_.test all p v} = own_of g n dates p in
        let l = seasons_from g n dates (Owns.make all m own 0) (i.first_season - 1981) in
        let a = Onsets l in ghost_ (right_def i a); a
      end
    end
  end
