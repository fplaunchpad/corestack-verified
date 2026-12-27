(* The rule a second time, with its numbers and places written out, and in both directions. The statements read the images
   themselves, and do not use the words of the definition for what they are about. *)
open Values
open Indices_spec
open Onset_spec
open Onset_laws

(* {1 A wet day} *)

(* Of the first [n] stations, those with less than 15 mm on day [d] of year [y]. *)
let[@def] rec dry_stations (i : input) (y : int) (d : int) (n : int) =
  if 0 < n then dry_stations i y d (n - 1) + (if read i.stations (117 * y + d) (n - 1) <= 14_999 then 1 else 0) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (stations_split @ total) (i : input) (y : int) (d : int) (n : {n : int | 0 <= n && n <= 12}) :
    {u : unit | wet_stations i (117 * y + d) n + dry_stations i y d n = n && 0 <= dry_stations i y d n
      && dry_stations i y d n <= n} =
  wet_stations_def i (117 * y + d) n; dry_stations_def i y d n; if n = 0 then () else stations_split i y d (n - 1)
[@@decreases let n : int = n in n]
(* Kerala is wet just when at most 6 of the 12 stations have less than 15 mm. *)
let (wet_kerala @ total) (i : input) (y : int) (d : int) : {u : unit | is_wet i Kerala y d = (dry_stations i y d 12 <= 6)} =
  is_wet_def i Kerala y d; image_def y d; stations_split i y d 12

(* The rain of the first [n] of the 441 cells of the box around row [r] and column [c]. Cell [m] is in row m / 21 and column m mod 21
   of the box. The image has 20 cells more than the part in each direction, 10 on each side. So the north-west corner of the box has
   in the image the row and column that the cell has in the part. *)
let[@def] rec box (i : input) (k : int) (r : int) (c : int) (n : int) =
  if 0 < n then
    box i k r c (n - 1)
    + read i.rain k ((i.across + 20) * (r - i.row + Int.Refined.div (n - 1) 21) + (c - i.col) + Int.Refined.rem (n - 1) 21)
  else 0
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (box_row @ total) (i : input) (k : int) (r : int) (c : int) (m : {m : int | 0 <= m && m <= 20}) (n : {n : int | 0 <= n
    && n <= 21}) :
    {u : unit | box i k r c (21 * m + n) = box i k r c (21 * m) + rain_across i k (r - 10 + m) c n} =
  rain_across_def i k (r - 10 + m) c n;
  if n = 0 then () else begin
    box_row i k r c m (n - 1); box_def i k r c (21 * m + n); cell_rain_def i k (r - 10 + m) (c - 10 + (n - 1))
  end
[@@decreases let n : int = n in n]
let rec (box_rows @ total) (i : input) (k : int) (r : int) (c : int) (m : {m : int | 0 <= m && m <= 21}) :
    {u : unit | box i k r c (21 * m) = rain_down i k r c m} =
  rain_down_def i k r c m;
  if m = 0 then box_def i k r c 0 else begin box_rows i k r c (m - 1); box_row i k r c (m - 1) 21 end
[@@decreases let m : int = m in m]
(* A cell is wet just when the 441 cells have 500 micrometres each, or as much together. *)
let (wet_cell @ total) (i : input) (r : int) (c : int) (y : int) (d : int) :
    {u : unit | is_wet i (Cell (r, c)) y d = (441 * 500 <= box i (117 * y + d) r c 441)} =
  is_wet_def i (Cell (r, c)) y d; image_def y d; box_rows i (117 * y + d) r c 21

(* {1 The Kerala date} *)

(* [k] days after 7 May. It is 22 May or later. When it is not after 31 August, it is wet and so is the day before. Whichever
    other
   day [j] from 22 May to 31 August is wet after a wet day is not earlier. *)
let (kerala_means @ total) (i : input) (y : int) (j : int) :
    {u : unit | let k : int = kerala i y in 15 <= k && k <= 117 && (k = 117 || (is_wet i Kerala y (k - 1) && is_wet i Kerala y k))
      && (j < 15 || 116 < j || k <= j || not (is_wet i Kerala y (j - 1) && is_wet i Kerala y j))} =
  kerala_def i y; first_is_pair i Kerala y 15; pair_def i Kerala y (kerala i y);
  if 15 <= j && j < kerala i y then none_before i Kerala y 15 j else ()

(* {1 The onset of a cell} *)

type row = {r : int | 0 <= r && r < 3_600}

(* What [f] is when the search begins on day [e]. With rain it is a wet day after a wet one, and not before [e];
    without, it is [e], or 31
   August when that is earlier. Any day [j] from [e] to 31 August that is wet after a wet day shows that [f] has rain, and is not
   earlier. *)
let[@def] is_found (i : input) (r : int) (c : int) (y : int) (e : int) (f : found) (j : int) =
  f.at <= 116
  && (if f.dry then f.at = (if e <= 116 then e else 116)
      else e <= f.at && is_wet i (Cell (r, c)) y (f.at - 1) && is_wet i (Cell (r, c)) y f.at)
  && (j < e || 116 < j || (f.dry = false && f.at <= j) || not (is_wet i (Cell (r, c)) y (j - 1) && is_wet i (Cell (r, c)) y j))
let (found_from @ total) (i : input) (r : int) (c : int) (y : int) (e : {e : int | 1 <= e && e <= 100_000}) (j : int) :
    {u : unit | is_found i r c y e (from i y r c e) j} =
  let f = from i y r c e in
  is_found_def i r c y e f j; from_def i y r c e; from_means i y r c e; smaller_def e 116; pair_def i (Cell (r, c)) y f.at;
  if e <= 116 then begin
    first_is_pair i (Cell (r, c)) y e; if e <= j && j < first i (Cell (r, c)) y e then none_before i (Cell (r, c)) y e j else ()
  end else ()

(* The lag of a year: the days from the Kerala date to the day found when the search begins [s] days after it. [s] is the least
    number
   of days, not below 0, in which half a degree a day covers the way from 10 degrees north: in fortieths of a degree 20 a day, for
   40 (50 - 10) - (2 r + 1). *)
let (lag_means @ total) (i : input) (r : row) (c : int) (y : {y : int | 15 <= kerala i y && kerala i y <= 116}) (j : int) :
    {s : int | 0 <= s && 1_600 - (2 * r + 1) <= 20 * s && (s = 0 || 20 * (s - 1) < 1_600 - (2 * r + 1))
      && (let f : found = from i y r c (kerala i y + s) in is_found i r c y (kerala i y + s) f j
        && lag i r c y = f.at - kerala i y)} =
  travels r; latitude_def r; lag_def i r c y; let s = travel r in ghost_ (found_from i r c y (kerala i y + s) j); s

(* Of the first [n] years from 1981, those with a lag over [v]. *)
let[@def] rec lags_over (i : input) (r : int) (c : int) (v : int) (n : int) =
  if 0 < n then lags_over i r c v (n - 1) + (if v < lag i r c (n - 1) then 1 else 0) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (lags_split @ total) (i : input) (r : int) (c : int) (v : int) (n : {n : int | 0 <= n && n <= 200}) :
    {u : unit | lags_to i r c v n + lags_over i r c v n = n && 0 <= lags_over i r c v n && lags_over i r c v n <= n} =
  lags_to_def i r c v n; lags_over_def i r c v n; if n = 0 then () else lags_split i r c v (n - 1)
[@@decreases let n : int = n in n]

(* The two lags in the middle of the [n] years before a season. [a] is in place [g] from below and in
    place [h] from above, and [b] is in
   place [h] from below and [g] from above, where g + h = n + 1 and h is g or g + 1. At most g - 1 lags are under [a], and at most
   n - g over it; so there is one such number, and the same holds for [b]. *)
type middle = { a : int; b : int }
let (middle_of @ total) (i : input) (r : row) (c : int) (n : {n : int | 1 <= n && n <= 200
    && kerala_dates i n}) (g : {g : int | 1 <= g && g <= n && n <= 2 * g && 2 * g <= n + 1}) :
    {m : middle | twice_usual i r c n = m.a + m.b && 0 <= m.a && m.a <= 116 && 0 <= m.b && m.b <= 116
      && lags_over i r c m.a n <= n - g && n - lags_over i r c (m.a - 1) n <= g - 1
      && lags_over i r c m.b n <= g - 1 && n - lags_over i r c (m.b - 1) n <= n - g} =
  let h : {h : int | h = n + 1 - g && 1 <= h && h <= n} = n + 1 - g in
  ghost_ (twice_usual_def i r c n; halved_def (n + 1); halved_def (n + 2); lags_all i r c n; ranked_from i r c n g 0;
      ranked_from i r c n h 0);
  let a = ranked i r c n g 0 in let b = ranked i r c n h 0 in
  ghost_ (lags_split i r c a n; lags_split i r c (a - 1) n; lags_split i r c b n; lags_split i r c (b - 1) n);
  { a; b }

(* The onset in year [y]: the day found when the search begins [s] days after the Kerala date. [s] is the least number of days that
   covers the way from 10 degrees north, and is not below the mean of the two middle lags of the [y] years before less 5 days, nor
   below 0. *)
let (onset_means @ total) (i : input) (r : row) (c : int) (y : {y : int | 1 <= y && y <= 119 && kerala_dates i (y + 1)})
    (m : {m : middle | twice_usual i r c y = m.a + m.b && 0 <= m.a && m.a <= 116 && 0 <= m.b && m.b <= 116}) (j : int) :
    {s : int | 0 <= s && 1_600 - (2 * r + 1) <= 20 * s && m.a + m.b <= 2 * (s + 5)
      && (s = 0 || 20 * (s - 1) < 1_600 - (2 * r + 1) || 2 * (s - 1 + 5) < m.a + m.b)
      && is_found i r c y (kerala i y + s) (onset i r c y) j} =
  ghost_ (travels r; latitude_def r; onset_def i r c y; has_date i (y + 1) y; least_2 (twice_usual i r c y - 10));
  let u = up (twice_usual i r c y - 10) 2 in
  ghost_ (larger_def (travel r) u);
  let s = larger (travel r) u in ghost_ (found_from i r c y (kerala i y + s) j); s

(* {1 The pixels} *)

let rec (in_row @ total) (w : {w : int | 1 <= w && w <= 1_000}) (v : {v : int | 0 <= v && v <= 1_000_000}) :
    {u : unit | v = times w (row_in w v) + col_in w v && 0 <= row_in w v && row_in w v <= v && 0 <= col_in w v
      && col_in w v < w} =
  row_in_def w v; col_in_def w v; times_def w (row_in w v);
  if v < w then () else begin in_row w (v - w); row_in_def w (v - w); col_in_def w (v - w) end
[@@decreases let v : int = v in v]

(* The cells of the part are counted from west to east, row by row from the north. [times w n] is [n] rows of [w], as in
   the rain cells of native/source/season. *)
let (own_cell @ total) (i : {i : input | 1 <= i.across && i.across <= 1_000 && 0 <= i.row && i.row <= 3_600 && 0 <= i.col
    && i.col <= 7_200})
    (p : {p : int | 0 <= item i.cells p && item i.cells p <= 1_000_000}) (y : int) :
    {u : unit | let r : int = pixel_row i p in let c : int = pixel_col i p in
      item i.cells p = times i.across (r - i.row) + (c - i.col) && i.col <= c && c < i.col + i.across && i.row <= r
      && of_pixel i y p === onset i r c y} =
  pixel_row_def i p; pixel_col_def i p; of_pixel_def i y p;
  in_row i.across (item i.cells p)

(* Of the first [n] pixels: those with onset after day [v], those with rain and onset on it, and all with rain. *)
type rest = { late : int; rainy_on : int; rainy : int }
let[@def] rec others (i : input) (y : int) (v : int) (n : int) : rest =
  if 0 < n then
    let t : rest = others i y v (n - 1) in
    let f : found = of_pixel i y (n - 1) in
    { late = (if v < f.at then t.late + 1 else t.late); rainy_on = (if f.dry || f.at < v || v < f.at then t.rainy_on else
      t.rainy_on + 1);
      rainy = (if f.dry then t.rainy else t.rainy + 1) }
  else { late = 0; rainy_on = 0; rainy = 0 }
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (pixels_split @ total) (i : input) (y : int) (v : int) (n : {n : int | 0 <= n && n <= 100_000}) :
    {u : unit | let t : tally = tally i y v n in let o : rest = others i y v n in
      t.by + o.late = n && t.on_dry + o.rainy_on = t.on && t.dry_all + o.rainy = n && 0 <= t.on_dry && t.on_dry <= n
        && 0 <= o.rainy_on
      && o.rainy_on <= n && 0 <= o.late && o.late <= n && 0 <= o.rainy && o.rainy <= n} =
  tally_def i y v n; others_def i y v n; if n = 0 then () else pixels_split i y v (n - 1)
[@@decreases let n : int = n in n]

(* A season, with [m] days from 7 May to its day. Half of the pixels at most have a later onset, and more than half one after
    the day before.
   The mark is [Rain] just when each pixel with its onset on the day has rain, and [Fallback] just when none has. *)
let (season_says @ total) (i : sound) (y : {y : int | 1 <= y && y < year_count i}) :
    {u : unit | let s : season = season i y in let l : int = leap_day (1981 + y) in let m : int = s.day - (127 + l) in
      let n : int = Iarray.length i.cells in let o : rest = others i y m n in
      s.year = 1981 + y && s.kerala_day = 142 + l + (kerala i y - 15) && 0 <= m && m <= 116
      && 7 * (s.week - 19) <= m && m < 7 * (s.week - 18)
      && 2 * o.late <= n && n < 2 * (others i y (m - 1) n).late
      && s.on = (others i y (m - 1) n).late - o.late && s.on_dry = s.on - o.rainy_on && s.dry = n - o.rainy
      && (match s.mark with Rain -> o.rainy_on = s.on | Fallback -> o.rainy_on = 0 | Rain_and_fallback -> 0 < o.rainy_on
        && o.rainy_on < s.on)} =
  season_means i y; season_def i y; good_def i; satisfies_def i Pixels; satisfies_def i Years; year_count_def i;
  let n = Iarray.length i.cells in let m = half i y 0 in
  satisfies_def i Kerala_date; has_date i (year_count i) y; tally_ends i y (-1) n; half_from i y () 0;
  day_of_year_def (1981 + y) m; day_of_year_def (1981 + y) (kerala i y); week_of_def m;
  let t = tally i y m n in mark_of_def t.on t.on_dry; tally_range i y m n;
  pixels_split i y m n; pixels_split i y (m - 1) n

(* {1 What is enough for an answer, and what an answer needs} *)

type image = {k : int | 0 <= k && k < 20_000}

(* Images 117 y to 117 y + 116 are those of year 1981 + y, from 7 May on, which is day 127 of a year without a leap day. *)
let (names @ total) (y : {y : int | 0 <= y && y <= 119}) (d : day) :
    {u : unit | name_of (117 * y + d) = 1_000 * (1981 + y) + 127 + leap_day (1981 + y) + d} =
  name_of_def (117 * y + d); day_of_year_def (1981 + y) d

let rec (all_rain_is @ total) (x : images) (k : int) (n : int)
    (each : ((p : {p : int | 0 <= p && p < n}) -> {u : unit | 0 <= read x k p
      && read x k p <= 2_000_000}) @ total) : {u : unit | all_rain x k n} =
  all_rain_def x k n;
  if n <= 0 then () else begin
    let m : {m : int | m = n - 1 && 0 <= m} = n - 1 in
    let (fewer @ total) (p : {p : int | 0 <= p && p < m}) : {u : unit | 0 <= read x k p && read x k p <= 2_000_000} = each p in
    each m; all_rain_is x k m fewer
  end
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (rain_there @ total) (x : images) (k : int) (n : {n : int | all_rain x k n}) (p : {p : int | 0 <= p && p < n}) :
    {u : unit | 0 <= read x k p && read x k p <= 2_000_000} =
  all_rain_def x k n; if p = n - 1 then () else rain_there x k (n - 1) p
[@@decreases let n : int = n in let p : int = p in n - p]
let rec (full_is @ total) (x : images) (size : int) (n : {n : int | 0 <= n})
    (each : ((k : {k : int | 0 <= k && k < n}) -> (p : {p : int | 0 <= p && p < size}) -> {u : unit | 0 <= read x k p
      && read x k p <= 2_000_000}) @ total) :
    {u : unit | full x size n} =
  full_def x size n;
  if n = 0 then () else begin
    let m : {m : int | m = n - 1 && 0 <= m} = n - 1 in
    let (last @ total) (p : {p : int | 0 <= p && p < size}) : {u : unit | 0 <= read x m p
      && read x m p <= 2_000_000} = each m p in
    let (fewer @ total) (k : {k : int | 0 <= k && k < m}) (p : {p : int | 0 <= p && p < size}) : {u : unit | 0 <= read x k p
      && read x k p <= 2_000_000} = each k p in
    all_rain_is x m size last; full_is x size m fewer
  end
[@@decreases let n : int = n in n]
let rec (full_there @ total) (x : images) (size : int) (n : {n : int | full x size n}) (k : {k : int | 0 <= k
    && k < n}) (p : {p : int | 0 <= p && p < size}) :
    {u : unit | 0 <= read x k p && read x k p <= 2_000_000} =
  full_def x size n; if k = n - 1 then rain_there x k size p else full_there x size (n - 1) k p
[@@decreases let n : int = n in let k : int = k in n - k]
let rec (long_is @ total) (x : images) (size : int) (n : {n : int | 0 <= n}) (each : ((k : {k : int | 0 <= k
    && k < n}) -> {u : unit | length_of x k = size}) @ total) :
    {u : unit | all_long x size n} =
  all_long_def x size n;
  if n = 0 then () else begin
    let m : {m : int | m = n - 1 && 0 <= m} = n - 1 in
    let (fewer @ total) (k : {k : int | 0 <= k && k < m}) : {u : unit | length_of x k = size} = each k in
    each m; long_is x size m fewer
  end
[@@decreases let n : int = n in n]
let rec (dated_is @ total) (a : int iarray) (n : {n : int | 0 <= n && n <= Iarray.length a})
    (each : ((k : {k : int | 0 <= k && k < n}) -> {u : unit | item a k = name_of k}) @ total) : {u : unit | dated a n} =
  dated_def a n;
  if n = 0 then () else begin
    let m : {m : int | m = n - 1 && 0 <= m} = n - 1 in
    let (fewer @ total) (k : {k : int | 0 <= k && k < m}) : {u : unit | item a k = name_of k} = each k in
    each m; dated_is a m fewer
  end
[@@decreases let n : int = n in n]
let rec (dated_there @ total) (a : int iarray) (n : {n : int | dated a n}) (k : {k : int | 0 <= k
    && k < n}) : {u : unit | item a k = name_of k} =
  dated_def a n; if k = n - 1 then () else dated_there a (n - 1) k
[@@decreases let n : int = n in let k : int = k in n - k]
let rec (more_rows @ total) (w : {w : int | 1 <= w && w <= 1_000}) (d : {d : int | 0 <= d}) (q : {q : int | d <= q
    && q <= 1_000_000}) :
    {u : unit | times w d <= times w q && 0 <= times w d && times w q <= 1_000 * q} =
  times_def w d; times_def w q; if q = d then (if d = 0 then () else more_rows w (d - 1) (q - 1)) else more_rows w d (q - 1)
[@@decreases let q : int = q in q]
let (its_row @ total) (w : {w : int | 1 <= w && w <= 1_000}) (d : {d : int | 1 <= d && d <= 1_000}) (v : {v : int | 0 <= v
    && v < times w d}) :
    {u : unit | row_in w v < d} =
  more_rows w d d; in_row w v; if row_in w v < d then () else more_rows w d (row_in w v)
let rec (cells_are @ total) (a : int iarray) (across : {w : int | 1 <= w && w <= 1_000}) (down : {h : int | 1 <= h
    && h <= 1_000}) (n : {n : int | 0 <= n})
    (each : ((p : {p : int | 0 <= p && p < n}) -> {u : unit | 0 <= item a p
      && item a p < times across down}) @ total) : {u : unit | all_cells a across down n} =
  all_cells_def a across down n; row_in_def across (item a (n - 1));
  if n = 0 then () else begin
    let m : {m : int | m = n - 1 && 0 <= m} = n - 1 in
    let (fewer @ total) (p : {p : int | 0 <= p && p < m}) : {u : unit | 0 <= item a p && item a p < times across down} = each p in
    each m; its_row across down (item a m); cells_are a across down m fewer
  end
[@@decreases let n : int = n in n]
let rec (dates_are @ total) (i : input) (n : {n : int | 0 <= n}) (each : ((y : {y : int | 0 <= y
    && y < n}) -> {u : unit | kerala i y <> 117}) @ total) :
    {u : unit | kerala_dates i n} =
  kerala_dates_def i n;
  if n = 0 then () else begin
    let m : {m : int | m = n - 1 && 0 <= m} = n - 1 in
    let (fewer @ total) (y : {y : int | 0 <= y && y < m}) : {u : unit | kerala i y <> 117} = each y in
    each m; kerala_def i m; first_is_pair i Kerala m 15; dates_are i m fewer
  end
[@@decreases let n : int = n in n]

(* The years, the place and the lengths are right. From 50 degrees north to the south pole there are 140 degrees with 20 rows
   each, and around the earth 360 with 20 columns each. *)
let[@def] fits (i : input) =
  1982 <= i.first_season && i.first_season <= i.last && i.last < 2101
  && 9 < i.row && (i.row + i.down) + 10 <= 2_800 && 9 < i.col && (i.col + i.across) + 10 <= 7_200
  && 0 < i.down && i.down < 1_001 && 0 < i.across && i.across < 1_001 && i.row < 10_000 && i.col < 10_000
  && Iarray.length i.rain = 117 * (i.last - 1980) && Iarray.length i.stations = 117 * (i.last - 1980)
  && 117 * (i.last - 1980) <= Iarray.length i.rain_days && 117 * (i.last - 1980) <= Iarray.length i.station_days
  && 0 < Iarray.length i.cells && Iarray.length i.cells < 100_001

(* Input that fits is good, and so is answered, when each image has its length and its day, each number is from 0 to 2 m, each
    pixel has
   a cell of the part and each year a Kerala date. *)
let (enough @ total) (i : {i : input | fits i})
    (long : ((k : {k : int | 0 <= k && k < 117 * (i.last - 1980)}) -> {u : unit | length_of i.rain k = (i.across + 20) *
      (i.down + 20) && length_of i.stations k = 12}) @ total)
    (days : ((k : {k : int | 0 <= k && k < 117 * (i.last - 1980)}) -> {u : unit | item i.rain_days k = name_of k
      && item i.station_days k = name_of k}) @ total)
    (rain : ((k : {k : int | 0 <= k && k < 117 * (i.last - 1980)}) -> (p : {p : int | 0 <= p
      && p < (i.across + 20) * (i.down + 20)}) -> {u : unit | 0 <= read i.rain k p && read i.rain k p <= 2_000_000}) @ total)
    (stations : ((k : {k : int | 0 <= k && k < 117 * (i.last - 1980)}) -> (p : {p : int | 0 <= p
      && p < 12}) -> {u : unit | 0 <= read i.stations k p && read i.stations k p <= 2_000_000}) @ total)
    (cells : ((p : {p : int | 0 <= p && p < Iarray.length i.cells}) -> {u : unit | 0 <= item i.cells p
      && item i.cells p < times i.across i.down}) @ total)
    (dates : ((y : {y : int | 0 <= y && y < i.last - 1980}) -> {u : unit | kerala i y <> 117}) @ total) : {u : unit | good i} =
  fits_def i; good_def i; satisfies_def i Years; satisfies_def i Place; satisfies_def i Images; satisfies_def i Dates;
      satisfies_def i Values;
  satisfies_def i Pixels; satisfies_def i Kerala_date; year_count_def i; width_def i; height_def i;
  let n : {n : int | n = 117 * (i.last - 1980) && 0 <= n} = 117 * (i.last - 1980) in
  let size : {s : int | s = (i.across + 20) * (i.down + 20) && s = width i * height i} = (i.across + 20) * (i.down + 20) in
  let (a @ total) (k : {k : int | 0 <= k && k < n}) : {u : unit | length_of i.rain k = size} = long k in
  let (b @ total) (k : {k : int | 0 <= k && k < n}) : {u : unit | length_of i.stations k = 12} = long k in
  let (c @ total) (k : {k : int | 0 <= k && k < n}) : {u : unit | item i.rain_days k = name_of k} = days k in
  let (d @ total) (k : {k : int | 0 <= k && k < n}) : {u : unit | item i.station_days k = name_of k} = days k in
  long_is i.rain size n a; long_is i.stations 12 n b; dated_is i.rain_days n c; dated_is i.station_days n d;
  let (e @ total) (k : {k : int | 0 <= k && k < n}) (p : {p : int | 0 <= p && p < size}) : {u : unit | 0 <= read i.rain k p
      && read i.rain k p <= 2_000_000} = rain k p in
  let (f @ total) (k : {k : int | 0 <= k && k < n}) (p : {p : int | 0 <= p && p < 12}) : {u : unit | 0 <= read i.stations k p
      && read i.stations k p <= 2_000_000} = stations k p in
  full_is i.rain size n e; full_is i.stations 12 n f;
  let m : {m : int | m = Iarray.length i.cells && 0 <= m} = Iarray.length i.cells in
  let q : {q : int | q = i.last - 1980 && 0 <= q} = i.last - 1980 in
  let (g @ total) (p : {p : int | 0 <= p && p < m}) : {u : unit | 0 <= item i.cells p
      && item i.cells p < times i.across i.down} = cells p in
  let (h @ total) (y : {y : int | 0 <= y && y < q}) : {u : unit | kerala i y <> 117} = dates y in
  cells_are i.cells i.across i.down m g; dates_are i q h

(* An answer needs all of it: what [enough] asks for one image, number, pixel and year. *)
let (needed @ total) (i : {i : input | good i}) (k : {k : int | 0 <= k && k < 117 * (i.last - 1980)}) (q : {q : int | 0 <= q
    && q < 12})
    (p : {p : int | 0 <= p && p < (i.across + 20) * (i.down + 20)}) :
    {u : unit | fits i && item i.rain_days k = name_of k && item i.station_days k = name_of k
      && 0 <= read i.rain k p && read i.rain k p <= 2_000_000 && 0 <= read i.stations k q && read i.stations k q <= 2_000_000} =
  fits_def i; good_def i; satisfies_def i Years; satisfies_def i Place; satisfies_def i Images; satisfies_def i Dates;
      satisfies_def i Values;
  satisfies_def i Pixels; year_count_def i; width_def i; height_def i;
  let n : {n : int | n = 117 * year_count i} = 117 * (i.last - 1980) in
  dated_def i.rain_days n; dated_def i.station_days n;
  dated_there i.rain_days n k; dated_there i.station_days n k;
  let size : {s : int | s = (i.across + 20) * (i.down + 20) && s = width i * height i} = (i.across + 20) * (i.down + 20) in
  full_there i.rain size n k p; full_there i.stations 12 n k q
