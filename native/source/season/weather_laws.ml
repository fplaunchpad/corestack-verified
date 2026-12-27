(* What good input means for each season, and that every number is one that the later stages take. *)
open Indices_spec
open Cells_spec
open Weather_spec

(* {1 Seasons} *)

let rec (year_at @ total) (l : season iarray) (year : {y : int | 0 <= y && y <= 10_000}) (n : {n : int | n <= 10_000
  && one_a_year l year n}) (j : {j : int | 0 <= j && j < n}) :
    {u : unit | (season_at l j).year = year + j} =
  one_a_year_def l year n; if j = n - 1 then () else year_at l year (n - 1) j
[@@decreases let n : int = n in if 0 < n then n else 0]

let rec (season_is_good @ total) (l : season iarray) (n : {n : int | good_seasons l n}) (j : {j : int | 0 <= j && j < n}) :
    {u : unit | good_season (season_at l j)} =
  good_seasons_def l n; if j = n - 1 then () else season_is_good l (n - 1) j
[@@decreases let n : int = n in if 0 < n then n else 0]

(* {1 Lists} *)

let rec (row_shorter @ total) (s : site) (region : Outline_spec.region) (r : int) (c : {c : int | 0 <= c}) (a : int list)
    (b : {b : int list | Bigint.( <= ) (length a) (length b)}) :
    {u : unit | Bigint.( <= ) (length (Cells_spec.row s region Crop r c a)) (length (Cells_spec.row s region Every r c b))} =
  row_def s region Crop r c a; row_def s region Every r c b;
  if c < s.images.across then begin
    let a1 = Cells_spec.row s region Crop r (c + 1) a in let b1 = Cells_spec.row s region Every r (c + 1) b in
    row_shorter s region r (c + 1) a b; put_def s region Crop r c a1; put_def s region Every r c b1;
    length_def (put s region Crop r c a1); length_def (put s region Every r c b1)
  end else ()
[@@decreases let c : int = c in if c < s.images.across then s.images.across - c else 0]

let rec (rows_shorter @ total) (s : site) (region : Outline_spec.region) (r : {r : int | 0 <= r}) :
    {u : unit | Bigint.( <= ) (length (Cells_spec.rows s region Crop r)) (length (Cells_spec.rows s region Every r))} =
  rows_def s region Crop r; rows_def s region Every r;
  if r < s.images.down then begin
    rows_shorter s region (r + 1);
    row_shorter s region r 0 (Cells_spec.rows s region Crop (r + 1)) (Cells_spec.rows s region Every (r + 1))
  end else ()
[@@decreases let r : int = r in if r < s.images.down then s.images.down - r else 0]

let rec (length_is @ total) (a : int iarray) (l : int list) (k : {k : int | holds a l k}) : {u : unit | Bigint.of_int
  (Iarray.length a) = Bigint.( + ) (Bigint.of_int k) (length l)} =
  holds_def a l k; length_def l; match l with [] -> () | _ :: rest -> length_is a rest (k + 1)

type fit = {i : input | good i}

let (sizes_of_lists @ total) (i : fit) (l : {l : lists | are_lists i l}) :
    {u : unit | 1 <= Iarray.length l.cells && Iarray.length l.cells <= 100_000 && Iarray.length l.crop <= Iarray.length l.cells} =
  good_def i; satisfies_def i Pixels; are_lists_def i l; length_is l.crop (listed i.site Crop) 0; length_is l.cells
    (listed i.site Every) 0;
  listed_def i.site Crop; listed_def i.site Every; rows_shorter i.site (flat_region i.site.degree i.site.region) 0

(* {1 What the rules read for season [j]} *)

let[@def] readable (t : Indices_season.input) =
  0 <= t.year - t.first_green && t.year - t.first_green <= 200 && 0 <= t.year - t.first_water && t.year - t.first_water <= 200
  && 1 <= t.year - t.first_rain && t.year - t.first_rain <= 200 && 1 <= t.least
  && Iarray.length t.crop <= 100_000 && 1 <= Iarray.length t.cells && Iarray.length t.cells <= 100_000
  && Indices_season.all_in t.g_low 0 1_000_000_000 22 && Indices_season.all_in t.g_high 0 1_000_000_000 22

type readable = {t : Indices_season.input | readable t}

let (season_reads @ total) (i : fit) (l : {l : lists | are_lists i l}) (j : {j : int | 0 <= j && j < count i.seasons}) :
    {u : unit | readable (read_for i l j) && (read_for i l j).year = first i + j && good_season (season_at i.seasons j)} =
  good_def i; satisfies_def i Years; satisfies_def i Bounds; sizes_of_lists i l; read_for_def i l j; first_def i; last_def i;
  count_def i.seasons; year_at i.seasons (first i) (count i.seasons) j; season_is_good i.seasons (count i.seasons) j;
    good_season_def (season_at i.seasons j); readable_def (read_for i l j)

(* {1 The size of rain}  A cell has at most 2 m on a day, so a week has at most 16 m. *)

let rec (pixels_small @ total) (x : images) (j : int) (d : int) (m : {m : int | 0 <= m && m <= 8})
  (cells : Indices_green.cropland)
    (n : {n : int | 0 <= n && n <= Iarray.length cells}) : {u : unit | -1 <= pixels x j d m cells n && pixels x j d m cells n <=
      16_000_000 * n} =
  pixels_def x j d m cells n;
  if n = 0 then () else begin
    pixels_small x j d m cells (n - 1);
    let b = Indices_water.days_of x j d (Values.item cells (n - 1)) m in plus_def (pixels x j d m cells (n - 1)) b
  end
[@@decreases let n : int = n in n]

type week = {w : int | 19 <= w && w <= 43}

let (week_small @ total) (x : images) (first : int) (cells : Indices_green.cropland) (w : week) (j : int) :
    {u : unit | -1 <= fallen x first cells 1 w j && fallen x first cells 1 w j <= 16_000_000 * Iarray.length cells} =
  let l = leap_day (first + j) in
  leap_day_def (first + j); fallen_def x first cells 1 w j; week_start_def l w; week_start_def l (w + 1);
  pixels_small x j (week_start l w) (week_start l (w + 1) - week_start l w) cells (Iarray.length cells)

let rec (past_small @ total) (x : images) (first : int) (cells : Indices_green.cropland) (w : week) (n : Indices_water.season) :
    {u : unit | -1 <= past x first cells 1 w n && past x first cells 1 w n <= 16_000_000 * times (Iarray.length cells) n
      && 0 <= times (Iarray.length cells) n && times (Iarray.length cells) n <= 100_000 * n} =
  past_def x first cells 1 w n; times_def (Iarray.length cells) n;
  if n = 0 then () else begin
    past_small x first cells w (n - 1); week_small x first cells w (n - 1); plus_def (past x first cells 1 w (n - 1))
      (fallen x first cells 1 w (n - 1))
  end
[@@decreases let n : int = n in n]

let (quotient_small @ total) (s : {s : int | -1 <= s}) (k : {k : int | 0 <= k && k <= 20_000_000 && s <= 16_000_000 * k})
    (q : {q : int | is_quotient s k q}) : {u : unit | -1 <= q && q <= 16_000_000} =
  is_quotient_def s k q;
  if s < 0 || k <= 0 then () else begin Rounding.Exact.between_def 0 16_000_000 s k; Rounding.stays Nearest 0 16_000_000 s k q end

let (rain_small @ total) (t : readable) (k : {k : int | 0 <= k && k < 25}) (q : int) :
    {u : unit | (Indices_season.right t Rain k q = false || (-1 <= q && q <= 16_000_000))
      && (Indices_season.right t Normal k q = false || (-1 <= q && q <= 16_000_000))} =
  readable_def t; let w = 19 + k in let n = t.year - t.first_rain in
  Indices_season.right_def t Rain k q; Indices_season.right_def t Normal k q;
  is_rain_def t.rain t.first_rain t.cells w n q; is_normal_def t.rain t.first_rain t.cells w n q;
  week_small t.rain t.first_rain t.cells w n; past_small t.rain t.first_rain t.cells w n;
  if is_rain t.rain t.first_rain t.cells w n q then quotient_small (fallen t.rain t.first_rain t.cells 1 w n)
    (Iarray.length t.cells) q else ();
  if is_normal t.rain t.first_rain t.cells w n q then quotient_small (past t.rain t.first_rain t.cells 1 w n) (times
    (Iarray.length t.cells) n) q else ()

(* {1 Places in the arrays} *)

(* What a place in the arrays of the weather holds. *)
let rec (in_year @ total) (i : input) (l : lists) (kind : kind) (a : int iarray) (from : int) (j : int)
    (n : {n : int | year_has i l kind a from j n}) (m : {m : int | 0 <= m && m < n}) :
    {u : unit | number i l kind j m (Join_spec.cell a (from + m)) && lowest kind <= Join_spec.cell a (from + m)
      && Join_spec.cell a (from + m) <= highest_ kind} =
  year_has_def i l kind a from j n; if m = n - 1 then () else in_year i l kind a from j (n - 1) m
[@@decreases let n : int = n in if 0 < n then n else 0]

let rec (in_years @ total) (i : input) (l : lists) (kind : kind) (a : int iarray) (n : {n : int | years_have i l kind a n})
    (j : {j : int | 0 <= j && j < n}) (m : {m : int | 0 <= m && m < wide kind}) :
    {u : unit | number i l kind j m (Join_spec.cell a (start kind j + m)) && lowest kind <= Join_spec.cell a (start kind j + m)
      && Join_spec.cell a (start kind j + m) <= highest_ kind} =
  years_have_def i l kind a n; if j = n - 1 then in_year i l kind a (start kind j) j (wide kind) m else in_years i l kind a
    (n - 1) j m
[@@decreases let n : int = n in if 0 < n then n else 0]

(* All numbers of a finished array lie between the two bounds. *)
let rec (year_within @ total) (i : input) (l : lists) (kind : kind) (a : int iarray) (from : {k : int | 0 <= k && k <= 10_000})
  (j : int)
    (n : {n : int | 0 <= n && n <= 52 && from + n <= Iarray.length a && year_has i l kind a from j n
      && Join_spec.within a (lowest kind) (highest_ kind) (from + n)}) :
    {u : unit | Join_spec.within a (lowest kind) (highest_ kind) from} =
  year_has_def i l kind a from j n;
  if n = 0 then () else begin Join_spec.within_def a (lowest kind) (highest_ kind) (from + (n - 1)); year_within i l kind a from j
    (n - 1) end
[@@decreases let n : int = n in n]

let rec (years_within @ total) (i : input) (l : lists) (kind : kind) (a : int iarray)
    (n : {n : int | 0 <= n && n <= 80 && start kind n <= Iarray.length a && years_have i l kind a n
      && Join_spec.within a (lowest kind) (highest_ kind) (start kind n)}) :
    {u : unit | Join_spec.within a (lowest kind) (highest_ kind) 0} =
  years_have_def i l kind a n; start_def kind n; start_def kind 0;
  if n = 0 then () else begin
    start_def kind (n - 1); wide_def kind; year_within i l kind a (start kind (n - 1)) (n - 1) (wide kind);
      years_within i l kind a (n - 1)
  end
[@@decreases let n : int = n in n]

let (all_within @ total) (i : input) (l : lists) (kind : kind) (a : int iarray)
    (years : {n : int | 0 <= n && n <= 80 && filled i l kind a n}) :
    {u : unit | Join_spec.within a (lowest kind) (highest_ kind) 0 && Iarray.length a = start kind years} =
  filled_def i l kind a years; Join_spec.within_def a (lowest kind) (highest_ kind) (start kind years);
    years_within i l kind a years

(* So the later stages take the weather. *)
let (weather_is_good @ total) (i : fit) (l : lists) (x : {x : Season_spec.weather | is_weather i l x}) :
    {u : unit | Season_spec.good_weather x (count i.seasons)} =
  let n = count i.seasons in
  good_def i; satisfies_def i Years; is_weather_def i l x; Season_spec.good_weather_def x n;
  let one (k : kind) : {u : unit | lowest k = (match k with Index -> -1_000_000 | Index_known -> 0 | _ -> -1)
      && highest_ k = (match k with Week_rain | Week_normal -> 1_000_000_000 | Index -> 1_000_000 | Index_known -> 1
        | Greenness -> 10_000 | Moist -> 100_000 | Set_in -> 53)
      && start k n = (match k with Week_rain | Week_normal -> 52 * n | Index | Index_known | Greenness | Moist -> 22 * n
        | Set_in -> n)} =
    lowest_def k; highest__def k; start_def k n in
  one Week_rain; one Week_normal; one Index; one Index_known; one Greenness; one Moist; one Set_in;
  all_within i l Week_rain x.rain n; all_within i l Week_normal x.normal n; all_within i l Index x.spi n;
    all_within i l Index_known x.spi_known n;
  all_within i l Greenness x.vci n; all_within i l Moist x.mai n; all_within i l Set_in x.onset n
