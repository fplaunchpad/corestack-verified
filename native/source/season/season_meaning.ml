(* The definitions of [Cells_spec], [Weather_spec] and [Shared_season] said a second time, in degrees, calendar weeks and the
   counts of the published method. The code uses many of those definitions as they are, so that a mistake in one is in both.
   Here it meets another description. Then what an answer says of each week and window of each year.
   All laws are for any pixel, year, week or window. *)
open Areas.Outline_spec
open Indices_spec
open Cells_spec
open Weather_spec
open Weather_laws
open Shared_season

(* {1 Places} *)

(* A cell is a twentieth of a degree. Row [q] goes from 50 - q/20 degrees north, that side with it, to 50 - (q + 1)/20. Column
   [k] goes from -180 + k/20 degrees east, that side with it, to -180 + (k + 1)/20. A degree north has [great] units everywhere,
   a degree east [great] times the cosine. *)
module Cell = struct
  open Bigint
  let[@def] in_row (y : number) (q : int) =
    Stdlib.( && ) (20Z * y <= (1000Z - of_int q) * Sphere.great ()) ((999Z - of_int q) * Sphere.great () < 20Z * y)
  let[@def] east (y : number) : number = Sphere.cosine (y * Sphere.turn () / Sphere.great ()) * Sphere.great ()
  let[@def] in_column (x : number) (y : number) (k : int) =
    Stdlib.( && ) (0Z < east y) (Stdlib.( && ) ((of_int k - 3600Z) * east y <= 20Z * x * Sphere.one ())
      (20Z * x * Sphere.one () < (of_int k - 3599Z) * east y))
end
open Cell

let (floor_is @ total) (a : Bigint.t) (b : {b : Bigint.t | Bigint.( < ) 0Z b}) (q : Bigint.t) :
    {u : unit | (Bigint.( / ) a b = q) = (Bigint.( <= ) (Bigint.mul q b) a
      && Bigint.( < ) a (Bigint.mul (Bigint.( + ) q 1Z) b))} = ()

let (row_is @ total) (y : number) (q : int) : {u : unit | (Sphere.rain_row y = Bigint.of_int q) = in_row y q} =
  in_row_def y q; Sphere.rain_row_def y; Sphere.great_def ();
  floor_is Bigint.(20Z * (50Z * Sphere.great () - y)) (Sphere.great ()) (Bigint.of_int q)

let (column_is @ total) (x : number) (y : number) (k : {k : int | 0 <= k}) :
    {u : unit | (Sphere.rain_col x y = Bigint.of_int k) = in_column x y k} =
  in_column_def x y k; Sphere.rain_col_def x y; east_def y; let c = east y in
  if Bigint.( < ) 0Z c then floor_is Bigint.(20Z * (x * Sphere.one () + 180Z * c)) c (Bigint.of_int k) else ()

(* The cell under a pixel is the one that its centre is in, when the record has it. *)
let (cell_is @ total) (s : {s : site | good_part s.rain}) (r : int) (c : int)
    (q : {q : int | in_row (centre_y s.grid r) q})
    (k : {k : int | 0 <= k && in_column (centre_x s.grid c) (centre_y s.grid r) k}) :
    {u : unit | cell_under s r c = (if s.rain.row <= q && q < s.rain.row + s.rain.down && s.rain.col <= k
      && k < s.rain.col + s.rain.across
      then place s.rain (q - s.rain.row) (k - s.rain.col) else -1)} =
  let y = centre_y s.grid r in let x = centre_x s.grid c in
  cell_under_def s r c; row_is y q; column_is x y k

(* The places of a part go from west to east, and after a row comes the next one further south. *)
let (places_follow @ total) (p : {p : part | good_part p}) (r : {r : int | 0 <= r && r < p.down}) (c : int) :
    {u : unit | place p 0 0 = 0 && place p r c = place p r 0 + c && place p (r + 1) 0 = place p r p.across} =
  good_part_def p; place_def p 0 0; place_def p r 0; place_def p r c; place_def p r p.across; place_def p (r + 1) 0;
  times_def p.across 0; times_def p.across (r + 1)

(* {1 Weeks, windows and years} *)

type week_number = {w : int | 1 <= w && w <= 52}

(* Of year [y] and week [w] of the calendar: rain and normal rain of the days of that week of that year. *)
let[@def] says_week (i : input) (l : lists) (x : Season_spec.weather) (j : int) (w : int) =
  let y : int = first i + j in
  let rain : int = Join_spec.cell x.rain (52 * j + w - 1) in let normal : int = Join_spec.cell x.normal (52 * j + w - 1) in
  if w < 19 || 43 < w then rain = -1 && normal = -1
  else is_quotient (fallen i.rain i.first_rain l.cells 1 w (y - i.first_rain)) (Iarray.length l.cells) rain
    && is_quotient (past i.rain i.first_rain l.cells 1 w (y - i.first_rain)) (times (Iarray.length l.cells) (y - i.first_rain))
      normal

let (week_says @ total) (i : fit) (l : {l : lists | are_lists i l}) (x : {x : Season_spec.weather | is_weather i l x})
    (j : {j : season_number | j < count i.seasons}) (w : week_number) : {u : unit | says_week i l x j w} =
  let n = count i.seasons in let m = w - 1 in let t = read_for i l j in
  season_reads i l j; read_for_def i l j; says_week_def i l x j w; is_weather_def i l x;
  wide_def Week_rain; wide_def Week_normal; start_def Week_rain j; start_def Week_normal j;
  held i l x Week_rain x.rain n j m; held i l x Week_normal x.normal n j m;
  let rain = Join_spec.cell x.rain (52 * j + m) in let normal = Join_spec.cell x.normal (52 * j + m) in
  number_def i l Week_rain j m rain; number_def i l Week_normal j m normal;
  if w < 19 || 43 < w then () else begin
    Indices_season.right_def t Rain (w - 19) rain; Indices_season.right_def t Normal (w - 19) normal;
    is_rain_def i.rain i.first_rain l.cells w (first i + j - i.first_rain) rain;
    is_normal_def i.rain i.first_rain l.cells w (first i + j - i.first_rain) normal
  end

(* The four weeks from week [w] of year [y] on: VCI from NDVI and NDWI, MAI from evapotranspiration over its potential,
   SPI from the
   rain of the same weeks of all years. *)
let[@def] says_window (i : input) (l : lists) (x : Season_spec.weather) (j : int) (w : int) =
  let y : int = first i + j in let p : int = 22 * j + w - 19 in
  let v : view = { first = i.first_green; season = y - i.first_green; window = w; cloudy_years = i.cloudy_years;
    least = i.least; clear = i.clear } in
  is_vci v i.ndvi i.ndwi l.crop (Join_spec.cell x.vci p) && is_mai i.et i.pet y (y - i.first_water) w l.crop (Join_spec.cell
    x.mai p)
  && (match Handover.side i.rain i.first_rain l.cells w (y - i.first_rain) with
      | Low -> Join_spec.cell x.spi p = -15_010 && Join_spec.cell x.spi_known p = 1
      | Not_low -> Join_spec.cell x.spi p = -15_000 && Join_spec.cell x.spi_known p = 1
      | Missing -> Join_spec.cell x.spi p = 0 && Join_spec.cell x.spi_known p = 0
      | Open -> Join_spec.cell x.spi p = -1_000_000 && Join_spec.cell x.spi_known p = 0)

let (window_says @ total) (i : fit) (l : {l : lists | are_lists i l}) (x : {x : Season_spec.weather | is_weather i l x})
    (j : {j : season_number | j < count i.seasons}) (w : {w : int | 19 <= w && w <= 40}) : {u : unit | says_window i l x j w} =
  let n = count i.seasons in let k = w - 19 in let t = read_for i l j in let p = 22 * j + k in
  season_reads i l j; read_for_def i l j; says_window_def i l x j w; is_weather_def i l x;
  wide_def Greenness; wide_def Moist; wide_def Index; wide_def Index_known; start_def Greenness j; start_def Moist j;
  start_def Index j; start_def Index_known j;
  held i l x Greenness x.vci n j k; held i l x Moist x.mai n j k; held i l x Index x.spi n j k;
    held i l x Index_known x.spi_known n j k;
  number_def i l Greenness j k (Join_spec.cell x.vci p); number_def i l Moist j k (Join_spec.cell x.mai p);
  number_def i l Index j k (Join_spec.cell x.spi p); number_def i l Index_known j k (Join_spec.cell x.spi_known p);
  Indices_season.right_def t Vci k (Join_spec.cell x.vci p); Indices_season.right_def t Mai k (Join_spec.cell x.mai p);
  Indices_season.view_of_def t k; Indices_season.verdict_in_def t k

(* {1 Classes} *)

(* What a class needs, counted: 1 for a moderate indicator and 2 for a severe one. *)
let (class_needs @ total) (t : bool) (a : {a : int | 0 <= a && a <= 2}) (b : {b : int | 0 <= b
  && b <= 2}) (c : {c : int | 0 <= c && c <= 2}) :
    {u : unit | let d : int = Drought_spec.class_of t a b c in
      (d = 3) = (t && 5 <= a + b + c) && (d = 0) = not t
      && (d = 1) = (t && ((a = 0 && b = 0) || (a = 0 && c = 0) || (b = 0 && c = 0))) && 0 <= d && d <= 3} =
  Drought_spec.class_of_def t a b c; Drought_spec.at_least_def 2 a b c; Drought_spec.at_least_def 1 a b c;
  Drought_spec.one_if_def (2 <= a); Drought_spec.one_if_def (2 <= b); Drought_spec.one_if_def (2 <= c);
  Drought_spec.one_if_def (1 <= a); Drought_spec.one_if_def (1 <= b); Drought_spec.one_if_def (1 <= c)

(* The limits in percent: less than 50% of the normal rain, at least 60% less in four weeks, 50% and 75% of the evapotranspiration
   that is possible, 75% and 85% of the usual land. *)
let (rain_limits @ total) (rain : int iarray) (normal : int iarray) (k : int) :
    {u : unit | let r : int = Drought_spec.rain_at rain k in let n : int = Drought_spec.rain_at normal k in
      let four : int = Drought_spec.four rain k in let usual : int = Drought_spec.four normal k in
      Drought_spec.dry rain normal k = (0 <= r && 0 <= n && 100 * r < 50 * n)
      && Drought_spec.scanty rain normal k = (0 <= four && 0 < usual && 60 * usual <= 100 * (usual - four))} =
  Drought_spec.dry_def rain normal k; Drought_spec.scanty_def rain normal k; Drought_spec.four_def rain k;
    Drought_spec.four_def normal k;
  let (small @ total) (s : int iarray) (i : int) : {u : unit | -1 <= Drought_spec.rain_at s i
    && Drought_spec.rain_at s i <= 1_000_000_000} =
    Drought_spec.rain_at_def s i; Drought_spec.at_def s 1_000_000_000 i in
  small rain k; small rain (k + 1); small rain (k + 2); small rain (k + 3);
  small normal k; small normal (k + 1); small normal (k + 2); small normal (k + 3)

let (mai_limits @ total) (t : readable) (k : window) :
    {u : unit | let n : int = Iarray.length t.crop in let d : int = window_day t.year (19 + k) in
      let e : int = water t.et t.et t.pet (t.year - t.first_water) d t.crop n in
      let p : int = water t.pet t.et t.pet (t.year - t.first_water) d t.crop n in
      let m : int = mai_level t k in
      (m = 2) = (0 < p && 100 * e <= 50 * p) && (1 <= m) = (0 < p && 100 * e <= 75 * p) && 0 <= m && m <= 2} =
  let d = window_day t.year (19 + k) in
  readable_def t; mai_level_def t k; window_day_def t.year (19 + k); leap_day_def t.year;
    week_start_def (leap_day t.year) (19 + k);
  Indices_laws.water_small t.et t.pet (t.year - t.first_water) d t.crop (Iarray.length t.crop)

let (land_limits @ total) (sown : Drought_spec.extent) (usual : Drought_spec.extent) :
    {u : unit | let m : int = Drought_spec.sown_level sown usual in let a : Bigint.t = Bigint.mul 100Z (Bigint.of_int sown) in
      (m = 2) = (0 <= sown && 0 < usual && Bigint.( <= ) a (Bigint.mul 75Z (Bigint.of_int usual)))
      && (1 <= m) = (0 <= sown && 0 < usual && Bigint.( < ) a (Bigint.mul 85Z (Bigint.of_int usual))) && 0 <= m && m <= 2} =
  Drought_spec.sown_level_def sown usual

(* A year that is too large has more than 10,000 km2 of land inside, with data or without: a square kilometre is 1,000,000 m2, and a square metre 10,000
   cm2. *)
let[@def] says_large (i : Classes_spec.input) (j : int) =
  match Classes_spec.map_at i.maps j with
  | None -> false
  | Some m -> Bigint.( < ) (Bigint.mul 10_000Z (Bigint.mul 1_000_000Z 10_000Z))
      (Bigint.of_int (Classes_spec.land_in m.values i.width i.ground (Iarray.length i.ground)))

let (large_says @ total) (i : Classes_spec.input) (j : {j : int | Classes_spec.is_answer i (No_land (Large j))}) : {u : unit |
  says_large i j} =
  Classes_spec.is_answer_def i (No_land (Large j)); Classes_spec.lacks_def i (Large j); says_large_def i j

(* {1 What an exact season says}  For every window and week of it. *)

let rec (window_of @ total) (t : Indices_season.input) (s : Drought_spec.season) (n : {n : int | windows_right t s n}) (k : {k :
  int | 0 <= k && k < n}) :
    {u : unit | Drought_spec.window s k = class_of_window t s k && Drought_spec.low_spi s.spi k = low_spi t k
      && Indices_season.right t Vci k (Values.item s.vci k) && Indices_season.right t Mai k (Values.item s.mai k)} =
  windows_right_def t s n; if k = n - 1 then () else window_of t s (n - 1) k
[@@decreases let n : int = n in if 0 < n then n else 0]

let rec (week_of @ total) (t : Indices_season.input) (s : Drought_spec.season) (n : {n : int | weeks_right t s n}) (k : {k : int
  | 0 <= k && k < n}) :
    {u : unit | Indices_season.right t Rain k (Values.item s.rain k) && Indices_season.right t Normal k (Values.item s.normal
      k)} =
  weeks_right_def t s n; if k = n - 1 then () else week_of t s (n - 1) k
[@@decreases let n : int = n in if 0 < n then n else 0]

let (exact_window @ total) (i : input) (l : lists) (j : int) (s : {s : Drought_spec.season | is_exact i l j s}) (k : window) :
    {u : unit | (let t : Indices_season.input = read_for i l j in Drought_spec.window s k = class_of_window t s k
      && Drought_spec.low_spi s.spi k = low_spi t k
      && Indices_season.right t Vci k (Values.item s.vci k) && Indices_season.right t Mai k (Values.item s.mai k))} =
  is_exact_def i l j s; window_of (read_for i l j) s 22 k

let (exact_week @ total) (i : input) (l : lists) (j : int) (s : {s : Drought_spec.season | is_exact i l j s}) (k : {k : int | 0
  <= k && k < 25}) :
    {u : unit | Indices_season.right (read_for i l j) Rain k (Values.item s.rain k)
      && Indices_season.right (read_for i l j) Normal k (Values.item s.normal k)} =
  is_exact_def i l j s; week_of (read_for i l j) s 25 k

(* {1 What an answer says}  For every year, window and week of it. *)

let[@def] rec number_at (l : int list) (n : int) = match l with [] -> -1 | v :: rest -> if n = 0 then v
  else number_at rest (n - 1)
let[@def] rec year_at_ (l : Season_join.drought list) (n : int) : Season_join.drought option =
  match l with [] -> None | d :: rest -> if n = 0 then Some d else year_at_ rest (n - 1)

let rec (same_number @ total) (a : int list) (b : {b : int list | Pixel_kernel.same a b}) (n : int) : {u : unit | number_at a n
  = number_at b n} =
  Pixel_kernel.same_def a b; number_at_def a n; number_at_def b n;
  match a with [] -> () | _ :: a -> (match b with [] -> () | _ :: b -> if n = 0 then () else same_number a b (n - 1))

let[@def] windows_from (s : Drought_spec.season) (w : Drought_spec.weeks) : int list = Drought_spec.windows s 25 w
let[@def] labels_from (s : Drought_spec.season) (w : Drought_spec.weeks) : int list = Drought_spec.labels s 25 w
let[@def] label_of (s : Drought_spec.season) (w : Drought_spec.weeks) : int = Drought_spec.label s 25 w
let[@def] class_of_start (s : Drought_spec.season) (w : int) : int = Drought_spec.in_season s 25 w

let rec (window_listed @ total) (s : Drought_spec.season) (w : {w : Drought_spec.weeks | w <= 22}) (k : {k : int | w <= k
  && k < 22}) :
    {u : unit | number_at (windows_from s w) (k - w) = Drought_spec.window s k} =
  windows_from_def s w; Drought_spec.windows_def s 25 w; number_at_def (windows_from s w) (k - w);
  if k = w then () else begin windows_from_def s (w + 1); window_listed s (w + 1) k end
[@@decreases let w : int = w in 22 - w]

let rec (label_listed @ total) (s : Drought_spec.season) (w : {w : Drought_spec.weeks | w <= 25}) (k : {k : Drought_spec.weeks |
  w <= k && k < 25}) :
    {u : unit | number_at (labels_from s w) (k - w) = label_of s k} =
  labels_from_def s w; Drought_spec.labels_def s 25 w; label_of_def s k; number_at_def (labels_from s w) (k - w);
  if k = w then () else begin labels_from_def s (w + 1); label_listed s (w + 1) k end
[@@decreases let w : int = w in 25 - w]

let rec (year_listed @ total) (i : input) (l : lists) (maps : Pixel_spec.maps) (ground : Stages.Zone.areas) (ds :
  Season_join.drought list)
    (j : {j : int | 0 <= j && j <= 80}) (m : {m : int | m <= 80 && Classes_spec.are_droughts i l maps ground ds j m}) (k : {k :
      int | j <= k && k < m}) :
    {u : unit | match year_at_ ds (k - j) with None -> false | Some d -> Classes_spec.is_drought i l maps ground d k} =
  Classes_spec.are_droughts_def i l maps ground ds j m; year_at__def ds (k - j);
  match ds with [] -> () | _ :: rest -> if k = j then () else year_listed i l maps ground rest (j + 1) m k

let[@def] rec compared_at (l : Pixel_spec.compared list) (n : int) : Pixel_spec.compared option =
  match l with [] -> None | a :: rest -> if n = 0 then Some a else compared_at rest (n - 1)
let rec (compared_listed @ total) (maps : Pixel_spec.maps) (ground : Stages.Zone.areas) (l : Pixel_spec.compared list)
    (j : {j : int | 0 <= j && j <= 80}) (m : {m : int | m <= 80 && Pixel_spec.are_compared l maps ground j m})
    (k : {k : int | j <= k && k < m}) :
    {u : unit | match compared_at l (k - j) with None -> false | Some a -> Pixel_spec.is_compared a maps ground k} =
  Pixel_spec.are_compared_def l maps ground j m; compared_at_def l (k - j);
  match l with [] -> () | _ :: rest -> if k = j then () else compared_listed maps ground rest (j + 1) m k

(* The class of the window that starts in week 19 + k of year [j] is that of the exact indices. It is 0 when the rains did not
   set in, or set in later. *)
let[@def] says_class (i : input) (l : lists) (d : Season_join.drought) (j : int) (k : int) =
  number_at d.windows k = class_of_window (read_for i l j) d.season k
  && (number_at d.windows k = 0 || (0 <= d.season.onset && d.season.onset <= k))

(* The label of week 19 + w is that of the worst window that has the week. *)
let[@def] class_at (d : Season_join.drought) (k : int) = if 0 <= k && k < 22 then number_at d.windows k else 0
let[@def] says_label (d : Season_join.drought) (w : int) =
  let a : int = class_at d (w - 3) in let b : int = class_at d (w - 2) in let c : int = class_at d (w - 1) in
    let e : int = class_at d w in
  let q : int = number_at d.labels w in
  a <= q && b <= q && c <= q && e <= q && (q = a || q = b || q = c || q = e)


let (drought_of @ total) (i : Classes_spec.input) (f : {f : Classes_spec.figures | Classes_spec.is_answer i (Figures f)})
    (j : {j : season_number | j < count i.weather.seasons}) :
    {u : unit | match year_at_ f.pixels.drought j with None -> false
      | Some d -> Classes_spec.is_drought i.weather f.lists f.pixels.maps f.pixels.ground d j} =
  Classes_spec.is_answer_def i (Figures f); good_def i.weather; satisfies_def i.weather Years;
  year_listed i.weather f.lists f.pixels.maps f.pixels.ground f.pixels.drought 0 (count i.weather.seasons) j

(* The area sown and the usual area of year [j] are of the common land that stands beside them. They are missing together, and
   only when that land has no area. None of them is more than the common land, and that is not more than all land. *)
let (sown_and_compared @ total) (i : Classes_spec.input) (f : {f : Classes_spec.figures | Classes_spec.is_answer i (Figures f)})
    (j : {j : season_number | j < count i.weather.seasons}) :
    {u : unit | let maps = f.pixels.maps in let ground = f.pixels.ground in
      match year_at_ f.pixels.drought j, compared_at f.pixels.compared j with
      | Some d, Some a -> let sown k = Pixel_spec.part_area maps ground j (Sown k) in
        a.common = Pixel_spec.part_area maps ground j Common && a.land_ = Pixel_spec.inside maps ground j
        && 0 <= a.common && a.common <= a.land_ && 0 <= sown j && sown j <= a.common
        && d.season.sown = (if a.common = 0 then -1 else 8 * sown j)
        && d.season.usual = (if a.common = 0 then -1
          else sown 0 + sown 1 + sown 2 + sown 3 + sown 4 + sown 5 + sown 6 + sown 7)
      | _ -> false} =
  let maps = f.pixels.maps in let ground = f.pixels.ground in
  Classes_spec.is_answer_def i (Figures f); good_def i.weather; satisfies_def i.weather Years; drought_of i f j;
  compared_listed maps ground f.pixels.compared 0 (count i.weather.seasons) j;
  Pixel_spec.sown_area_def maps ground j; Pixel_spec.usual_area_def maps ground j;
  let one (n : {n : int | 0 <= n && n < 8}) : {u : unit | Pixel_spec.sown_years maps ground j (n + 1)
    = Pixel_spec.sown_years maps ground j n + Pixel_spec.part_area maps ground j (Sown n)} = Pixel_spec.sown_years_def maps ground j (n + 1) in
  Pixel_spec.sown_years_def maps ground j 0; one 0; one 1; one 2; one 3; one 4; one 5; one 6; one 7;
  match year_at_ f.pixels.drought j, compared_at f.pixels.compared j with
  | Some d, Some a -> Classes_spec.is_drought_def i.weather f.lists maps ground d j; Pixel_spec.is_compared_def a maps ground j
  | _ -> ()

let (class_says @ total) (i : Classes_spec.input) (f : {f : Classes_spec.figures | Classes_spec.is_answer i (Figures f)})
    (j : {j : season_number | j < count i.weather.seasons}) (k : window) :
    {u : unit | match year_at_ f.pixels.drought j with None -> false | Some d -> says_class i.weather f.lists d j k} =
  drought_of i f j;
  match year_at_ f.pixels.drought j with
  | None -> ()
  | Some d ->
    let s = d.season in
    Classes_spec.is_drought_def i.weather f.lists f.pixels.maps f.pixels.ground d j; says_class_def i.weather f.lists d j k;
    exact_window i.weather f.lists j s k; same_number d.windows (Season_spec.classes s) k; Season_spec.classes_def s;
      windows_from_def s 0; window_listed s 0 k;
    if s.onset < 0 || k < s.onset then Drought_laws.none_before_onset s k else ()

let (label_says @ total) (i : Classes_spec.input) (f : {f : Classes_spec.figures | Classes_spec.is_answer i (Figures f)})
    (j : {j : season_number | j < count i.weather.seasons}) (w : {w : Drought_spec.weeks | w < 25}) :
    {u : unit | match year_at_ f.pixels.drought j with None -> false | Some d -> says_label d w} =
  drought_of i f j;
  match year_at_ f.pixels.drought j with
  | None -> ()
  | Some d ->
    let s = d.season in
    Classes_spec.is_drought_def i.weather f.lists f.pixels.maps f.pixels.ground d j; says_label_def d w;
    same_number d.labels (Season_spec.labels s) w; Season_spec.labels_def s; labels_from_def s 0; label_listed s 0 w;
      label_of_def s w; Drought_spec.label_def s 25 w;
    let (at @ total) (k : {k : int | -3 <= k && k < 25}) : {u : unit | class_at d k = class_of_start s k} =
      class_of_start_def s k; class_at_def d k; Drought_spec.in_season_def s 25 k;
      if 0 <= k && k < 22 then begin same_number d.windows (Season_spec.classes s) k; Season_spec.classes_def s;
        windows_from_def s 0; window_listed s 0 k end else () in
    at (w - 3); at (w - 2); at (w - 1); at w;
    class_of_start_def s (w - 3); class_of_start_def s (w - 2); class_of_start_def s (w - 1); class_of_start_def s w;
    let a = Drought_spec.in_season s 25 (w - 3) in let b = Drought_spec.in_season s 25 (w - 2) in
    let c = Drought_spec.in_season s 25 (w - 1) in let e = Drought_spec.in_season s 25 w in
    Drought_spec.larger_def a b; Drought_spec.larger_def (Drought_spec.larger a b) c;
    Drought_spec.larger_def (Drought_spec.larger (Drought_spec.larger a b) c) e
