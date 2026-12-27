(* A season that is cut out of the weather of [Weather_spec] has the numbers of the images and of the daily rain of its
   own year, and its drought classes are those of the exact indices. For every pipeline that takes [Season_spec.weather],
   wherever its land comes from. *)
open Indices_spec
open Weather_spec
open Weather_laws

(* {1 Definition} *)

(* What the drought stages say about season [j] and the weather, without the land. *)
let[@def] cut (s : Drought_spec.season) (x : Season_spec.weather) (j : int) =
  s.onset = Season_spec.onset_of (Join_spec.cell x.onset j)
  && Iarray.length s.rain = 25 && Iarray.length s.normal = 25 && Iarray.length s.spi = 22
  && Iarray.length s.vci = 22 && Iarray.length s.mai = 22
  && Season_spec.weeks s.rain x.rain j 25 && Season_spec.weeks s.normal x.normal j 25
  && Season_spec.indices s.spi x j 22 && Season_spec.windows s.vci x.vci j 22 && Season_spec.windows s.mai x.mai j 22

(* The levels of the exact mean VCI and of the exact MAI of a window, and whether its SPI is surely under -1.5. *)
let[@def] vci_level (t : Indices_season.input) (k : int) =
  let v : view = Indices_season.view_of t k in
  let n : int = Iarray.length t.crop in
  let m : int = known_pixels v t.ndvi t.ndwi t.crop n in
  if m = 0 then 0 else if Indices_laws.Share.mean_under (total v t.ndvi t.ndwi t.crop n) m 4_000 then 2
  else if Indices_laws.Share.mean_under (total v t.ndvi t.ndwi t.crop n) m 6_000 then 1 else 0

let[@def] mai_level (t : Indices_season.input) (k : int) =
  let n : int = Iarray.length t.crop in
  let d : int = window_day t.year (19 + k) in
  let e : int = water t.et t.et t.pet (t.year - t.first_water) d t.crop n in
  let p : int = water t.pet t.et t.pet (t.year - t.first_water) d t.crop n in
  if p = 0 then 0 else if 2 * e <= p then 2 else if 4 * e <= 3 * p then 1 else 0

let[@def] low_spi (t : Indices_season.input) (k : int) =
  match Indices_season.verdict_in t k with Low -> true | Not_low | Missing | Open -> false

(* The class of window [k] by the exact indices. Rain is in whole micrometres, as [s] has it. *)
let[@def] class_of_window (t : Indices_season.input) (s : Drought_spec.season) (k : int) =
  if s.onset < 0 then 0
  else
    Drought_spec.class_of
      (s.onset <= k
       && ((Drought_spec.dry s.rain s.normal k && Drought_spec.dry s.rain s.normal (k + 1) && Drought_spec.dry s.rain s.normal
         (k + 2)
            && Drought_spec.dry s.rain s.normal (k + 3)) || Drought_spec.scanty s.rain s.normal k || low_spi t k))
      (vci_level t k) (mai_level t k) (Drought_spec.sown_level s.sown s.usual)

(* The first [n] weeks, and the first [n] windows. *)
let[@def] rec weeks_right (t : Indices_season.input) (s : Drought_spec.season) (n : int) =
  if 0 < n then Indices_season.right t Rain (n - 1) (Values.item s.rain (n - 1)) && Indices_season.right t Normal (n - 1)
    (Values.item s.normal (n - 1))
    && weeks_right t s (n - 1)
  else true
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] rec windows_right (t : Indices_season.input) (s : Drought_spec.season) (n : int) =
  if 0 < n then Indices_season.right t Vci (n - 1) (Values.item s.vci (n - 1)) && Indices_season.right t Mai (n - 1)
    (Values.item s.mai (n - 1))
    && Drought_spec.low_spi s.spi (n - 1) = low_spi t (n - 1) && Drought_spec.window s (n - 1) = class_of_window t s (n - 1)
    && windows_right t s (n - 1)
  else true
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The numbers and classes of season [j], for given land. *)
let[@def] is_exact (i : input) (l : lists) (j : int) (s : Drought_spec.season) =
  s.onset = Season_spec.onset_of (season_at i.seasons j).onset && Iarray.length s.rain = 25 && Iarray.length s.normal = 25
  && Iarray.length s.spi = 22 && Iarray.length s.vci = 22 && Iarray.length s.mai = 22
  && weeks_right (read_for i l j) s 25 && windows_right (read_for i l j) s 22

(* {1 Laws} *)

type window = {k : int | 0 <= k && k < 22}

(* As in [Indices_handover], for a record that goes on after the season. *)
let (vci_level_is @ total) (t : readable) (k : window) (q : {q : int | Indices_season.right t Vci k q && -1 <= q && q <=
  10_000}) :
    {u : unit | Drought_spec.vci_level q = vci_level t k} =
  let v = Indices_season.view_of t k in let n = Iarray.length t.crop in
  readable_def t; vci_level_def t k; Indices_season.view_of_def t k; Indices_season.right_def t Vci k q;
    is_vci_def v t.ndvi t.ndwi t.crop q;
  Indices_green.total_size v t.ndvi t.ndwi t.crop n;
  let m = known_pixels v t.ndvi t.ndwi t.crop n in let s = total v t.ndvi t.ndwi t.crop n in
  Indices_green.Size.within_def s m; Drought_spec.vci_level_def q;
  if m = 0 then () else begin Indices_handover.mean_small s m q; Indices_laws.vci_level_is_exact s m q end

let (mai_level_is @ total) (t : readable) (k : window) (q : {q : int | Indices_season.right t Mai k q && -1 <= q && q <=
  100_000}) :
    {u : unit | Drought_spec.mai_level q = mai_level t k} =
  let j = t.year - t.first_water in let n = Iarray.length t.crop in let d = window_day t.year (19 + k) in
  readable_def t; mai_level_def t k; Indices_season.right_def t Mai k q; is_mai_def t.et t.pet t.year j (19 + k) t.crop q;
  window_day_def t.year (19 + k); leap_day_def t.year; week_start_def (leap_day t.year) (19 + k);
    Indices_laws.water_small t.et t.pet j d t.crop n;
  let e = water t.et t.et t.pet j d t.crop n in let p = water t.pet t.et t.pet j d t.crop n in
  is_moisture_def e p q; Drought_spec.mai_level_def q;
  if p = 0 then () else begin Indices_laws.moisture_small e p q; Indices_laws.mai_level_is_exact e p q end

let rec (week_cut @ total) (s : int iarray) (all : int iarray) (j : int) (n : {n : int | Season_spec.weeks s all j n}) (m : {m :
  int | 0 <= m && m < n}) :
    {u : unit | Join_spec.cell s m = Join_spec.cell all (52 * j + 18 + m)} =
  Season_spec.weeks_def s all j n; if m = n - 1 then () else week_cut s all j (n - 1) m
[@@decreases let n : int = n in if 0 < n then n else 0]

let rec (window_cut @ total) (s : int iarray) (all : int iarray) (j : int) (n : {n : int | Season_spec.windows s all j n})
  (m : {m : int | 0 <= m && m < n}) :
    {u : unit | Join_spec.cell s m = Join_spec.cell all (22 * j + m)} =
  Season_spec.windows_def s all j n; if m = n - 1 then () else window_cut s all j (n - 1) m
[@@decreases let n : int = n in if 0 < n then n else 0]

let rec (index_cut @ total) (s : int iarray) (x : Season_spec.weather) (j : int) (n : {n : int | Season_spec.indices s x j n})
  (m : {m : int | 0 <= m && m < n}) :
    {u : unit | Join_spec.cell s m = (if Join_spec.cell x.spi_known (22 * j + m) = 1 then Season_spec.milli (Join_spec.cell x.spi
      (22 * j + m)) else -1_000_000)} =
  Season_spec.indices_def s x j n; if m = n - 1 then () else index_cut s x j (n - 1) m
[@@decreases let n : int = n in if 0 < n then n else 0]

type season_number = {j : int | 0 <= j && j < 80}

let (held @ total) (i : input) (l : lists) (x : {x : Season_spec.weather | is_weather i l x}) (kind : kind) (a : int iarray)
    (years : {n : int | filled i l kind a n}) (j : {j : season_number | j < years}) (m : {m : int | 0 <= m && m < wide kind}) :
    {u : unit | number i l kind j m (Join_spec.cell a (start kind j + m)) && lowest kind <= Join_spec.cell a (start kind j + m)
      && Join_spec.cell a (start kind j + m) <= highest_ kind} =
  filled_def i l kind a years; in_years i l kind a years j m

let (week_right @ total) (i : fit) (l : {l : lists | are_lists i l}) (x : {x : Season_spec.weather | is_weather i l x})
    (j : {j : season_number | j < count i.seasons}) (s : {s : Drought_spec.season | cut s x j}) (k : {k : int | 0 <= k
      && k < 25}) :
    {u : unit | Indices_season.right (read_for i l j) Rain k (Values.item s.rain k) && Indices_season.right
      (read_for i l j) Normal k (Values.item s.normal k)} =
  let n = count i.seasons in let m = 18 + k in
  cut_def s x j; is_weather_def i l x; wide_def Week_rain; wide_def Week_normal; start_def Week_rain j; start_def Week_normal j;
  held i l x Week_rain x.rain n j m; held i l x Week_normal x.normal n j m;
  number_def i l Week_rain j m (Join_spec.cell x.rain (52 * j + m)); number_def i l Week_normal j m (Join_spec.cell x.normal
    (52 * j + m));
  week_cut s.rain x.rain j 25 k; week_cut s.normal x.normal j 25 k;
  Join_spec.cell_def s.rain k; Join_spec.cell_def s.normal k; Values.item_def s.rain k; Values.item_def s.normal k

let (window_right @ total) (i : fit) (l : {l : lists | are_lists i l}) (x : {x : Season_spec.weather | is_weather i l x})
    (j : {j : season_number | j < count i.seasons}) (s : {s : Drought_spec.season | cut s x j}) (k : window) :
    {u : unit | (let t : Indices_season.input = read_for i l j in
      Indices_season.right t Vci k (Values.item s.vci k) && Indices_season.right t Mai k (Values.item s.mai k)
      && Drought_spec.low_spi s.spi k = low_spi t k && Drought_spec.window s k = class_of_window t s k)} =
  let n = count i.seasons in let t0 = read_for i l j in
  season_reads i l j; readable_def t0; let t : readable = t0 in
  cut_def s x j; is_weather_def i l x;
  wide_def Greenness; wide_def Moist; wide_def Index; wide_def Index_known; start_def Greenness j; start_def Moist j;
    start_def Index j; start_def Index_known j;
  lowest_def Greenness; lowest_def Moist; highest__def Greenness; highest__def Moist;
  held i l x Greenness x.vci n j k; held i l x Moist x.mai n j k; held i l x Index x.spi n j k;
    held i l x Index_known x.spi_known n j k;
  let p = 22 * j + k in
  number_def i l Greenness j k (Join_spec.cell x.vci p); number_def i l Moist j k (Join_spec.cell x.mai p);
  number_def i l Index j k (Join_spec.cell x.spi p); number_def i l Index_known j k (Join_spec.cell x.spi_known p);
  window_cut s.vci x.vci j 22 k; window_cut s.mai x.mai j 22 k; index_cut s.spi x j 22 k;
  Join_spec.cell_def s.vci k; Join_spec.cell_def s.mai k; Join_spec.cell_def s.spi k; Values.item_def s.vci k;
    Values.item_def s.mai k;
  let v = Values.item s.vci k in let q = Values.item s.mai k in
  vci_level_is t k v; mai_level_is t k q;
  Season_spec.milli_def (Join_spec.cell x.spi p); Drought_spec.spi_at_def s.spi k; Drought_spec.low_spi_def s.spi k;
    low_spi_def t k;
  Drought_spec.at_def s.vci 10_000 k; Drought_spec.at_def s.mai 100_000 k; Drought_spec.trigger_def s.rain s.normal s.spi k;
  Drought_spec.window_def s k; class_of_window_def t s k

let rec (weeks_are_right @ total) (i : fit) (l : {l : lists | are_lists i l}) (x : {x : Season_spec.weather | is_weather i l x})
    (j : {j : season_number | j < count i.seasons}) (s : {s : Drought_spec.season | cut s x j}) (n : {n : int | 0 <= n && n <=
      25}) :
    {u : unit | weeks_right (read_for i l j) s n} =
  weeks_right_def (read_for i l j) s n; if n = 0 then () else begin weeks_are_right i l x j s (n - 1); week_right i l x j s
    (n - 1) end
[@@decreases let n : int = n in n]

let rec (windows_are_right @ total) (i : fit) (l : {l : lists | are_lists i l}) (x : {x : Season_spec.weather | is_weather i l x})
    (j : {j : season_number | j < count i.seasons}) (s : {s : Drought_spec.season | cut s x j}) (n : {n : int | 0 <= n && n <=
      22}) :
    {u : unit | windows_right (read_for i l j) s n} =
  windows_right_def (read_for i l j) s n; if n = 0 then () else begin windows_are_right i l x j s (n - 1); window_right i l x j s
    (n - 1) end
[@@decreases let n : int = n in n]

(* Every season that a drought stage cuts out of this weather. *)
let (season_is_exact @ total) (i : fit) (l : {l : lists | are_lists i l}) (x : {x : Season_spec.weather | is_weather i l x})
    (j : {j : season_number | j < count i.seasons}) (s : {s : Drought_spec.season | cut s x j}) : {u : unit | is_exact i l j s} =
  is_exact_def i l j s; cut_def s x j; weeks_are_right i l x j s 25; windows_are_right i l x j s 22;
  is_weather_def i l x; wide_def Set_in; start_def Set_in j; held i l x Set_in x.onset (count i.seasons) j 0;
    number_def i l Set_in j 0 (Join_spec.cell x.onset j)

(* What the SPI of any window of any season says: the premise of the theorems in native/gamma/lean/Answer.lean. *)
let (spi_is_supported @ total) (i : fit) (l : {l : lists | are_lists i l}) (j : {j : season_number | j < count i.seasons}) (k :
  window) :
    {u : unit | (let t : Indices_season.input = read_for i l j in
      Handover.supported t.rain t.first_rain t.cells (19 + k) (t.year - t.first_rain) (Indices_season.verdict_in t k))} =
  let t = read_for i l j in
  season_reads i l j; readable_def t; Indices_season.verdict_in_def t k;
  Handover.side_is_supported t.rain t.first_rain t.cells (19 + k) (t.year - t.first_rain)
