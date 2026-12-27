(* Crops and drought of a watershed from the areas of its classes of land and the
   weather of each season. [Season_spec.good_areas] and [good_weather] say which input
   they take. *)
open Join_spec
open Join_kernel
open Season_spec

type index = {j : int | 0 <= j && j < 81}

let[@inline] (class_at @ total) (areas : int iarray) (j : index) (g : {g : int | 1 <= g && g <= 14}) :
    {a : int | a = class_area areas j g} =
  ghost_ (class_area_def areas j g);
  get areas (14 * j + (g - 1))

let rec (add @ total) (areas : int iarray) (j : index) (g : {g : int | 0 <= g && g <= 14}) :
    {t : int | t = -1 || (t = up_to areas j g && 0 <= t && t <= g * 100_000_000_000_000)} =
  ghost_ (up_to_def areas j g);
  if g = 0 then 0
  else begin
    let t = add areas j (g - 1) in
    let a = class_at areas j g in
    if t < 0 || a < 0 || a > 100_000_000_000_000 then -1 else t + a
  end
[@@decreases let g : int = g in g]

type rows = { fine : bool; years : Crops_spec.good list }

let rec (years_from @ total) (areas : int iarray) (j : {j : int | 0 <= j && j <= 81})
    (m : {m : int | j <= m && m <= 81}) :
    {r : rows | r.fine = false || are_years r.years areas j m} =
  if j = m then begin
    let ys : Crops_spec.good list = [] in
    ghost_ (are_years_def ys areas j m); { fine = true; years = ys }
  end else begin
    let zone = add areas j 14 in
    let y = { Crops_spec.kharif = class_at areas j 8; other = class_at areas j 9;
              double = class_at areas j 10; triple = class_at areas j 11;
              gap = class_at areas j 14; zone } in
    ghost_ (Crops_spec.fits_def y; is_year_def y areas j);
    if 0 <= y.kharif && y.kharif <= 100_000_000_000_000 && 0 <= y.other && y.other <= 100_000_000_000_000
       && 0 <= y.double && y.double <= 100_000_000_000_000 && 0 <= y.triple && y.triple <= 100_000_000_000_000
       && 0 <= y.gap && y.gap <= 100_000_000_000_000 && 0 <= zone && zone <= 100_000_000_000_000
       && y.kharif + y.other + y.double + y.triple + y.gap <= zone
    then begin
      let rest = years_from areas (j + 1) m in
      let ys : Crops_spec.good list = y :: rest.years in
      ghost_ (are_years_def ys areas j m);
      { fine = rest.fine; years = ys }
    end else { fine = false; years = [] }
  end
[@@decreases let j : int = j in let m : int = m in m - j]

type crops = { accepted : bool; of_years : Crops_spec.good list; figures : Crops_spec.figures list }

let[@inline] (whole @ total) (s : int iarray) (n : int) (low : int) (high : int) :
    {b : bool | b = (Iarray.length s = n && within s low high 0)} =
  Iarray.length s = n && all_within s low high 0

let (areas_are_good @ total) (areas : int iarray) (years : int) : {b : bool | b = good_areas areas years} =
  ghost_ (good_areas_def areas years);
  1 <= years && years <= 80 && whole areas (14 * years) 0 100_000_000_000_000

let (weather_is_good @ total) (x : weather) (years : int) : {b : bool | b = good_weather x years} =
  ghost_ (good_weather_def x years);
  8 <= years && years <= 80
  && whole x.rain (52 * years) (-1) 1_000_000_000 && whole x.normal (52 * years) (-1) 1_000_000_000
  && whole x.spi (22 * years) (-1_000_000) 1_000_000 && whole x.spi_known (22 * years) 0 1
  && whole x.vci (22 * years) (-1) 10_000 && whole x.mai (22 * years) (-1) 100_000
  && whole x.onset years (-1) 53

(* A year with land without data has no figures. *)
let (crops @ total) (areas : int iarray) (m : {m : int | 0 <= m && m <= 80}) :
    {c : crops | c.accepted = false
      || (good_areas areas m && are_years c.of_years areas 0 m
          && Crops_spec.all_right 0 (Crops_spec.largest 0 c.of_years) c.of_years c.figures)} =
  ghost_ (good_areas_def areas m);
  let r = years_from areas 0 m in
  if areas_are_good areas m && r.fine then { accepted = true; of_years = r.years; figures = Crops_kernel.run 0 r.years }
  else { accepted = false; of_years = []; figures = [] }

(* {1 Drought} *)

let (kharif_of @ total) (areas : int iarray) (j : index) : {a : int | a = -2 || (a = kharif areas j && -1 <= a && a <= 300_000_000_000_000)} =
  ghost_ (kharif_def areas j);
  let all = add areas j 14 in
  if all < 0 then -2
  else if class_at areas j 14 = 0 && 0 < all then begin
    let a = class_at areas j 8 in let b = class_at areas j 10 in let c = class_at areas j 11 in
    if 0 <= a && a <= 100_000_000_000_000 && 0 <= b && b <= 100_000_000_000_000
       && 0 <= c && c <= 100_000_000_000_000 then a + b + c else -2
  end else -1

(* It is the kharif land that the crops stage reports for the year, missing or not. *)
let (kharif_agrees @ total) (areas : int iarray) (j : int) (m : int)
    (y : {y : Crops_spec.year | is_year y areas j && 0 <= y.gap})
    (f : {f : Crops_spec.figures | Crops_spec.right 0 m y f}) :
    {u : unit | kharif areas j = f.kharif_area} =
  is_year_def y areas j; kharif_def areas j; Crops_spec.in_kharif_def y;
  Crops_spec.known_def 0 y; Crops_spec.right_def 0 m y f

let rec (usual_of @ total) (areas : int iarray) (n : {n : int | 0 <= n && n <= 8}) :
    {a : int | a = -2 || (a = kharif_sum areas n && -1 <= a && a <= n * 300_000_000_000_000)} =
  ghost_ (kharif_sum_def areas n);
  if n = 0 then 0
  else begin
    let a = usual_of areas (n - 1) in
    let b = kharif_of areas (n - 1) in
    ghost_ (Balance_spec.plus_def a b);
    if a = -2 || b = -2 then -2 else Balance_kernel.add a b
  end
[@@decreases let n : int = n in n]

let (milli_of @ total) (x : int) : {m : int | m = milli x} =
  ghost_ (milli_def x);
  if x < -1_000_000 || x > 1_000_000 then -1_000_000
  else if 0 <= x then Int.Refined.div x 10
  else - (Int.Refined.div (9 - x) 10)

(* Rounding down does not move an index over the limit of -1.5. *)
let (milli_keeps @ total) (x : {x : int | -1_000_000 <= x && x <= 1_000_000}) :
    {u : unit | (milli x < -1_500) = (x < -15_000)} =
  milli_def x

let rec (check_weeks @ total) (s : int iarray) (all : int iarray) (j : index)
    (w : {w : int | 0 <= w && w <= 25}) : {b : bool | b = weeks s all j w} =
  ghost_ (weeks_def s all j w);
  if w = 0 then true
  else begin
    get s (w - 1) = get all (52 * j + 18 + (w - 1)) && check_weeks s all j (w - 1)
  end
[@@decreases let w : int = w in w]

let rec (check_windows @ total) (s : int iarray) (all : int iarray) (j : index)
    (w : {w : int | 0 <= w && w <= 22}) : {b : bool | b = windows s all j w} =
  ghost_ (windows_def s all j w);
  if w = 0 then true
  else get s (w - 1) = get all (22 * j + (w - 1)) && check_windows s all j (w - 1)
[@@decreases let w : int = w in w]

let (index_of @ total) (x : weather) (i : int) :
    {v : int | v = (if cell x.spi_known i = 1 then milli (cell x.spi i) else -1_000_000)} =
  if get x.spi_known i = 1 then milli_of (get x.spi i) else -1_000_000

let rec (check_indices @ total) (s : int iarray) (x : weather) (j : index)
    (w : {w : int | 0 <= w && w <= 22}) : {b : bool | b = indices s x j w} =
  ghost_ (indices_def s x j w);
  if w = 0 then true
  else get s (w - 1) = index_of x (22 * j + (w - 1)) && check_indices s x j (w - 1)
[@@decreases let w : int = w in w]

let[@inline] (week_of @ total) (v : int) : {o : int | o = onset_of v} =
  ghost_ (onset_of_def v);
  if v < 0 || 43 < v then -1 else if v < 19 then 0 else v - 19

type drought = { ok : bool; season : Drought_spec.season; labels : int list; windows : int list; dry_spell : int }

let init (n : int) (f : int -> int) = (Iarray.init : int -> local_ (int -> int) -> int iarray) n f

let none = Iarray.of_list []
let nothing : Drought_spec.season =
  { onset = -1; rain = none; normal = none; spi = none; vci = none; mai = none; sown = -1; usual = -1 }
let no_drought = { ok = false; season = nothing; labels = []; windows = []; dry_spell = 0 }

(* The drought of year [j] of [years]. *)
let drought (areas : int iarray) (x : weather) (years : int) (j : index) :
    {d : drought | d.ok = false
      || (good_areas areas years && good_weather x years && j < years && is_season d.season x areas j && d.labels === labels d.season
          && d.windows === classes d.season
          && d.dry_spell = spell d.season)} =
  if not (areas_are_good areas years) || not (weather_is_good x years) || j >= years then no_drought
  else
  let k = kharif_of areas j in
  let usual = usual_of areas 8 in
  if k = -2 || usual = -2 then no_drought
  else begin
    ghost_ (sown8_def areas j);
    let sown = if k < 0 then -1 else 8 * k in
    let part (all : int iarray) (from : int) (n : int) = init n (fun w -> if 0 <= w && w < 60 && 0 <= from && from < 10_000 then get all (from + w) else -1) in
    let rain = part x.rain (52 * j + 18) 25 in
    let normal = part x.normal (52 * j + 18) 25 in
    let vci = part x.vci (22 * j) 22 in
    let mai = part x.mai (22 * j) 22 in
    let spi = init 22 (fun w -> if 0 <= w && w < 22 then index_of x (22 * j + w) else -1_000_000) in
    let s : Drought_spec.season = { onset = week_of (get x.onset j); rain; normal; spi; vci; mai; sown; usual } in
    ghost_ (is_season_def s x areas j; labels_def s; classes_def s; spell_def s);
    if Iarray.length rain = 25 && Iarray.length normal = 25 && Iarray.length spi = 22
       && Iarray.length vci = 22 && Iarray.length mai = 22 && check_weeks rain x.rain j 25 && check_weeks normal x.normal j 25 && check_indices spi x j 22
       && check_windows vci x.vci j 22 && check_windows mai x.mai j 22
    then { ok = true; season = s; labels = Drought_kernel.all_weeks s 25 0;
           windows = Drought_kernel.all_windows s 25 0; dry_spell = Drought_kernel.spell s 25 }
    else no_drought
  end
