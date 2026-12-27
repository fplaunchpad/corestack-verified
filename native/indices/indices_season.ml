(* All indices of one watershed and season, handed over as the season of the drought stage.
   Refuses input whose arrays do not fit together, and nothing else. *)
open Values
open Indices_spec
open Indices_green
open Indices_water

(* [ndvi], [ndwi] and [clear] start in year [first_green], [et] and [pet] in [first_water] and
   [rain] in [first_rain]. An image that is missing is an empty array. [crop] has the cropland
   pixels of the watershed, and [cells] the rain cell of each of its pixels. [g_low] and
   [g_high] are bounds of the gamma distribution for each window, in billionths. *)
type input = {
  year : int;
  first_green : int; ndvi : images; ndwi : images; clear : images; green_pixels : int;
  first_water : int; et : images; pet : images; water_pixels : int;
  first_rain : int; rain : images; rain_cells : int;
  crop : int iarray; cells : int iarray;
  g_low : int iarray; g_high : int iarray;
  cloudy_years : bool; least : int;
  onset : int; sown : int; usual : int;
}

(* {1 What is good input} *)

let[@def] between (a : int) (x : int) (b : int) = a <= x && x <= b

(* The first [n] images are empty or have [size] values. *)
let[@def] rec sized (m : images) (size : int) (n : int) =
  if 0 < n then
    (if n <= Iarray.length m then
      let j : {j : int | 0 <= j && j < Iarray.length m} = n - 1 in
      let row : int iarray = Iarray.Refined.get m j in
      Iarray.length row = 0 || Iarray.length row = size
    else false) && sized m size (n - 1)
  else true
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The first [n] numbers lie from [a] to [b]. *)
let[@def] rec all_in (x : int iarray) (a : int) (b : int) (n : int) =
  if 0 < n then n <= Iarray.length x && between a (item x (n - 1)) b && all_in x a b (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] rec ordered (x : int iarray) (y : int iarray) (n : int) =
  if 0 < n then item x (n - 1) <= item y (n - 1) && ordered x y (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] has_images (m : images) (each : int) (first : int) (year : int) (size : int) =
  Iarray.length m = each * (year - first + 1) && sized m size (Iarray.length m)

let[@def] good_years (i : input) =
  between 1900 i.year 2100 && between 1900 i.first_green i.year && between 1900 i.first_water i.year
  && between 1900 i.first_rain (i.year - 1)

let[@def] good_images (i : input) =
  has_images i.ndvi 23 i.first_green i.year i.green_pixels && has_images i.ndwi 23 i.first_green i.year i.green_pixels
  && has_images i.clear 23 i.first_green i.year i.green_pixels
  && has_images i.et 23 i.first_water i.year i.water_pixels && has_images i.pet 23 i.first_water i.year i.water_pixels
  && has_images i.rain 366 i.first_rain i.year i.rain_cells

(* Vegetation and moisture have the same pixels, because [crop] is used for both. *)
let[@def] good_places (i : input) =
  0 < i.green_pixels && i.green_pixels = i.water_pixels && 0 < i.rain_cells
  && Iarray.length i.crop <= 100_000 && all_in i.crop 0 (i.green_pixels - 1) (Iarray.length i.crop)
  && between 1 (Iarray.length i.cells) 100_000 && all_in i.cells 0 (i.rain_cells - 1) (Iarray.length i.cells)

let[@def] good_rest (i : input) =
  Iarray.length i.g_low = 22 && Iarray.length i.g_high = 22 && all_in i.g_low 0 1_000_000_000 22
  && all_in i.g_high 0 1_000_000_000 22 && ordered i.g_low i.g_high 22
  && 1 <= i.least && between (-1) i.onset 24
  && between (-1) i.sown 100_000_000_000_000_000 && between (-1) i.usual 100_000_000_000_000_000

let[@def] good (i : input) = good_years i && good_images i && good_places i && good_rest i

(* {1 What the season has}  Week k is standard week 19 + k, and window k starts in it. *)

let[@def] view_of (i : input) (k : int) =
  { first = i.first_green; season = i.year - i.first_green; window = 19 + k; cloudy_years = i.cloudy_years;
    least = i.least; clear = i.clear }

let[@def] verdict_in (i : input) (k : int) =
  verdict i.rain i.first_rain i.cells (19 + k) (i.year - i.first_rain) (item i.g_low k) (item i.g_high k)

type series = Rain | Normal | Vci | Mai | Spi

(* [q] is the number of week or window [k] in a series. *)
let[@def] right (i : input) (of_ : series) (k : int) (q : int) =
  match of_ with
  | Rain -> is_rain i.rain i.first_rain i.cells (19 + k) (i.year - i.first_rain) q
  | Normal -> is_normal i.rain i.first_rain i.cells (19 + k) (i.year - i.first_rain) q
  | Vci -> is_vci (view_of i k) i.ndvi i.ndwi i.crop q
  | Mai -> is_mai i.et i.pet i.year (i.year - i.first_water) (19 + k) i.crop q
  | Spi -> q = as_spi (verdict_in i k)

(* The first [n] numbers of an array. *)
let[@def] rec every (i : input) (of_ : series) (a : int iarray) (n : int) =
  if 0 < n then right i of_ (n - 1) (item a (n - 1)) && every i of_ a (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] filled (i : input) (of_ : series) (a : int iarray) (n : int) = Iarray.length a = n && every i of_ a n

let[@def] is_season (i : input) (s : Drought_spec.season) =
  s.onset = i.onset && s.sown = i.sown && s.usual = i.usual
  && filled i Rain s.rain 25 && filled i Normal s.normal 25
  && filled i Vci s.vci 22 && filled i Mai s.mai 22 && filled i Spi s.spi 22

(* {1 Code} *)

let[@inline] (is_between @ total) (a : int) (x : int) (b : int) : {t : bool | t = between a x b} =
  ghost_ (between_def a x b); a <= x && x <= b

let rec (check_sized @ total) (m : images) (size : int) (n : {n : int | 0 <= n}) : {b : bool | b = sized m size n} =
  ghost_ (sized_def m size n);
  if n = 0 then true
  else if n <= Iarray.length m then begin
    let row = Iarray.Refined.get m (n - 1) in
    (Iarray.length row = 0 || Iarray.length row = size) && check_sized m size (n - 1)
  end else false
[@@decreases let n : int = n in n]

let rec (check_in @ total) (x : int iarray) (a : int) (b : int) (n : {n : int | 0 <= n}) : {t : bool | t = all_in x a b n} =
  ghost_ (all_in_def x a b n);
  if n = 0 then true else n <= Iarray.length x && is_between a (get x (n - 1)) b && check_in x a b (n - 1)
[@@decreases let n : int = n in n]

let rec (check_ordered @ total) (x : int iarray) (y : int iarray) (n : {n : int | 0 <= n}) : {t : bool | t = ordered x y n} =
  ghost_ (ordered_def x y n);
  if n = 0 then true else get x (n - 1) <= get y (n - 1) && check_ordered x y (n - 1)
[@@decreases let n : int = n in n]

let (check_images @ total) (m : images) (each : {e : int | e = 23 || e = 366}) (first : int) (year : int) (size : int) :
    {t : bool | t = has_images m each first year size} =
  ghost_ (has_images_def m each first year size);
  Iarray.length m = (if each = 23 then 23 * (year - first + 1) else 366 * (year - first + 1)) && check_sized m size (Iarray.length m)

let (is_good @ total) (i : input) : {t : bool | t = good i} =
  ghost_ (good_def i; good_years_def i; good_images_def i; good_places_def i; good_rest_def i);
  is_between 1900 i.year 2100 && is_between 1900 i.first_green i.year && is_between 1900 i.first_water i.year
  && is_between 1900 i.first_rain (i.year - 1)
  && check_images i.ndvi 23 i.first_green i.year i.green_pixels && check_images i.ndwi 23 i.first_green i.year i.green_pixels
  && check_images i.clear 23 i.first_green i.year i.green_pixels
  && check_images i.et 23 i.first_water i.year i.water_pixels && check_images i.pet 23 i.first_water i.year i.water_pixels
  && check_images i.rain 366 i.first_rain i.year i.rain_cells
  && 0 < i.green_pixels && i.green_pixels = i.water_pixels && 0 < i.rain_cells
  && Iarray.length i.crop <= 100_000 && check_in i.crop 0 (i.green_pixels - 1) (Iarray.length i.crop)
  && is_between 1 (Iarray.length i.cells) 100_000 && check_in i.cells 0 (i.rain_cells - 1) (Iarray.length i.cells)
  && Iarray.length i.g_low = 22 && Iarray.length i.g_high = 22 && check_in i.g_low 0 1_000_000_000 22
  && check_in i.g_high 0 1_000_000_000 22 && check_ordered i.g_low i.g_high 22
  && 1 <= i.least && is_between (-1) i.onset 24
  && is_between (-1) i.sown 100_000_000_000_000_000 && is_between (-1) i.usual 100_000_000_000_000_000

type week = {k : int | 0 <= k && k < 25}
type window = {k : int | 0 <= k && k < 22}
type fit = {i : input | good i}

(* What [good] says about the numbers that the parts ask for. *)
let (sizes @ total) (i : fit) :
    {u : unit | 0 <= i.year - i.first_green && i.year - i.first_green <= 200
      && 0 <= i.year - i.first_rain && i.year - i.first_rain <= 200 && 1 <= i.least
      && Iarray.length i.crop <= 100_000 && Iarray.length i.cells <= 100_000 && Iarray.length i.g_low = 22 && Iarray.length i.g_high = 22
      && -1 <= i.sown && i.sown <= 100_000_000_000_000_000 && -1 <= i.usual && i.usual <= 100_000_000_000_000_000} =
  good_def i; good_years_def i; good_places_def i; good_rest_def i;
  between_def 1900 i.year 2100; between_def 1900 i.first_green i.year; between_def 1900 i.first_rain (i.year - 1);
  between_def 1 (Iarray.length i.cells) 100_000;
  between_def (-1) i.sown 100_000_000_000_000_000; between_def (-1) i.usual 100_000_000_000_000_000

let rec (bound @ total) (x : int iarray) (a : int) (b : int) (n : {n : int | 0 <= n && all_in x a b n}) (k : {k : int | 0 <= k && k < n}) :
    {u : unit | a <= item x k && item x k <= b} =
  all_in_def x a b n; between_def a (item x (n - 1)) b;
  if k = n - 1 then () else bound x a b (n - 1) k
[@@decreases let n : int = n in n]

let rec (every_when @ total) (i : input) (of_ : series) (a : int iarray) (n : {n : int | 0 <= n})
    (one : ((k : {k : int | 0 <= k && k < n}) -> {u : unit | right i of_ k (item a k)}) @ total) : {u : unit | every i of_ a n} =
  every_def i of_ a n;
  if n = 0 then () else begin
    let m : {m : int | m = n - 1 && 0 <= m} = n - 1 in
    let (fewer @ total) (k : {k : int | 0 <= k && k < m}) : {u : unit | right i of_ k (item a k)} = one k in
    every_when i of_ a m fewer; one m
  end
[@@decreases let n : int = n in n]

(* An array written out place by place, so that nothing has to be assumed about how it is filled. *)
let (weeks_of @ total) (i : input) (of_ : series) (f : ((k : week) -> {q : int | right i of_ k q}) @ total) : {a : int iarray | filled i of_ a 25} =
  let a : int iarray =
    [: f 0; f 1; f 2; f 3; f 4; f 5; f 6; f 7; f 8; f 9; f 10; f 11; f 12;
       f 13; f 14; f 15; f 16; f 17; f 18; f 19; f 20; f 21; f 22; f 23; f 24 :] in
  let (one @ total) (k : week) : {u : unit | right i of_ k (item a k)} = item_def a k in
  ghost_ (every_when i of_ a 25 one; filled_def i of_ a 25); a

let (windows_of @ total) (i : input) (of_ : series) (f : ((k : window) -> {q : int | right i of_ k q}) @ total) : {a : int iarray | filled i of_ a 22} =
  let a : int iarray =
    [: f 0; f 1; f 2; f 3; f 4; f 5; f 6; f 7; f 8; f 9; f 10; f 11; f 12;
       f 13; f 14; f 15; f 16; f 17; f 18; f 19; f 20; f 21 :] in
  let (one @ total) (k : window) : {u : unit | right i of_ k (item a k)} = item_def a k in
  ghost_ (every_when i of_ a 22 one; filled_def i of_ a 22); a

let (rain_in @ total) (i : fit) (k : week) : {q : int | right i Rain k q} =
  ghost_ (sizes i);
  let q = rain_of i.rain i.first_rain i.cells (19 + k) (i.year - i.first_rain) in ghost_ (right_def i Rain k q); q

let (normal_in @ total) (i : fit) (k : week) : {q : int | right i Normal k q} =
  ghost_ (sizes i);
  let q = normal_of i.rain i.first_rain i.cells (19 + k) (i.year - i.first_rain) in ghost_ (right_def i Normal k q); q

let (vci_in @ total) (i : fit) (k : window) : {q : int | right i Vci k q} =
  ghost_ (sizes i; view_of_def i k);
  let r : view = { first = i.first_green; season = i.year - i.first_green; window = 19 + k;
    cloudy_years = i.cloudy_years; least = i.least; clear = i.clear } in
  let q = vci_of r i.ndvi i.ndwi i.crop in ghost_ (right_def i Vci k q); q

let (mai_in @ total) (i : fit) (k : window) : {q : int | right i Mai k q} =
  ghost_ (sizes i);
  let q = mai_of i.et i.pet i.year (i.year - i.first_water) (19 + k) i.crop in ghost_ (right_def i Mai k q); q

let (side_in @ total) (i : fit) (k : window) : {v : verdict | v === verdict_in i k} =
  ghost_ (sizes i; verdict_in_def i k; good_def i; good_rest_def i;
          bound i.g_low 0 1_000_000_000 22 k; bound i.g_high 0 1_000_000_000 22 k);
  verdict_of i.rain i.first_rain i.cells (19 + k) (i.year - i.first_rain) (get i.g_low k) (get i.g_high k)

type result = Refused | Season of Drought_spec.season

let[@def] is_result (i : input) (r : result) =
  match r with
  | Refused -> not (good i)
  | Season s -> good i && is_season i s

(* Total: every input gets one of the two. *)
let (season_of @ total) (i : input) : {r : result | is_result i r} =
  if is_good i then begin
    let g : fit = i in
    ghost_ (sizes g);
    let rain = weeks_of g Rain (fun k -> rain_in g k) in
    let normal = weeks_of g Normal (fun k -> normal_in g k) in
    let vci = windows_of g Vci (fun k -> vci_in g k) in
    let mai = windows_of g Mai (fun k -> mai_in g k) in
    let spi = windows_of g Spi (fun k -> let q = spi_of (side_in g k) in ghost_ (right_def g Spi k q); q) in
    let s : Drought_spec.season = { onset = i.onset; rain; normal; spi; vci; mai; sown = i.sown; usual = i.usual } in
    let r = Season s in
    ghost_ (is_season_def i s; is_result_def i r); r
  end else begin ghost_ (is_result_def i Refused); Refused end
