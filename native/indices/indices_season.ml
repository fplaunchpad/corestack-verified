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

(* {1 What the season has}  Week w is standard week 19 + w, and window w starts in it. *)

let[@def] view_of (i : input) (w : int) =
  { first = i.first_green; season = i.year - i.first_green; window = 19 + w; cloudy_years = i.cloudy_years;
    least = i.least; clear = i.clear }

let[@def] rec are_rain (i : input) (l : int list) (w : int) =
  match l with
  | [] -> w = 25
  | q :: rest -> w < 25 && is_rain i.rain i.first_rain i.cells (19 + w) (i.year - i.first_rain) q && are_rain i rest (w + 1)

let[@def] rec are_normal (i : input) (l : int list) (w : int) =
  match l with
  | [] -> w = 25
  | q :: rest -> w < 25 && is_normal i.rain i.first_rain i.cells (19 + w) (i.year - i.first_rain) q && are_normal i rest (w + 1)

(* 1 for a VCI that is not sure, see [Indices_green.is_answer]. *)
let[@def] rec are_vci (i : input) (l : int list) (open_ : int list) (w : int) =
  match l with
  | [] -> w = 22 && (match open_ with [] -> true | _ :: _ -> false)
  | q :: rest -> (match open_ with
    | [] -> false
    | o :: others -> w < 22 && is_answer (view_of i w) i.ndvi i.ndwi i.crop { vci = q; sure = (o = 0) } && are_vci i rest others (w + 1))

let[@def] rec are_mai (i : input) (l : int list) (w : int) =
  match l with
  | [] -> w = 22
  | q :: rest -> w < 22 && is_mai i.et i.pet i.year (i.year - i.first_water) (19 + w) i.crop q && are_mai i rest (w + 1)

let[@def] verdict_in (i : input) (w : int) =
  verdict i.rain i.first_rain i.cells (19 + w) (i.year - i.first_rain) (item i.g_low w) (item i.g_high w)

let[@def] rec are_spi (i : input) (l : int list) (w : int) =
  match l with
  | [] -> w = 22
  | q :: rest -> w < 22 && q = as_spi (verdict_in i w) && are_spi i rest (w + 1)

(* 1 for a window whose SPI the bounds do not decide. *)
let[@def] rec are_open (i : input) (l : int list) (w : int) =
  match l with
  | [] -> w = 22
  | q :: rest -> w < 22 && q = (match verdict_in i w with Open -> 1 | Low | Not_low | Missing -> 0) && are_open i rest (w + 1)

(* The array has the list from place [w] on. *)
let[@def] rec listed (a : int iarray) (l : int list) (w : int) =
  match l with
  | [] -> w = Iarray.length a
  | q :: rest -> w < Iarray.length a && item a w = q && listed a rest (w + 1)

type lists = { rains : int list; normals : int list; vcis : int list; vci_open : int list; mais : int list; spis : int list; spi_open : int list }

let[@def] are_indices (i : input) (l : lists) =
  are_rain i l.rains 0 && are_normal i l.normals 0 && are_vci i l.vcis l.vci_open 0 && are_mai i l.mais 0
  && are_spi i l.spis 0 && are_open i l.spi_open 0

let[@def] is_season (i : input) (l : lists) (s : Drought_spec.season) =
  s.onset = i.onset && s.sown = i.sown && s.usual = i.usual
  && listed s.rain l.rains 0 && listed s.normal l.normals 0 && listed s.vci l.vcis 0 && listed s.mai l.mais 0
  && listed s.spi l.spis 0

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

type week = {w : int | 0 <= w && w <= 25}
type window = {w : int | 0 <= w && w <= 22}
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

let rec (rains_of @ total) (i : fit) (w : week) : {l : int list | are_rain i l w} =
  if w = 25 then begin let l : int list = [] in ghost_ (are_rain_def i l w); l end
  else begin
    ghost_ (sizes i);
    let q = rain_of i.rain i.first_rain i.cells (19 + w) (i.year - i.first_rain) in
    let rest = rains_of i (w + 1) in
    let l = q :: rest in ghost_ (are_rain_def i l w); l
  end
[@@decreases let w : int = w in 25 - w]

let rec (normals_of @ total) (i : fit) (w : week) : {l : int list | are_normal i l w} =
  if w = 25 then begin let l : int list = [] in ghost_ (are_normal_def i l w); l end
  else begin
    ghost_ (sizes i);
    let q = normal_of i.rain i.first_rain i.cells (19 + w) (i.year - i.first_rain) in
    let rest = normals_of i (w + 1) in
    let l = q :: rest in ghost_ (are_normal_def i l w); l
  end
[@@decreases let w : int = w in 25 - w]

let rec (mais_of @ total) (i : fit) (w : window) : {l : int list | are_mai i l w} =
  if w = 22 then begin let l : int list = [] in ghost_ (are_mai_def i l w); l end
  else begin
    ghost_ (sizes i);
    let q = mai_of i.et i.pet i.year (i.year - i.first_water) (19 + w) i.crop in
    let rest = mais_of i (w + 1) in
    let l = q :: rest in ghost_ (are_mai_def i l w); l
  end
[@@decreases let w : int = w in 22 - w]

type two = { first : int list; second : int list }

let rec (vcis_of @ total) (i : fit) (w : window) : {t : two | are_vci i t.first t.second w} =
  if w = 22 then begin
    let l : int list = [] in ghost_ (are_vci_def i l l w); { first = l; second = l }
  end else begin
    ghost_ (sizes i; view_of_def i w);
    let r : view = { first = i.first_green; season = i.year - i.first_green; window = 19 + w;
      cloudy_years = i.cloudy_years; least = i.least; clear = i.clear } in
    let a = vci_of r i.ndvi i.ndwi i.crop in
    let o = if a.sure then 0 else 1 in
    let rest = vcis_of i (w + 1) in
    let l = a.vci :: rest.first in
    let m = o :: rest.second in
    ghost_ (are_vci_def i l m w);
    { first = l; second = m }
  end
[@@decreases let w : int = w in 22 - w]

let rec (spis_of @ total) (i : fit) (w : window) : {t : two | are_spi i t.first w && are_open i t.second w} =
  if w = 22 then begin
    let l : int list = [] in ghost_ (are_spi_def i l w; are_open_def i l w); { first = l; second = l }
  end else begin
    ghost_ (sizes i; verdict_in_def i w; good_def i; good_rest_def i;
            bound i.g_low 0 1_000_000_000 22 w; bound i.g_high 0 1_000_000_000 22 w);
    let v = verdict_of i.rain i.first_rain i.cells (19 + w) (i.year - i.first_rain) (get i.g_low w) (get i.g_high w) in
    let q = spi_of v in
    let o = match v with Open -> 1 | Low | Not_low | Missing -> 0 in
    let rest = spis_of i (w + 1) in
    let l = q :: rest.first in
    let m = o :: rest.second in
    ghost_ (are_spi_def i l w; are_open_def i m w);
    { first = l; second = m }
  end
[@@decreases let w : int = w in 22 - w]

(* The numbers of a list as an array. The copy is checked when the program runs. *)
let rec (same @ total) (a : int iarray) (l : int list) (w : {w : int | 0 <= w}) : {b : bool | b = listed a l w} =
  ghost_ (listed_def a l w);
  match l with
  | [] -> w = Iarray.length a
  | q :: rest -> w < Iarray.length a && get a w = q && same a rest (w + 1)

type result = Refused | Copy_failed | Season of lists * Drought_spec.season

let[@def] is_result (i : input) (r : result) =
  match r with
  | Refused -> not (good i)
  | Copy_failed -> good i
  | Season (l, s) -> good i && are_indices i l && is_season i l s

let season_of (i : input) : {r : result | is_result i r} =
  if is_good i then begin
    let g : fit = i in
    ghost_ (sizes g);
    let rains = rains_of g 0 in
    let normals = normals_of g 0 in
    let v = vcis_of g 0 in
    let mais = mais_of g 0 in
    let p = spis_of g 0 in
    let l : lists = { rains; normals; vcis = v.first; vci_open = v.second; mais; spis = p.first; spi_open = p.second } in
    let rain = Iarray.of_list rains in let normal = Iarray.of_list normals in
    let vci = Iarray.of_list v.first in let mai = Iarray.of_list mais in let spi = Iarray.of_list p.first in
    if same rain rains 0 && same normal normals 0 && same vci v.first 0 && same mai mais 0 && same spi p.first 0 then begin
      let s : Drought_spec.season = { onset = i.onset; rain; normal; spi; vci; mai; sown = i.sown; usual = i.usual } in
      let r = Season (l, s) in
      ghost_ (are_indices_def i l; is_season_def i l s; is_result_def i r); r
    end else begin ghost_ (is_result_def i Copy_failed); Copy_failed end
  end else begin ghost_ (is_result_def i Refused); Refused end
