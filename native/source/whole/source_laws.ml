(* The sums of [Source_spec] over all pixels are those of the finished stages over the pixels of
   the window, and then what the stages say is true of the files. *)
open Stages
open Parts
open Shared_whole
open Source_spec

(* The bin of a slope begins at the slope or below, and the next bin above the slope. *)
let rec (bin_is @ total) (b : {b : bins | Iarray.length b.starts <= 9_001}) (slope : int)
    (k : {k : int | 0 <= k && k < Iarray.length b.starts && Join_spec.cell b.starts k <= slope}) :
    {u : unit | let n = bin_from b slope k in k <= n && n < Iarray.length b.starts && Join_spec.cell b.starts n <= slope
      && (n = Iarray.length b.starts - 1 || slope < Join_spec.cell b.starts (n + 1))} =
  bin_from_def b slope k;
  if k < Iarray.length b.starts - 1 && Join_spec.cell b.starts (k + 1) <= slope then bin_is b slope (k + 1) else ()
[@@decreases let k : int = k in Iarray.length b.starts - k]

type place = {n : int | -2_000_000_000_000 <= n && n <= 2_000_000_000_000}

(* {1 Nothing beyond the window} *)

let[@def] fits (s : scene) (w : Outline_answer.window) = Outline_answer.window_right s.grid s.region w

let rec (nothing @ total) (a : int) : {u : unit | Arith.times 0 a = 0} = Arith.times_def 0 a; if 0 < a then nothing
    (a - 1) else ()
[@@decreases let a : int = a in if 0 < a then a else 0]
let rec (once @ total) (a : int) : {u : unit | Arith.times 1 a = (if 0 < a then a else 0)} =
  Arith.times_def 1 a; if 0 < a then once (a - 1) else ()
[@@decreases let a : int = a in if 0 < a then a else 0]

(* The sum over all pixels is that over any rows and columns with every pixel of the outline. *)
let (total_window @ total) (m : Land_spec.measure) (s : scene) (cm2 : (int -> int) @ total) (j : int) (row : Shared_sums.far)
    (n : {n : Shared_sums.long | row + n <= 1_000_000_000_000}) (col : Shared_sums.far)
    (width : {n : Shared_sums.long | col + n <= 1_000_000_000_000})
    (outside : ((r : int) -> (c : {c : int | Shared_sums.out row n col width r c}) ->
      {u : unit | Outline_spec.belongs s.grid s.region r c = false}) @ total) :
    {u : unit | let at = share m s j in total m s cm2 j = Shared_sums.over times at cm2 row n col width} =
  let at = share m s j in
  let (none @ total) (r : int) (c : {c : int | Shared_sums.out row n col width r c}) :
      {u : unit | Shared_sums.value times at cm2 { r; c } = 0} =
    outside r c; Shared_sums.value_def times at cm2 { r; c }; times_def (at { r; c }) (cm2 r); nothing (cm2 r);
    share_def m s j { r; c }; code_def s j r c; Land_spec.counts_def (code s j r c);
    match cover_of s.covers j with
    | Some t -> Zone.meaning_def (Outline_spec.belongs s.grid s.region r c) (Outline_map.value_at t.raster r c)
    | None -> () in
  total_def m s cm2 j; Shared_sums.window times at cm2 row n col width none

(* {1 The arrays of the program hold the pixels}  Used in the proofs only. *)

type quantity = Soil | Gradient

let[@def] wanted (q : quantity) (s : scene) (r : int) (c : int) =
  match q with Soil -> under s.soil s.grid r c | Gradient -> gradient s.bins (under s.slope s.grid r c)

(* The first [n] cells of row [i] of [a] are those of row [r] from column [col] on. *)
let[@def] rec cells_held (q : quantity) (s : scene) (a : Land_spec.layer) (i : int) (r : int) (col : int) (n : int) =
  if 0 < n then Land_spec.under a i (n - 1) = wanted q s r (col + (n - 1)) && cells_held q s a i r col (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] rec layer_held (q : quantity) (s : scene) (a : Land_spec.layer) (row : int) (n : int) (col : int) (width : int) =
  if 0 < n then cells_held q s a (n - 1) (row + (n - 1)) col width && layer_held q s a row (n - 1) col width else true
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] rec ground_held (at : (int -> int) @ total) (a : Zone.areas) (row : int) (n : int) =
  if 0 < n then Zone.area_at a (n - 1) = at (row + (n - 1)) && ground_held at a row (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The map of a year. *)
let[@def] map_held (s : scene) (w : Outline_answer.window) (t : cover) (z : Zone.rows) =
  Iarray.length z = w.height && Outline_map.map_right s.grid s.region t.raster z w.row w.col w.width 0

(* The maps from place [j] on are those of the years in the list. *)
let[@def] rec maps_held (s : scene) (w : Outline_answer.window) (l : cover list) (maps : Pixel_spec.maps) (j : int) =
  match l with
  | [] -> j = Iarray.length maps
  | t :: rest -> (match Outline_map.item maps j with Some z -> map_held s w t z | None -> false)
    && maps_held s w rest maps (j + 1)

let[@def] pixels_held (s : scene) (w : Outline_answer.window) (x : Land_spec.pixels) =
  fits s w && maps_held s w s.covers x.maps 0
  && layer_held Soil s x.soil w.row w.height w.col w.width && layer_held Gradient s x.gradient w.row w.height w.col w.width

let rec (cell_at @ total) (q : quantity) (s : scene) (a : Land_spec.layer) (i : int) (r : int) (col : int)
    (n : {n : int | cells_held q s a i r col n}) (c : {c : int | 0 <= c && c < n}) :
    {u : unit | Land_spec.under a i c = wanted q s r (col + c)} =
  cells_held_def q s a i r col n; if c = n - 1 then () else cell_at q s a i r col (n - 1) c
[@@decreases let n : int = n in if 0 < n then n else 0]

let rec (row_at @ total) (q : quantity) (s : scene) (a : Land_spec.layer) (row : int) (n : {n : int | n <= 40_000})
    (col : int) (width : {w : int | layer_held q s a row n col w}) (i : {i : int | 0 <= i && i < n}) :
    {u : unit | cells_held q s a i (row + i) col width} =
  layer_held_def q s a row n col width; if i = n - 1 then () else row_at q s a row (n - 1) col width i
[@@decreases let n : int = n in if 0 < n then n else 0]

let rec (area_at @ total) (at : (int -> int) @ total) (a : Zone.areas) (row : int) (n : {n : int | ground_held at a row n})
  (i : {i : int | 0 <= i && i < n}) :
    {u : unit | Zone.area_at a i = at (row + i)} =
  ground_held_def at a row n; if i = n - 1 then () else area_at at a row (n - 1) i
[@@decreases let n : int = n in if 0 < n then n else 0]

let rec (map_at @ total) (s : scene) (w : Outline_answer.window) (l : cover list) (maps : Pixel_spec.maps)
    (from : {f : int | 0 <= f && f <= 1_000_000 && maps_held s w l maps f}) (j : {j : int | 0 <= j && j <= 1_000_000 - from}) :
    {u : unit | (match cover_of l j with
      | Some t -> (match Outline_map.item maps (from + j) with Some z -> map_held s w t z | None -> false)
      | None -> Iarray.length maps <= from + j)} =
  maps_held_def s w l maps from; cover_of_def l j;
  match l with
  | [] -> ()
  | t :: rest ->
    Outline_map.item_def maps from;
    if j = 0 then () else map_at s w rest maps (from + 1) (j - 1)

(* {1 The sums of the stages} *)

let rec (row_same @ total) (m : Land_spec.measure) (s : scene) (cm2 : (int -> int) @ total)
    (w : {w : Outline_answer.window | fits s w}) (x : Land_spec.pixels)
    (j : int) (t : {t : cover | cover_of s.covers j === Some t}) (a : Zone.row)
    (i : {i : int | 0 <= i && i < w.height && Iarray.length a = w.width
      && Outline_map.cells_right s.grid s.region t.raster a (w.row + i) w.col 0
      && cells_held Soil s x.soil i (w.row + i) w.col w.width && cells_held Gradient s x.gradient i (w.row + i) w.col w.width
      && Zone.area_at x.ground i = cm2 (w.row + i)})
    (n : {n : int | 0 <= n && n <= w.width}) :
    {u : unit | Land_spec.row_sum m x a i (Zone.area_at x.ground i) n
      = (let at = share m s j in Shared_sums.along times at cm2 (w.row + i) w.col n)} =
  let r = w.row + i in let at = share m s j in
  Land_spec.row_sum_def m x a i (Zone.area_at x.ground i) n; Shared_sums.along_def times at cm2 r w.col n;
  fits_def s w; Outline_answer.window_right_def s.grid s.region w;
  if n = 0 then () else begin
    let c = n - 1 in let p : Shared_sums.place = { r; c = w.col + c } in
    Shared_sums.value_def times at cm2 p; share_def m s j p; times_def (at p) (cm2 r); nothing (cm2 r);
    row_same m s cm2 w x j t a i c;
    Outline_map.cell_is s.grid s.region t.raster a r w.col 0 c; code_def s j r (w.col + c);
    cell_at Soil s x.soil i r w.col w.width c; cell_at Gradient s x.gradient i r w.col w.width c;
    wanted_def Soil s r (w.col + c); wanted_def Gradient s r (w.col + c);
    Land_spec.land_at_def x a i c; land_at_def s j r (w.col + c)
  end
[@@decreases let n : int = n in n]

let rec (rows_same @ total) (m : Land_spec.measure) (s : scene) (cm2 : (int -> int) @ total) (w : Outline_answer.window)
  (x : {x : Land_spec.pixels | pixels_held s w x && ground_held cm2 x.ground w.row w.height})
    (j : int) (t : {t : cover | cover_of s.covers j === Some t}) (z : {z : Zone.rows | map_held s w t z})
    (n : {n : int | 0 <= n && n <= w.height}) :
    {u : unit | Land_spec.rows_sum m x z n 
      = (let at = share m s j in Shared_sums.over times at cm2 w.row n w.col w.width)} =
  let at = share m s j in Land_spec.rows_sum_def m x z n; Shared_sums.over_def times at cm2 w.row n w.col w.width;
  map_held_def s w t z;
  pixels_held_def s w x; fits_def s w; Outline_answer.window_right_def s.grid s.region w;
  if n = 0 then () else begin
    let i = n - 1 in
    rows_same m s cm2 w x j t z i; Land_spec.in_row_def m x z i;
    Outline_map.row_is s.grid s.region t.raster z w.row w.col w.width 0 i; Outline_map.item_def z i;
    area_at cm2 x.ground w.row w.height i;
    row_at Soil s x.soil w.row w.height w.col w.width i; row_at Gradient s x.gradient w.row w.height w.col w.width i;
    let a : Zone.row = Iarray.Refined.get z i in row_same m s cm2 w x j t a i (Iarray.length a)
  end
[@@decreases let n : int = n in n]

type year = {j : int | 0 <= j && j < 1_000_000}

let (sum_same @ total) (m : Land_spec.measure) (s : scene) (cm2 : (int -> int) @ total) (w : Outline_answer.window)
  (x : {x : Land_spec.pixels | pixels_held s w x && ground_held cm2 x.ground w.row w.height})
    (j : {j : year | j < Iarray.length x.maps}) : {u : unit | Land_spec.sum m x j = total m s cm2 j} =
  pixels_held_def s w x; fits_def s w; Outline_answer.window_right_def s.grid s.region w; Land_spec.sum_def m x j;
  let (outside @ total) (r : int) (c : {c : int | Shared_sums.out w.row w.height w.col w.width r c}) :
      {u : unit | Outline_spec.belongs s.grid s.region r c = false} =
    Shared_sums.out_def w.row w.height w.col w.width r c; Outline_window.exact s.grid s.region w r c;
    Outline_answer.has_def w r c in
  total_window m s cm2 j w.row w.height w.col w.width outside; map_at s w s.covers x.maps 0 j;
    Outline_map.item_def x.maps j;
  let z : Zone.rows = Iarray.Refined.get x.maps j in
  match cover_of s.covers j with
  | Some t -> map_held_def s w t z; rows_same m s cm2 w x j t z (Iarray.length z)
  | None -> ()

(* {1 Areas} *)

(* No pixel of a map has code 0. *)
let rec (no_zero_part @ total) (s : scene) (t : cover) (a : Zone.row) (r : int) (col : {c : int | -999_999_999_999 <= c
  && c <= 999_999_999_999})
    (p : int) (n : {n : int | 0 <= n && n <= Iarray.length a && Outline_map.cells_right s.grid s.region t.raster a r col 0}) :
    {u : unit | Zone.part a p 0 n = 0} =
  Zone.part_def a p 0 n;
  if n = 0 then () else begin
    no_zero_part s t a r col p (n - 1); Outline_map.cell_is s.grid s.region t.raster a r col 0 (n - 1);
    Zone.meaning_def (Outline_spec.belongs s.grid s.region r (col + (n - 1))) (Outline_map.value_at t.raster r (col + (n - 1)))
  end
[@@decreases let n : int = n in n]

let rec (no_zero @ total) (s : scene) (w : {w : Outline_answer.window | fits s w}) (t : cover)
  (z : {z : Zone.rows | map_held s w t z})
    (ground : Zone.areas) (n : {n : int | 0 <= n && n <= Iarray.length z}) : {u : unit | Zone.area z ground 0 n = 0} =
  Zone.area_def z ground 0 n; map_held_def s w t z; fits_def s w; Outline_answer.window_right_def s.grid s.region w;
  if n = 0 then () else begin
    let i = n - 1 in
    no_zero s w t z ground i; Zone.in_row_def z ground 0 i;
    Outline_map.row_is s.grid s.region t.raster z w.row w.col w.width 0 i; Outline_map.item_def z i;
    let a : Zone.row = Iarray.Refined.get z i in no_zero_part s t a (w.row + i) w.col (Zone.area_at ground i) (Iarray.length a)
  end
[@@decreases let n : int = n in n]

type held = { scene : scene; window : Outline_answer.window; pixels : Land_spec.pixels }
let[@def] is_held (h : held) = pixels_held h.scene h.window h.pixels
type is_held = {h : held | is_held h}
let[@def] weighed (cm2 : (int -> int) @ total) (h : held) = ground_held cm2 h.pixels.ground h.window.row h.window.height

let (class_same @ total) (cm2 : (int -> int) @ total) (h : {h : is_held | weighed cm2 h})
    (j : {j : year | j < Iarray.length h.pixels.maps}) (g : Land_laws.class_) :
    {u : unit | Pixel_spec.land_of h.pixels.maps h.pixels.ground j (Land_laws.code_of g) = class_ h.scene cm2 j g} =
  is_held_def h; weighed_def cm2 h; class__def h.scene cm2 j g; Land_laws.class_sum h.pixels j g;
    sum_same (Land_spec.Class g) h.scene cm2 h.window h.pixels j

let (inside_same @ total) (cm2 : (int -> int) @ total) (h : {h : is_held | weighed cm2 h})
    (j : {j : year | j < Iarray.length h.pixels.maps}) :
    {u : unit | Pixel_spec.land_of h.pixels.maps h.pixels.ground j 0 = 0
      && Pixel_spec.inside h.pixels.maps h.pixels.ground j = total Land_spec.Land h.scene cm2 j + class_ h.scene cm2 j 0} =
  let s = h.scene in let w = h.window in let x = h.pixels in
  is_held_def h; weighed_def cm2 h; pixels_held_def s w x; map_at s w s.covers x.maps 0 j; Outline_map.item_def x.maps j;
  let z : Zone.rows = Iarray.Refined.get x.maps j in
  (match cover_of s.covers j with Some t -> no_zero s w t z x.ground (Iarray.length z) | None -> ());
  Pixel_spec.land_of_def x.maps x.ground j 0;
  Land_laws.land_sum x j; class_same cm2 h j 0; Land_laws.code_of_def 0; sum_same Land_spec.Land s cm2 w x j

(* The array of class areas adds up to the land with data, and with class 14 to all land. *)
let (land_held @ total) (cm2 : (int -> int) @ total) (h : {h : is_held | weighed cm2 h}) (areas : int iarray)
    (j : {j : year | j < Iarray.length h.pixels.maps
    && Pixel_laws.years_hold areas h.pixels.maps h.pixels.ground 0 (Iarray.length h.pixels.maps)}) :
    {u : unit | Season_spec.up_to areas j 13 = total Land_spec.Land h.scene cm2 j
        && Season_spec.up_to areas j 14 = zone_of h.scene cm2 j} =
  let maps = h.pixels.maps in let ground = h.pixels.ground in
  Pixel_laws.year_of_hold areas maps ground 0 (Iarray.length maps) j; Pixel_laws.year_holds_def areas maps ground j;
  Pixel_laws.class_of_hold areas maps ground j 14 14; Season_spec.up_to_def areas j 14; zone_of_def h.scene cm2 j;
  inside_same cm2 h j; class_same cm2 h j 0; Land_laws.code_of_def 0

(* {1 Crops and drought} *)

let (year_same @ total) (cm2 : (int -> int) @ total) (h : {h : is_held | weighed cm2 h})
    (j : {j : year | j < Iarray.length h.pixels.maps}) (y : Crops_spec.year) :
    {u : unit | Pixel_spec.is_year y h.pixels.maps h.pixels.ground j = is_year y h.scene cm2 j} =
  Pixel_spec.is_year_def y h.pixels.maps h.pixels.ground j; is_year_def y h.scene cm2 j; inside_same cm2 h j;
  class_same cm2 h j 0; class_same cm2 h j 8; class_same cm2 h j 9; class_same cm2 h j 10; class_same cm2 h j 11;
  Land_laws.code_of_def 0; Land_laws.code_of_def 8; Land_laws.code_of_def 9; Land_laws.code_of_def 10; Land_laws.code_of_def 11

let rec (years_same @ total) (cm2 : (int -> int) @ total) (h : {h : is_held | weighed cm2 h}) (ys : Crops_spec.good list)
    (j : year) (m : {m : year | m =
  Iarray.length h.pixels.maps}) :
    {u : unit | Pixel_spec.are_years ys h.pixels.maps h.pixels.ground j m = are_years ys h.scene cm2 j m} =
  Pixel_spec.are_years_def ys h.pixels.maps h.pixels.ground j m; are_years_def ys h.scene cm2 j m;
  match ys with [] -> () | y :: rest -> if j < m then begin year_same cm2 h j y; (if j + 1 < 1_000_000 then
    years_same cm2 h rest (j + 1) m else ()) end else ()

(* A pixel of the arrays has the code of its place in each year, also in a year without a map. *)
let (code_same @ total) (h : is_held) (k : {k : year | k < 1_000}) (i : {i : int | 0 <= i && i < h.window.height}) (c : int) :
    {u : unit | Iarray.length (Pixel_spec.line h.pixels.maps k i) = (if k < Iarray.length h.pixels.maps then h.window.width else 0)
      && (c < 0 || h.window.width <= c || Pixel_spec.code_at h.pixels.maps k i c = code h.scene k (h.window.row + i) (h.window.col + c))} =
  let s = h.scene in let w = h.window in let x = h.pixels in let r = w.row + i in
  is_held_def h; pixels_held_def s w x; fits_def s w; Outline_answer.window_right_def s.grid s.region w;
  Pixel_spec.code_at_def x.maps k i c; Pixel_spec.line_def x.maps k i; Pixel_spec.no_row_is c; code_def s k r (w.col + c);
  map_at s w s.covers x.maps 0 k; Outline_map.item_def x.maps k;
  match cover_of s.covers k with
  | None -> ()
  | Some t ->
    let z : Zone.rows = Iarray.Refined.get x.maps k in
    map_held_def s w t z; Outline_map.row_is s.grid s.region t.raster z w.row w.col w.width 0 i; Outline_map.item_def z i;
    let a : Zone.row = Iarray.Refined.get z i in
    if 0 <= c && c < w.width then Outline_map.cell_is s.grid s.region t.raster a r w.col 0 c else ()

let rec (data_same @ total) (h : is_held) (i : {i : int | 0 <= i && i < h.window.height}) (c : {c : int | 0 <= c && c < h.window.width})
    (n : {n : int | 0 <= n && n <= 8}) :
    {u : unit | Pixel_spec.data_before h.pixels.maps n i c = data_before h.scene n (h.window.row + i) (h.window.col + c)} =
  Pixel_spec.data_before_def h.pixels.maps n i c; data_before_def h.scene n (h.window.row + i) (h.window.col + c);
  if n = 0 then () else begin code_same h (n - 1) i c; data_same h i c (n - 1) end
[@@decreases let n : int = n in n]

let[@def] of_year (q : Pixel_spec.part) = match q with Common -> true | Sown k -> 0 <= k && k < 1_000
type part = {q : Pixel_spec.part | of_year q}

let (in_part_same @ total) (h : is_held) (j : {j : year | j < 1_000}) (q : part) (i : {i : int | 0 <= i && i < h.window.height})
    (c : {c : int | 0 <= c && c < h.window.width}) :
    {u : unit | Pixel_spec.in_part h.pixels.maps j q i c = in_part h.scene j q (h.window.row + i) (h.window.col + c)} =
  let r = h.window.row + i in let k = h.window.col + c in
  Pixel_spec.in_part_def h.pixels.maps j q i c; in_part_def h.scene j q r k; Pixel_spec.is_common_def h.pixels.maps j i c;
  is_common_def h.scene j r k; data_same h i c 8; code_same h j i c; of_year_def q;
  match q with Common -> () | Sown y -> code_same h y i c

let rec (part_row @ total) (cm2 : (int -> int) @ total) (h : is_held) (j : {j : year | j < 1_000}) (q : part)
    (i : {i : int | 0 <= i && i < h.window.height && 0 <= cm2 (h.window.row + i)}) (n : {n : int | 0 <= n && n <= h.window.width && n <= 40_000}) :
    {u : unit | Pixel_spec.row_part h.pixels.maps j q i (cm2 (h.window.row + i)) n
      = (let at = part_share q h.scene j in Shared_sums.along times at cm2 (h.window.row + i) h.window.col n)} =
  let r = h.window.row + i in let at = part_share q h.scene j in
  Pixel_spec.row_part_def h.pixels.maps j q i (cm2 r) n; Shared_sums.along_def times at cm2 r h.window.col n;
  if n = 0 then () else begin
    let p : Shared_sums.place = { r; c = h.window.col + (n - 1) } in
    Shared_sums.value_def times at cm2 p; part_share_def q h.scene j p; times_def (at p) (cm2 r); nothing (cm2 r); once (cm2 r);
    in_part_same h j q i (n - 1); part_row cm2 h j q i (n - 1)
  end
[@@decreases let n : int = n in n]

let rec (part_rows @ total) (cm2 : (int -> int) @ total) (h : {h : is_held | weighed cm2 h})
    (j : {j : year | j < 1_000 && j < Iarray.length h.pixels.maps}) (q : part) (n : {n : int | 0 <= n && n <= h.window.height && n <= 40_000}) :
    {u : unit | Pixel_spec.rows_part h.pixels.maps h.pixels.ground j q n
      = (let at = part_share q h.scene j in Shared_sums.over times at cm2 h.window.row n h.window.col h.window.width)} =
  let at = part_share q h.scene j in
  Pixel_spec.rows_part_def h.pixels.maps h.pixels.ground j q n; Shared_sums.over_def times at cm2 h.window.row n h.window.col h.window.width;
  weighed_def cm2 h; is_held_def h; pixels_held_def h.scene h.window h.pixels; fits_def h.scene h.window;
  Outline_answer.window_right_def h.scene.grid h.scene.region h.window;
  if n = 0 then () else begin
    let i = n - 1 in
    part_rows cm2 h j q i; code_same h j i 0; area_at cm2 h.pixels.ground h.window.row h.window.height i; Zone.area_at_range h.pixels.ground i;
    part_row cm2 h j q i h.window.width
  end
[@@decreases let n : int = n in n]

(* The area of a part of the common land over all pixels of the plane is the one that the arrays give. *)
let (part_same @ total) (cm2 : (int -> int) @ total) (h : {h : is_held | weighed cm2 h})
    (j : {j : year | j < 1_000 && j < Iarray.length h.pixels.maps}) (q : part) :
    {u : unit | Pixel_spec.part_area h.pixels.maps h.pixels.ground j q = part_area h.scene cm2 j q} =
  let s = h.scene in let w = h.window in let x = h.pixels in let at = part_share q s j in
  is_held_def h; pixels_held_def s w x; fits_def s w; Outline_answer.window_right_def s.grid s.region w;
  Pixel_spec.part_area_def x.maps x.ground j q; part_area_def s cm2 j q; Pixel_spec.height_def x.maps j;
  map_at s w s.covers x.maps 0 j; Outline_map.item_def x.maps j;
  let z : Zone.rows = Iarray.Refined.get x.maps j in
  (match cover_of s.covers j with Some t -> map_held_def s w t z | None -> ());
  let (none @ total) (r : int) (c : {c : int | Shared_sums.out w.row w.height w.col w.width r c}) :
      {u : unit | Shared_sums.value times at cm2 { r; c } = 0} =
    Shared_sums.out_def w.row w.height w.col w.width r c; Outline_window.exact s.grid s.region w r c; Outline_answer.has_def w r c;
    Shared_sums.value_def times at cm2 { r; c }; times_def (at { r; c }) (cm2 r); nothing (cm2 r); part_share_def q s j { r; c };
    in_part_def s j q r c; is_common_def s j r c; code_def s j r c; Pixel_spec.has_data_def (code s j r c);
    match cover_of s.covers j with
    | Some t -> Zone.meaning_def (Outline_spec.belongs s.grid s.region r c) (Outline_map.value_at t.raster r c)
    | None -> () in
  Shared_sums.window times at cm2 w.row w.height w.col w.width none; part_rows cm2 h j q w.height

let rec (years_sown @ total) (cm2 : (int -> int) @ total) (h : {h : is_held | weighed cm2 h})
    (j : {j : year | j < 1_000 && j < Iarray.length h.pixels.maps}) (n : {n : int | 0 <= n && n <= 8}) :
    {u : unit | Pixel_spec.sown_years h.pixels.maps h.pixels.ground j n = sown_years h.scene cm2 j n} =
  Pixel_spec.sown_years_def h.pixels.maps h.pixels.ground j n; sown_years_def h.scene cm2 j n;
  if n = 0 then () else begin let q : Pixel_spec.part = Sown (n - 1) in of_year_def q; part_same cm2 h j q; years_sown cm2 h j (n - 1) end
[@@decreases let n : int = n in n]

let (land_same @ total) (cm2 : (int -> int) @ total) (h : {h : is_held | weighed cm2 h})
    (j : {j : year | j < 1_000 && j < Iarray.length h.pixels.maps}) (a : Pixel_spec.compared) :
    {u : unit | Pixel_spec.sown_area h.pixels.maps h.pixels.ground j = sown_area h.scene cm2 j
      && Pixel_spec.usual_area h.pixels.maps h.pixels.ground j = usual_area h.scene cm2 j
      && Pixel_spec.is_compared a h.pixels.maps h.pixels.ground j = is_compared a h.scene cm2 j} =
  let maps = h.pixels.maps in let ground = h.pixels.ground in
  Pixel_spec.sown_area_def maps ground j; sown_area_def h.scene cm2 j; Pixel_spec.usual_area_def maps ground j; usual_area_def h.scene cm2 j;
  Pixel_spec.is_compared_def a maps ground j; is_compared_def a h.scene cm2 j; zone_of_def h.scene cm2 j; inside_same cm2 h j;
  let c : Pixel_spec.part = Common in let q : Pixel_spec.part = Sown j in of_year_def c; of_year_def q;
  part_same cm2 h j c; part_same cm2 h j q; years_sown cm2 h j 8

let rec (compared_same @ total) (cm2 : (int -> int) @ total) (h : {h : is_held | weighed cm2 h}) (l : Pixel_spec.compared list)
    (j : year) (m : {m : year | m <= 1_000 && m = Iarray.length h.pixels.maps
      && Pixel_spec.are_compared l h.pixels.maps h.pixels.ground j m}) : {u : unit | are_compared l h.scene cm2 j m} =
  Pixel_spec.are_compared_def l h.pixels.maps h.pixels.ground j m; are_compared_def l h.scene cm2 j m;
  match l with [] -> () | a :: rest -> land_same cm2 h j a; if j + 1 < 1_000_000 then compared_same cm2 h rest (j + 1) m else ()

let rec (droughts_same @ total) (cm2 : (int -> int) @ total)
    (h : {h : is_held | weighed cm2 h && 8 <= Iarray.length h.pixels.maps}) (x : Season_spec.weather)
  (ds : Season_join.drought list)
    (j : year) (m : {m : year | m <= 1_000 && m = Iarray.length h.pixels.maps
      && Pixel_kernel.are_droughts ds x h.pixels.maps h.pixels.ground j m}) :
    {u : unit | are_droughts ds x h.scene cm2 j m} =
  Pixel_kernel.are_droughts_def ds x h.pixels.maps h.pixels.ground j m; are_droughts_def ds x h.scene cm2 j m;
  match ds with
  | [] -> ()
  | d :: rest ->
    Pixel_kernel.is_drought_def d x h.pixels.maps h.pixels.ground j; is_drought_def d x h.scene cm2 j;
    Pixel_spec.is_season_def d.season x h.pixels.maps h.pixels.ground j; is_season_def d.season x h.scene cm2 j;
    land_same cm2 h j { common = 0; land_ = 0 };
    if j + 1 < 1_000_000 then droughts_same cm2 h x rest (j + 1) m else ()

(* {1 Runoff} *)

let (day_same @ total) (cm2 : (int -> int) @ total) (h : {h : is_held | weighed cm2 h}) (rain : int iarray)
    (m : {m : int | m = Iarray.length h.pixels.maps && 1 <= m && m <= 80})
    (d : {d : int | d < Join_spec.july m}) :
    {u : unit | Land_spec.day h.pixels rain d = day h.scene cm2 h.pixels.water_runs_off rain d} =
  let j = Join_spec.year_of d 0 in let q = Join_spec.season_of d j in let s = h.scene in let x = h.pixels in
  let wet = x.water_runs_off in
  Land_laws.year_in_maps d 0 m; is_held_def h; weighed_def cm2 h;
  Land_spec.day_def x rain d; day_def s cm2 wet rain d; Land_spec.day_in_def x rain j q d; day_in_def s cm2 wet rain j q d;
  sum_same Land_spec.Land s cm2 h.window x j;
  sum_same (Land_spec.Volume (wet, q, Join_spec.column (Spec.wetness (Spec.five rain d)), Spec.at rain d)) s cm2 h.window x j

let rec (days_same @ total) (cm2 : (int -> int) @ total) (h : {h : is_held | weighed cm2 h}) (q : int iarray)
    (rain : int iarray) (m : {m : int | m = Iarray.length h.pixels.maps
  && 1 <= m && m <= 80})
    (k : {k : int | 0 <= k}) (n : {n : int | n <= 40_000 && n + 5 <= Join_spec.july m
      && Land_spec.holds_days q h.pixels rain k n}) :
    {u : unit | holds_days q h.scene cm2 h.pixels.water_runs_off rain k n} =
  Land_spec.holds_days_def q h.pixels rain k n; holds_days_def q h.scene cm2 h.pixels.water_runs_off rain k n;
  if k < n then begin day_same cm2 h rain m (k + 5); days_same cm2 h q rain m (k + 1) n end else ()
[@@decreases let k : int = k in let n : int = n in if k < n then n - k else 0]

let rec (gaps_same @ total) (cm2 : (int -> int) @ total) (h : {h : is_held | weighed cm2 h}) (l : int list) (j : year)
    (m : {m : year | m = Iarray.length h.pixels.maps
  && Land_spec.are_gaps l h.pixels j}) :
    {u : unit | are_gaps l h.scene cm2 j m} =
  Land_spec.are_gaps_def l h.pixels j; are_gaps_def l h.scene cm2 j m;
  match l with
  | [] -> ()
  | _ :: rest -> class_same cm2 h j 0; Land_laws.code_of_def 0; if j + 1 < 1_000_000 then gaps_same cm2 h rest (j + 1) m else ()

(* {1 The other fields of an answer} *)

let rec (same_itself @ total) (l : Balance_spec.period list) : {u : unit | same_periods l l} =
  same_periods_def l l;
  match l with [] -> () | a :: rest -> same_period_def a a; same_itself rest

(* The extent has every pixel of the outline, so that no pixel is left out of a sum. *)
let (all_counted @ total) (i : input) (e : {e : extent | extent_right i e}) (r : int)
    (c : {c : int | r < e.row || e.row + e.height <= r || c < e.col || e.col + e.width <= c}) :
    {u : unit | Outline_spec.belongs (scene_of i).grid (scene_of i).region r c = false} =
  let s = scene_of i in
  extent_right_def i e; Outline_spec.belongs_def s.grid s.region r c; Outline_window.outside_def e.row e.col e.height e.width r c;
  Outline_window.region_outside s.grid e.row e.col e.height e.width s.region r c
