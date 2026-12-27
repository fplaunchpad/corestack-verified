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

(* {1 Sums in parts} *)

type place = {n : int | -2_000_000_000_000 <= n && n <= 2_000_000_000_000}
type count = {n : int | 0 <= n && n <= 2_000_000_000_000}

let rec (line_split @ total) (m : Land_spec.measure) (s : scene) (j : int) (r : int) (col : place) (a : count)
    (b : {b : count | a + b <= 2_000_000_000_000}) :
    {u : unit | line m s j r col (a + b) = line m s j r col a + line m s j r (col + a) b} =
  line_def m s j r col (a + b); line_def m s j r (col + a) b;
  if b = 0 then () else line_split m s j r col a (b - 1)
[@@decreases let b : int = b in b]

let rec (lines_split @ total) (m : Land_spec.measure) (s : scene) (j : int) (row : place) (a : count)
    (b : {b : count | a + b <= 2_000_000_000_000}) (col : int) (width : int) :
    {u : unit | lines m s j row (a + b) col width = lines m s j row a col width + lines m s j (row + a) b col width} =
  lines_def m s j row (a + b) col width; lines_def m s j (row + a) b col width;
  if b = 0 then () else lines_split m s j row a (b - 1) col width
[@@decreases let b : int = b in b]

(* {1 Nothing beyond the window} *)

let[@def] fits (s : scene) (w : Outline_answer.window) = Outline_answer.window_right s.grid s.region w

let (beyond @ total) (s : scene) (w : {w : Outline_answer.window | fits s w}) (j : int) (r : int)
    (c : {c : int | r < w.row || w.row + w.height <= r || c < w.col || w.col + w.width <= c}) :
    {u : unit | Land_spec.counts (code s j r c) = false && Outline_spec.belongs s.grid s.region r c = false} =
  fits_def s w; Outline_window.exact s.grid s.region w r c; Outline_answer.has_def w r c;
  code_def s j r c; Land_spec.counts_def (code s j r c);
  match cover_of s.covers j with
  | Some t -> Zone.meaning_def (Outline_spec.belongs s.grid s.region r c) (Outline_map.value_at t.raster r c)
  | None -> ()

let rec (line_empty @ total) (m : Land_spec.measure) (s : scene) (w : {w : Outline_answer.window | fits s w}) (j : int) (r : int)
    (col : place) (n : {n : count | r < w.row || w.row + w.height <= r || col + n <= w.col || w.col + w.width <= col}) :
    {u : unit | line m s j r col n = 0} =
  line_def m s j r col n; fits_def s w; Outline_answer.window_right_def s.grid s.region w;
  if n = 0 then () else begin line_empty m s w j r col (n - 1); beyond s w j r (col + (n - 1)) end
[@@decreases let n : int = n in n]

let (line_window @ total) (m : Land_spec.measure) (s : scene) (w : {w : Outline_answer.window | fits s w}) (j : int) (r : int) :
    {u : unit | line m s j r (-1_000_000_000_000) 2_000_000_000_000 = line m s j r w.col w.width} =
  fits_def s w; Outline_answer.window_right_def s.grid s.region w;
  let from = -1_000_000_000_000 in let west = w.col - from in let east = 1_000_000_000_000 - (w.col + w.width) in
  line_split m s j r from west (w.width + east); line_split m s j r w.col w.width east;
  line_empty m s w j r from west; line_empty m s w j r (w.col + w.width) east

let rec (lines_window @ total) (m : Land_spec.measure) (s : scene) (w : {w : Outline_answer.window | fits s w}) (j : int)
    (row : place) (n : count) :
    {u : unit | lines m s j row n (-1_000_000_000_000) 2_000_000_000_000 = lines m s j row n w.col w.width
      && ((w.row < row + n && row < w.row + w.height) || lines m s j row n w.col w.width = 0)} =
  lines_def m s j row n (-1_000_000_000_000) 2_000_000_000_000; lines_def m s j row n w.col w.width;
  fits_def s w; Outline_answer.window_right_def s.grid s.region w;
  if n = 0 then () else begin
    lines_window m s w j row (n - 1); line_window m s w j (row + (n - 1));
    let r = row + (n - 1) in
    if r < w.row || w.row + w.height <= r then line_empty m s w j r w.col w.width else ()
  end
[@@decreases let n : int = n in n]

(* The sum over all pixels is that over the window. *)
let (total_window @ total) (m : Land_spec.measure) (s : scene) (w : {w : Outline_answer.window | fits s w}) (j : int) :
    {u : unit | total m s j = lines m s j w.row w.height w.col w.width} =
  total_def m s j; fits_def s w; Outline_answer.window_right_def s.grid s.region w;
  let from = -1_000_000_000_000 in let north = w.row - from in let south = 1_000_000_000_000 - (w.row + w.height) in
  lines_window m s w j from 2_000_000_000_000;
  lines_split m s j from north (w.height + south) w.col w.width; lines_split m s j w.row w.height south w.col w.width;
  lines_window m s w j from north; lines_window m s w j (w.row + w.height) south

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

let[@def] rec ground_held (g : ground) (a : Zone.areas) (row : int) (n : int) =
  if 0 < n then Zone.area_at a (n - 1) = ground_at g (row + (n - 1)) && ground_held g a row (n - 1) else true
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
  fits s w && maps_held s w s.covers x.maps 0 && ground_held s.ground x.ground w.row w.height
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

let rec (area_at @ total) (g : ground) (a : Zone.areas) (row : int) (n : {n : int | ground_held g a row n})
  (i : {i : int | 0 <= i && i < n}) :
    {u : unit | Zone.area_at a i = ground_at g (row + i)} =
  ground_held_def g a row n; if i = n - 1 then () else area_at g a row (n - 1) i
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

let rec (row_same @ total) (m : Land_spec.measure) (s : scene) (w : {w : Outline_answer.window | fits s w}) (x : Land_spec.pixels)
    (j : int) (t : {t : cover | cover_of s.covers j === Some t}) (a : Zone.row)
    (i : {i : int | 0 <= i && i < w.height && Iarray.length a = w.width
      && Outline_map.cells_right s.grid s.region t.raster a (w.row + i) w.col 0
      && cells_held Soil s x.soil i (w.row + i) w.col w.width && cells_held Gradient s x.gradient i (w.row + i) w.col w.width
      && Zone.area_at x.ground i = ground_at s.ground (w.row + i)})
    (n : {n : int | 0 <= n && n <= w.width}) :
    {u : unit | Land_spec.row_sum m x a i (Zone.area_at x.ground i) n = line m s j (w.row + i) w.col n} =
  let r = w.row + i in
  Land_spec.row_sum_def m x a i (Zone.area_at x.ground i) n; line_def m s j r w.col n;
  fits_def s w; Outline_answer.window_right_def s.grid s.region w;
  if n = 0 then () else begin
    let c = n - 1 in
    row_same m s w x j t a i c;
    Outline_map.cell_is s.grid s.region t.raster a r w.col 0 c; code_def s j r (w.col + c);
    cell_at Soil s x.soil i r w.col w.width c; cell_at Gradient s x.gradient i r w.col w.width c;
    wanted_def Soil s r (w.col + c); wanted_def Gradient s r (w.col + c);
    Land_spec.land_at_def x a i c; land_at_def s j r (w.col + c)
  end
[@@decreases let n : int = n in n]

let rec (rows_same @ total) (m : Land_spec.measure) (s : scene) (w : Outline_answer.window)
  (x : {x : Land_spec.pixels | pixels_held s w x})
    (j : int) (t : {t : cover | cover_of s.covers j === Some t}) (z : {z : Zone.rows | map_held s w t z})
    (n : {n : int | 0 <= n && n <= w.height}) :
    {u : unit | Land_spec.rows_sum m x z n = lines m s j w.row n w.col w.width} =
  Land_spec.rows_sum_def m x z n; lines_def m s j w.row n w.col w.width; map_held_def s w t z;
  pixels_held_def s w x; fits_def s w; Outline_answer.window_right_def s.grid s.region w;
  if n = 0 then () else begin
    let i = n - 1 in
    rows_same m s w x j t z i; Land_spec.in_row_def m x z i;
    Outline_map.row_is s.grid s.region t.raster z w.row w.col w.width 0 i; Outline_map.item_def z i;
    area_at s.ground x.ground w.row w.height i;
    row_at Soil s x.soil w.row w.height w.col w.width i; row_at Gradient s x.gradient w.row w.height w.col w.width i;
    let a : Zone.row = Iarray.Refined.get z i in row_same m s w x j t a i (Iarray.length a)
  end
[@@decreases let n : int = n in n]

type year = {j : int | 0 <= j && j < 1_000_000}

let (sum_same @ total) (m : Land_spec.measure) (s : scene) (w : Outline_answer.window)
  (x : {x : Land_spec.pixels | pixels_held s w x})
    (j : {j : year | j < Iarray.length x.maps}) : {u : unit | Land_spec.sum m x j = total m s j} =
  pixels_held_def s w x; total_window m s w j; Land_spec.sum_def m x j; map_at s w s.covers x.maps 0 j;
    Outline_map.item_def x.maps j;
  let z : Zone.rows = Iarray.Refined.get x.maps j in
  match cover_of s.covers j with
  | Some t -> map_held_def s w t z; rows_same m s w x j t z (Iarray.length z)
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

let (class_same @ total) (h : is_held) (j : {j : year | j < Iarray.length h.pixels.maps}) (g : Land_laws.class_) :
    {u : unit | Pixel_spec.land_of h.pixels.maps h.pixels.ground j (Land_laws.code_of g) = class_ h.scene j g} =
  is_held_def h; class__def h.scene j g; Land_laws.class_sum h.pixels j g;
    sum_same (Land_spec.Class g) h.scene h.window h.pixels j

let (inside_same @ total) (h : is_held) (j : {j : year | j < Iarray.length h.pixels.maps}) :
    {u : unit | Pixel_spec.land_of h.pixels.maps h.pixels.ground j 0 = 0
      && Pixel_spec.inside h.pixels.maps h.pixels.ground j = total Land_spec.Land h.scene j + class_ h.scene j 0} =
  let s = h.scene in let w = h.window in let x = h.pixels in
  is_held_def h; pixels_held_def s w x; map_at s w s.covers x.maps 0 j; Outline_map.item_def x.maps j;
  let z : Zone.rows = Iarray.Refined.get x.maps j in
  (match cover_of s.covers j with Some t -> no_zero s w t z x.ground (Iarray.length z) | None -> ());
  Pixel_spec.land_of_def x.maps x.ground j 0;
  Land_laws.land_sum x j; class_same h j 0; Land_laws.code_of_def 0; sum_same Land_spec.Land s w x j

(* The array of class areas adds up to the land with data, and with class 14 to all land. *)
let (land_held @ total) (h : is_held) (areas : int iarray) (j : {j : year | j < Iarray.length h.pixels.maps
    && Pixel_laws.years_hold areas h.pixels.maps h.pixels.ground 0 (Iarray.length h.pixels.maps)}) :
    {u : unit | Season_spec.up_to areas j 13 = total Land_spec.Land h.scene j && Season_spec.up_to areas j 14 = zone_of h.scene j} =
  let maps = h.pixels.maps in let ground = h.pixels.ground in
  Pixel_laws.year_of_hold areas maps ground 0 (Iarray.length maps) j; Pixel_laws.year_holds_def areas maps ground j;
  Pixel_laws.class_of_hold areas maps ground j 14 14; Season_spec.up_to_def areas j 14; zone_of_def h.scene j;
  inside_same h j; class_same h j 0; Land_laws.code_of_def 0

(* {1 Crops and drought} *)

let (year_same @ total) (h : is_held) (j : {j : year | j < Iarray.length h.pixels.maps}) (y : Crops_spec.year) :
    {u : unit | Pixel_spec.is_year y h.pixels.maps h.pixels.ground j = is_year y h.scene j
      && Pixel_spec.kharif h.pixels.maps h.pixels.ground j = kharif h.scene j} =
  Pixel_spec.is_year_def y h.pixels.maps h.pixels.ground j; is_year_def y h.scene j; inside_same h j;
  Pixel_spec.kharif_def h.pixels.maps h.pixels.ground j; kharif_def h.scene j;
  class_same h j 0; class_same h j 8; class_same h j 9; class_same h j 10; class_same h j 11;
  Land_laws.code_of_def 0; Land_laws.code_of_def 8; Land_laws.code_of_def 9; Land_laws.code_of_def 10; Land_laws.code_of_def 11

let rec (years_same @ total) (h : is_held) (ys : Crops_spec.good list) (j : year) (m : {m : year | m =
  Iarray.length h.pixels.maps}) :
    {u : unit | Pixel_spec.are_years ys h.pixels.maps h.pixels.ground j m = are_years ys h.scene j m} =
  Pixel_spec.are_years_def ys h.pixels.maps h.pixels.ground j m; are_years_def ys h.scene j m;
  match ys with [] -> () | y :: rest -> if j < m then begin year_same h j y; (if j + 1 < 1_000_000 then
    years_same h rest (j + 1) m else ()) end else ()

let rec (kharif_sums @ total) (h : is_held) (n : {n : year | n <= Iarray.length h.pixels.maps}) :
    {u : unit | Pixel_spec.kharif_sum h.pixels.maps h.pixels.ground n = kharif_sum h.scene n} =
  Pixel_spec.kharif_sum_def h.pixels.maps h.pixels.ground n; kharif_sum_def h.scene n;
  if n = 0 then () else begin
    kharif_sums h (n - 1); year_same h (n - 1) { kharif = 0; other = 0; double = 0; triple = 0; gap = 0; zone = 0 }
  end
[@@decreases let n : int = n in n]

let rec (droughts_same @ total) (h : {h : is_held | 8 <= Iarray.length h.pixels.maps}) (x : Season_spec.weather)
  (ds : Season_join.drought list)
    (j : year) (m : {m : year | m = Iarray.length h.pixels.maps
      && Pixel_kernel.are_droughts ds x h.pixels.maps h.pixels.ground j m}) :
    {u : unit | are_droughts ds x h.scene j m} =
  Pixel_kernel.are_droughts_def ds x h.pixels.maps h.pixels.ground j m; are_droughts_def ds x h.scene j m;
  match ds with
  | [] -> ()
  | d :: rest ->
    Pixel_kernel.is_drought_def d x h.pixels.maps h.pixels.ground j; is_drought_def d x h.scene j;
    Pixel_spec.is_season_def d.season x h.pixels.maps h.pixels.ground j; is_season_def d.season x h.scene j;
    year_same h j { kharif = 0; other = 0; double = 0; triple = 0; gap = 0; zone = 0 }; kharif_sums h 8;
    if j + 1 < 1_000_000 then droughts_same h x rest (j + 1) m else ()

(* {1 Runoff} *)

let (day_same @ total) (h : is_held) (rain : int iarray) (m : {m : int | m = Iarray.length h.pixels.maps && 1 <= m && m <= 80})
    (d : {d : int | d < Join_spec.july m}) :
    {u : unit | Land_spec.day h.pixels rain d = day h.scene h.pixels.water_runs_off rain d} =
  let j = Join_spec.year_of d 0 in let q = Join_spec.season_of d j in let s = h.scene in let x = h.pixels in
  let wet = x.water_runs_off in
  Land_laws.year_in_maps d 0 m; is_held_def h;
  Land_spec.day_def x rain d; day_def s wet rain d; Land_spec.day_in_def x rain j q d; day_in_def s wet rain j q d;
  sum_same Land_spec.Land s h.window x j;
  sum_same (Land_spec.Volume (wet, q, Join_spec.column (Spec.wetness (Spec.five rain d)), Spec.at rain d)) s h.window x j

let rec (days_same @ total) (h : is_held) (q : int iarray) (rain : int iarray) (m : {m : int | m = Iarray.length h.pixels.maps
  && 1 <= m && m <= 80})
    (k : {k : int | 0 <= k}) (n : {n : int | n <= 40_000 && n + 5 <= Join_spec.july m
      && Land_spec.holds_days q h.pixels rain k n}) :
    {u : unit | holds_days q h.scene h.pixels.water_runs_off rain k n} =
  Land_spec.holds_days_def q h.pixels rain k n; holds_days_def q h.scene h.pixels.water_runs_off rain k n;
  if k < n then begin day_same h rain m (k + 5); days_same h q rain m (k + 1) n end else ()
[@@decreases let k : int = k in let n : int = n in if k < n then n - k else 0]

let rec (gaps_same @ total) (h : is_held) (l : int list) (j : year) (m : {m : year | m = Iarray.length h.pixels.maps
  && Land_spec.are_gaps l h.pixels j}) :
    {u : unit | are_gaps l h.scene j m} =
  Land_spec.are_gaps_def l h.pixels j; are_gaps_def l h.scene j m;
  match l with
  | [] -> ()
  | _ :: rest -> class_same h j 0; Land_laws.code_of_def 0; if j + 1 < 1_000_000 then gaps_same h rest (j + 1) m else ()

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
