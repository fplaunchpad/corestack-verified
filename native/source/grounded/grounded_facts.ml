(* What the contract of [Grounded_kernel.run] says of single figures. All of it follows from [right] alone, so it is
   lost when a part of the contract is. *)
open Stages
open Parts
open Shared_whole
open Grounded_spec
module S = Source_spec

(* {1 The figures of a year and of a day} *)

let rec (year_in @ total) (l : Crops_spec.good list) (s : S.scene) (from : {n : int | 0 <= n && n <= 1_000})
    (m : {m : int | m <= 1_000 && are_years l s from m}) (j : {j : int | from <= j && j < m}) :
    {u : unit | match Source_facts.year_at l (j - from) with Some y -> is_year y s j | None -> false} =
  are_years_def l s from m; Source_facts.year_at_def l (j - from);
  match l with [] -> () | _ :: rest -> if j = from then () else year_in rest s (from + 1) m j

let rec (day_in_list @ total) (q : int iarray) (s : S.scene) (wet : bool) (rain : int iarray) (from : {n : int | 0 <= n})
    (m : {m : int | m <= 1_000_000 && holds_days q s wet rain from m}) (k : {k : int | from <= k && k < m}) :
    {u : unit | Join_spec.cell q k = day s wet rain (k + 5)} =
  holds_days_def q s wet rain from m; if k = from then () else day_in_list q s wet rain (from + 1) m k
[@@decreases let n : int = from in k - n]

let (year_figure @ total) (i : input) (f : S.figures) (d : S.dry) (j : {j : int | 0 <= j && j < S.years_of i.covers
    && right i (Figures f) && f.dry === Some d}) :
    {u : unit | match Source_facts.year_at d.years j with Some y -> is_year y (scene i) j | None -> false} =
  right_def i (Figures f); dry_right_def i d; Season_spec.good_weather_def i.climate.weather (S.years_of i.covers);
  year_in d.years (scene i) 0 (S.years_of i.covers) j

(* [wet] picks the balance in which rain on water runs off. *)
let (day_figure @ total) (i : input) (f : S.figures) (wet : bool) (w : S.water)
    (k : {k : int | 0 <= k && k < 14 * Iarray.length i.climate.et && Iarray.length i.climate.et <= 2_800 && right i (Figures f)
      && (if wet then f.on === Some w else f.off === Some w)}) :
    {u : unit | Join_spec.cell w.runoff k = day (scene i) wet i.climate.rain (k + 5)} =
  right_def i (Figures f); water_right_def i wet w;
  day_in_list w.runoff (scene i) wet i.climate.rain 0 (14 * Iarray.length i.climate.et) k

(* Runoff with balance has two forms, and needs soil and slope for all of the outline, less than 200 km2 with data in each
   year, and rain and evapotranspiration in their ranges. *)
let rec (land_in @ total) (s : S.scene) (m : {m : int | m <= 80 && land_fits s m}) (j : {j : int | 0 <= j && j < m}) :
    {u : unit | total Land_spec.Land s j <= 2_000_000_000_000} =
  land_fits_def s m; if j = m - 1 then () else land_in s (m - 1) j
[@@decreases let m : int = m in if 0 < m then m else 0]
let (runoff_needs @ total) (i : input) (f : {f : S.figures | right i (Figures f)}) (j : {j : int | 0 <= j
    && j < S.years_of i.covers}) :
    {u : unit | match f.on, f.off, f.no_water with
      | None, None, Some l -> lacks_water i l
      | Some _, Some _, None -> S.known_lines (scene i) f.extent.row f.extent.height f.extent.col f.extent.width
        && total Land_spec.Land (scene i) j <= 2_000_000_000_000 && S.good_rain i.climate.rain && S.good_et i.climate.et
      | _ -> false} =
  right_def i (Figures f); water_input_def i f.extent; S.good_def (bare i); S.holds_def Years (bare i); bare_def i;
  with_ground_def i { frame = frame_of i.covers; first = 0; cm2 = no_area };
  Source_layers.few_years i.covers 2017; S.years_of_def i.covers;
  match f.on with None -> () | Some _ -> land_in (scene i) (S.years_of i.covers) j

(* Crops have areas of 8 or more years, or one of two true reasons is given. *)
let (crops_need @ total) (i : input) (f : {f : S.figures | right i (Figures f)}) :
    {u : unit | match f.dry, f.no_dry with
      | None, Some l -> lacks_dry i l && (match l with Weather -> Season_spec.good_weather i.climate.weather
          (S.years_of i.covers) = false
          | Zone j -> 100_000_000_000_000 < zone_of (scene i) j)
      | Some d, None -> 8 <= S.years_of i.covers && are_years d.years (scene i) 0 (S.years_of i.covers)
      | _ -> false} =
  right_def i (Figures f); bare_def i; with_ground_def i { frame = frame_of i.covers; first = 0; cm2 = no_area };
  (match f.dry with None -> () | Some d -> dry_right_def i d;
      Season_spec.good_weather_def i.climate.weather (S.years_of i.covers));
  match f.no_dry with None -> () | Some l -> lacks_dry_def i l; S.lacks_dry_def (bare i) l

(* {1 The area of each pixel} *)

let rec (row_has @ total) (f : frame) (row : int) (n : {n : int | all_have f row n}) (k : {k : int | 0 <= k && k < n}) :
    {u : unit | Earth.has f (row + k)} =
  all_have_def f row n; if k = n - 1 then () else row_has f row (n - 1) k
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The grid is that of the first map, however many there are: west and north side, width and height. *)
let (own_frame @ total) (l : S.cover list) :
    {u : unit | match l with [] -> true | t :: _ -> let f = frame_of l in let g = (t : S.cover).frame in
      f.left === g.left && f.top === g.top && f.wide === g.wide && f.high === g.high} = frame_of_def l

(* Wherever a pixel of the outline is, its area is the one that Lean speaks of, and the frame is that of each map. *)
let (pixel_figure @ total) (i : input) (f : {f : S.figures | right i (Figures f)}) (r : int) (c : int) :
    {u : unit | let g = frame_of i.covers in
      (Outline_spec.belongs (scene i).grid (scene i).region r c = false
        || (1 <= Earth.cm2 g r && Earth.cm2 g r <= 2_000_000_000
          && Bigint.( = ) (Bigint.of_int (Earth.cm2 g r)) (Ground_answer.Row.area g r) && Ground_answer.Row.fits g r))
      && (match i.covers with [] -> false | t :: _ -> S.one_frame i.covers g t.raster.across t.raster.down)} =
  right_def i (Figures f); let e = f.extent in S.extent_right_def (bare i) e; scene_def i;
  let g = frame_of i.covers in let b : S.ground = { frame = g; first = 0; cm2 = no_area } in
  bare_def i; with_ground_def i b; S.good_def (bare i); S.holds_def Years (bare i); S.holds_def Frames (bare i);
  Earth.cm2_is g r; Earth.has_def g r;
  if r < e.row || e.row + e.height <= r || c < e.col || e.col + e.width <= c then Source_laws.all_counted (bare i) e r c
  else row_has g e.row e.height (r - e.row)

(* {1 An area is a number of pixels times their area, row by row} *)

(* The measures that count a pixel or do not. *)
let[@def] counting (m : Land_spec.measure) = match m with Class _ | Land -> true | Volume _ -> false
type counting = {m : Land_spec.measure | counting m}

let[@def] one (m : Land_spec.measure) (s : S.scene) (j : int) (r : int) (c : int) =
  if Land_spec.counts (S.code s j r c) && Land_spec.weight m (S.land_at s j r c) = 1 then 1 else 0

(* The number of pixels that count among the [n] of row [r] from column [col] on. *)
let[@def] rec number (m : Land_spec.measure) (s : S.scene) (j : int) (r : int) (col : int) (n : int) =
  if 0 < n then number m s j r col (n - 1) + one m s j r (col + (n - 1)) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

type side = {n : int | 0 <= n && n <= 40_000}

module Sum = struct
  open Bigint
  (* Over [n] rows: the number of pixels times the area of a pixel. *)
  let[@def] rec area (m : Land_spec.measure) (s : S.scene) (j : int) (row : int) (n : int) (col : int) (width : int) =
    if Stdlib.( < ) 0 n then
      let r = Stdlib.( + ) row (Stdlib.( - ) n 1) in
      area m s j row (Stdlib.( - ) n 1) col width
      + of_int (number m s j r col width) * of_int (Earth.cm2 (s.ground : S.ground).frame r)
    else 0Z
  [@@decreases let n : int = n in if Stdlib.( < ) 0 n then n else 0]
  let[@def] rec pixels (m : Land_spec.measure) (s : S.scene) (j : int) (row : int) (n : int) (col : int) (width : int) =
    if Stdlib.( < ) 0 n then pixels m s j row (Stdlib.( - ) n 1) col width
      + of_int (number m s j (Stdlib.( + ) row (Stdlib.( - ) n 1)) col width) else 0Z
  [@@decreases let n : int = n in if Stdlib.( < ) 0 n then n else 0]

  let (more @ total) (k : Bigint.t) (a : Bigint.t) : {u : unit | (k + 1Z) * a = k * a + a && 0Z * a = 0Z} = ()
  let (most @ total) (k : {k : Bigint.t | 0Z <= k && k <= 40_000Z}) (a : {a : Bigint.t | 0Z <= a && a <= 2_000_000_000Z}) :
      {u : unit | 0Z <= k * a && k * a <= 80_000_000_000_000Z} =
    let split (k : Bigint.t) (a : Bigint.t) :
      {u : unit | (40_000Z - k) * a = 40_000Z * a - k * a} = () in
    split k a; Outline_laws.signs k a; Outline_laws.signs (40_000Z - k) a
end

let (pixel_counts @ total) (m : counting) (s : S.scene) (j : int) (r : int) (c : int) :
    {u : unit | pixel m s j r c = (if one m s j r c = 1 then Earth.cm2 (s.ground : S.ground).frame r else 0)
      && (one m s j r c = 0 || one m s j r c = 1)} =
  counting_def m; pixel_def m s j r c; one_def m s j r c; Land_spec.weight_def m (S.land_at s j r c);
  let a = Earth.cm2 (s.ground : S.ground).frame r in
  Earth.cm2_is (s.ground : S.ground).frame r; Arith.one_left a; Arith.zero_left a

let rec (line_counts @ total) (m : counting) (s : S.scene) (j : int) (r : int) (col : int) (n : side) :
    {u : unit | 0 <= number m s j r col n && number m s j r col n <= n
      && Bigint.( = ) (Bigint.of_int (line m s j r col n))
           (Bigint.mul (Bigint.of_int (number m s j r col n)) (Bigint.of_int (Earth.cm2 (s.ground : S.ground).frame r)))} =
  let a = Earth.cm2 (s.ground : S.ground).frame r in
  line_def m s j r col n; number_def m s j r col n; Earth.cm2_is (s.ground : S.ground).frame r;
  Sum.more (Bigint.of_int (number m s j r col (n - 1))) (Bigint.of_int a);
  if n = 0 then () else begin
    line_counts m s j r col (n - 1); pixel_counts m s j r (col + (n - 1));
    Sum.most (Bigint.of_int (number m s j r col (n - 1))) (Bigint.of_int a)
  end
[@@decreases let n : int = n in n]

let rec (lines_count @ total) (m : counting) (s : S.scene) (j : int) (row : int) (n : side) (col : int) (width : side) :
    {u : unit | Bigint.( = ) (Bigint.of_int (lines m s j row n col width)) (Sum.area m s j row n col width)
      && 0 <= lines m s j row n col width
      && Bigint.( <= ) (Bigint.of_int (lines m s j row n col width)) (Bigint.mul 80_000_000_000_000Z (Bigint.of_int n))
      && Bigint.( <= ) 0Z (Sum.pixels m s j row n col width)} =
  lines_def m s j row n col width; Sum.area_def m s j row n col width; Sum.pixels_def m s j row n col width;
  if n = 0 then () else begin
    let r = row + (n - 1) in
    lines_count m s j row (n - 1) col width; line_counts m s j r col width; Earth.cm2_is (s.ground : S.ground).frame r;
    Sum.most (Bigint.of_int (number m s j r col width)) (Bigint.of_int (Earth.cm2 (s.ground : S.ground).frame r))
  end
[@@decreases let n : int = n in n]

(* {2 Nothing outside the extent} *)

type place = Source_laws.place
type count = Source_laws.count

let rec (line_split @ total) (m : Land_spec.measure) (s : S.scene) (j : int) (r : int) (col : place) (a : count)
    (b : {b : count | a + b <= 2_000_000_000_000}) :
    {u : unit | line m s j r col (a + b) = line m s j r col a + line m s j r (col + a) b} =
  line_def m s j r col (a + b); line_def m s j r (col + a) b; if b = 0 then () else line_split m s j r col a (b - 1)
[@@decreases let b : int = b in b]

let rec (lines_split @ total) (m : Land_spec.measure) (s : S.scene) (j : int) (row : place) (a : count)
    (b : {b : count | a + b <= 2_000_000_000_000}) (col : int) (width : int) :
    {u : unit | lines m s j row (a + b) col width = lines m s j row a col width + lines m s j (row + a) b col width} =
  lines_def m s j row (a + b) col width; lines_def m s j (row + a) b col width;
  if b = 0 then () else lines_split m s j row a (b - 1) col width
[@@decreases let b : int = b in b]

let rec (line_empty @ total) (m : Land_spec.measure) (i : input) (e : {e : S.extent | S.extent_right (bare i) e}) (j : int)
    (r : int) (col : place)
    (n : {n : count | r < e.row || e.row + e.height <= r || col + n <= e.col || e.col + e.width <= col}) :
    {u : unit | line m (scene i) j r col n = 0} =
  line_def m (scene i) j r col n; S.extent_right_def (bare i) e; scene_def i;
  if n = 0 then () else begin
    let c = col + (n - 1) in
    line_empty m i e j r col (n - 1); Source_laws.all_counted (bare i) e r c; pixel_def m (scene i) j r c;
    S.code_def (scene i) j r c; Land_spec.counts_def (S.code (scene i) j r c);
    match S.cover_of (scene i).covers j with
    | Some t -> Zone.meaning_def (Outline_spec.belongs (scene i).grid (scene i).region r c) (Outline_map.value_at t.raster r c)
    | None -> ()
  end
[@@decreases let n : int = n in n]

(* The rows from [row] on, over all columns, are those over the columns of the extent, and 0 when they are outside. *)
let rec (lines_within @ total) (m : Land_spec.measure) (i : input) (e : {e : S.extent | S.extent_right (bare i) e}) (j : int)
    (row : place) (n : count) :
    {u : unit | lines m (scene i) j row n (-1_000_000_000_000) 2_000_000_000_000 = lines m (scene i) j row n e.col e.width
      && ((e.row < row + n && row < e.row + e.height) || lines m (scene i) j row n e.col e.width = 0)} =
  let s = scene i in
  lines_def m s j row n (-1_000_000_000_000) 2_000_000_000_000; lines_def m s j row n e.col e.width;
  S.extent_right_def (bare i) e;
  if n = 0 then () else begin
    let r = row + (n - 1) in let from = -1_000_000_000_000 in
    let west = e.col - from in let east = 1_000_000_000_000 - (e.col + e.width) in
    lines_within m i e j row (n - 1);
    line_split m s j r from west (e.width + east); line_split m s j r e.col e.width east;
    line_empty m i e j r from west; line_empty m i e j r (e.col + e.width) east;
    if r < e.row || e.row + e.height <= r then line_empty m i e j r e.col e.width else ()
  end
[@@decreases let n : int = n in n]

let (total_within @ total) (m : Land_spec.measure) (i : input) (e : {e : S.extent | S.extent_right (bare i) e}) (j : int) :
    {u : unit | total m (scene i) j = lines m (scene i) j e.row e.height e.col e.width} =
  let s = scene i in total_def m s j; S.extent_right_def (bare i) e;
  let from = -1_000_000_000_000 in let north = e.row - from in let south = 1_000_000_000_000 - (e.row + e.height) in
  lines_within m i e j from 2_000_000_000_000;
  lines_split m s j from north (e.height + south) e.col e.width; lines_split m s j e.row e.height south e.col e.width;
  lines_within m i e j from north; lines_within m i e j (e.row + e.height) south

(* The area of a class, or of all land with data: for each row the number of its pixels times the area of one, with
   nothing lost to the size of a machine number. lean/Sums.lean has the error of such a sum. *)
let (area_figure @ total) (m : counting) (i : input) (f : {f : S.figures | right i (Figures f)}) (j : int) :
    {u : unit | let e = f.extent in
      Bigint.( = ) (Bigint.of_int (total m (scene i) j)) (Sum.area m (scene i) j e.row e.height e.col e.width)
      && 0 <= total m (scene i) j && (scene i).ground.frame === frame_of i.covers} =
  right_def i (Figures f); let e = f.extent in S.extent_right_def (bare i) e;
  let b : S.ground = { frame = frame_of i.covers; first = 0; cm2 = no_area } in
  scene_def i; bare_def i; with_ground_def i b; S.scene_of_def (bare i);
  total_within m i e j; lines_count m (scene i) j e.row e.height e.col e.width

(* {1 Refusals} *)

(* The refusal for an area names a row of the outline that has none. *)
let rec (gap @ total) (f : frame) (row : place) (n : side) (l : {l : Earth.lack | Earth.lacks f row n l}) :
    {u : unit | all_have f row n = false} =
  Earth.lacks_def f row n l; Earth.lacks_def f row (n - 1) l; all_have_def f row n; Earth.has_def f (row + (n - 1));
  if n <= 0 then () else (match l with Beyond r | Size r -> if r = row + (n - 1) then () else gap f row (n - 1) l)
[@@decreases let n : int = n in if 0 < n then n else 0]

(* No input can be both refused and answered. *)
let (one_answer @ total) (i : input) (f : {f : S.figures | right i (Figures f)}) (r : {r : refusal | right i (Refused r)}) :
    {u : unit | match r with No_window _ -> true | Not _ | No_area _ -> false} =
  right_def i (Figures f); right_def i (Refused r); refusal_right_def i r; S.good_def (bare i);
  let s = scene i in
  match r with
  | Not c -> (match c with Names | Numbers | Years | Frames | Bytes | Cells | Bins -> ())
  | No_window _ -> ()
  | No_area (w, l) ->
    let e = f.extent in Rows.is_tight s.grid s.region w; Grounded_laws.extent_tight i e;
    Rows.same_rows s.grid s.region w (Grounded_laws.framed_by e); Earth.lacks_def (frame_of i.covers) w.row w.height l;
    Outline_answer.window_right_def s.grid s.region w; gap (frame_of i.covers) w.row w.height l

(* {1 What the contract reads}  Each part of the input and nothing else: the scene, the conditions and the figures are those of
   [Source_spec] for these files. *)
let (input_is @ total) (i : input) (g : S.ground) :
    {u : unit | let s = with_ground i g in s.name === i.name && s.outline === i.outline && s.covers === i.covers
      && s.soil === i.soil && s.slope === i.slope && s.bins === i.bins && s.climate === i.climate && s.ground === g
      && bare i === with_ground i { frame = frame_of i.covers; first = 0; cm2 = no_area }
      && scene i === S.scene_of (bare i)} =
  with_ground_def i g; bare_def i; scene_def i

(* What a refusal says is so. [Earth.because] has the limits in numbers, and which of them the row is beyond. *)
let (reasons_hold @ total) (i : input) (r : {r : refusal | right i (Refused r)}) :
    {u : unit | match r with
      | Not c -> not (S.holds c (bare i))
      | No_window a -> Outline_answer.right (scene i).grid (scene i).region a && (match a with Outline _ -> false | _ -> true)
      | No_area (w, l) -> S.good (bare i) && Outline_answer.window_right (scene i).grid (scene i).region w
        && Outline_answer.smallest (scene i).grid (scene i).region w
        && Earth.because (frame_of i.covers) w.row w.height l} =
  right_def i (Refused r); refusal_right_def i r;
  match r with
  | No_area (w, l) ->
    let b = bare i in let g : S.ground = { frame = frame_of i.covers; first = 0; cm2 = no_area } in
    input_is i g; S.good_def b; S.holds_def Numbers b; Earth.reason (frame_of i.covers) w.row w.height l
  | _ -> ()
