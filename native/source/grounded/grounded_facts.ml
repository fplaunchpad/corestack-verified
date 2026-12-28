(* What the contract of [Grounded_kernel.run] says of single figures. All of it follows from [right] alone, so it is
   lost when a part of the contract is. *)
open Stages
open Parts
open Shared_whole
open Grounded_spec
module S = Source_spec

(* {1 The figures}  All that [Source_facts] says of figures holds with the areas worked out here. *)

let (answer_is @ total) (i : input) (f : {f : S.figures | right i (Figures f)}) :
    {u : unit | let cm2 = Earth.area (frame_of i.covers) in S.figures_right (bare i) cm2 f && S.scene_of (bare i) === scene i
      && (bare i).covers === i.covers && (bare i).climate === i.climate} =
  right_def i (Figures f); scene_def i; bare_def i; with_ground_def i { frame = frame_of i.covers; first = 0; cm2 = no_area }

let (year_figure @ total) (i : input) (f : S.figures) (d : S.dry) (j : {j : int | 0 <= j && j < S.years_of i.covers
    && right i (Figures f) && f.dry === Some d}) :
    {u : unit | let cm2 = Earth.area (frame_of i.covers) in
      match Source_facts.year_at d.years j with Some y -> S.is_year y (scene i) cm2 j | None -> false} =
  let cm2 = Earth.area (frame_of i.covers) in answer_is i f; Source_facts.year_figure (bare i) cm2 f d j

(* [wet] picks the balance in which rain on water runs off. *)
let (day_figure @ total) (i : input) (f : S.figures) (wet : bool) (w : S.water)
    (k : {k : int | 0 <= k && k < 14 * Iarray.length i.climate.et && Iarray.length i.climate.et <= 2_800 && right i (Figures f)
      && (if wet then f.on === Some w else f.off === Some w)}) :
    {u : unit | let cm2 = Earth.area (frame_of i.covers) in
      Join_spec.cell w.runoff k = S.day (scene i) cm2 wet i.climate.rain (k + 5)} =
  let cm2 = Earth.area (frame_of i.covers) in answer_is i f; Source_facts.day_figure (bare i) cm2 f wet w k

(* Runoff with balance has two forms, and needs soil and slope for all of the outline, less than 200 km2 with data in each
   year, and rain and evapotranspiration in their ranges. *)
let (runoff_needs @ total) (i : input) (f : {f : S.figures | right i (Figures f)}) (j : {j : int | 0 <= j
    && j < S.years_of i.covers}) :
    {u : unit | let cm2 = Earth.area (frame_of i.covers) in match f.on, f.off, f.no_water with
      | None, None, Some l -> S.lacks_water (bare i) cm2 l
      | Some _, Some _, None -> S.known_lines (scene i) f.extent.row f.extent.height f.extent.col f.extent.width
        && S.total Land_spec.Land (scene i) cm2 j <= 2_000_000_000_000 && S.good_rain i.climate.rain && S.good_et i.climate.et
      | _ -> false} =
  let cm2 = Earth.area (frame_of i.covers) in answer_is i f; let b = bare i in
  S.figures_right_def b cm2 f; S.water_input_def b cm2 f.extent;
  match f.on with None -> () | Some _ -> Source_facts.land_in_year (scene i) cm2 (S.years_of i.covers) j

(* Crops have areas of 8 or more years, or one of two true reasons is given. *)
let (crops_need @ total) (i : input) (f : {f : S.figures | right i (Figures f)}) :
    {u : unit | let cm2 = Earth.area (frame_of i.covers) in match f.dry, f.no_dry with
      | None, Some Weather -> Season_spec.good_weather i.climate.weather (S.years_of i.covers) = false
      | None, Some (Zone j) -> 0 <= j && j < S.years_of i.covers && 100_000_000_000_000 < S.zone_of (scene i) cm2 j
      | Some d, None -> 8 <= S.years_of i.covers && S.are_years d.years (scene i) cm2 0 (S.years_of i.covers)
      | _ -> false} =
  let cm2 = Earth.area (frame_of i.covers) in answer_is i f; let b = bare i in Source_facts.given_or_not b cm2 f;
  S.figures_right_def b cm2 f;
  match f.dry with None -> () | Some d -> S.dry_right_def b cm2 d;
    Season_spec.good_weather_def i.climate.weather (S.years_of i.covers)

(* {1 The area of each pixel} *)

let rec (row_has @ total) (f : frame) (row : int) (n : {n : int | all_have f row n}) (k : {k : int | 0 <= k && k < n}) :
    {u : unit | Earth.has f (row + k)} =
  all_have_def f row n; if k = n - 1 then () else row_has f row (n - 1) k
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The grid is that of the first map, however many there are: west and north side, width and height. *)
let (own_frame @ total) (l : S.cover list) :
    {u : unit | match l with [] -> true | t :: _ -> let f = frame_of l in let g = (t : S.cover).frame in
      f.left === g.left && f.top === g.top && f.wide === g.wide && f.high === g.high} = frame_of_def l

(* Wherever a pixel of the outline is, the area that it weighs is the one that Lean speaks of, and the frame is that of each map. *)
let (pixel_figure @ total) (i : input) (f : {f : S.figures | right i (Figures f)}) (r : int) (c : int) :
    {u : unit | let g = frame_of i.covers in let a = Earth.area g in a r = Earth.cm2 g r
      && (Outline_spec.belongs (scene i).grid (scene i).region r c = false
        || (1 <= Earth.cm2 g r && Earth.cm2 g r <= 2_000_000_000
          && Bigint.( = ) (Bigint.of_int (Earth.cm2 g r)) (Ground_answer.Row.area g r) && Ground_answer.Row.fits g r))
      && (match i.covers with [] -> false | t :: _ -> S.one_frame i.covers g t.raster.across t.raster.down)} =
  let e = f.extent in let g = frame_of i.covers in let b : S.ground = { frame = g; first = 0; cm2 = no_area } in
  let cm2 = Earth.area g in
  right_def i (Figures f); S.figures_right_def (bare i) cm2 f; S.extent_right_def (bare i) e; scene_def i;
  bare_def i; with_ground_def i b; S.good_def (bare i); S.holds_def Years (bare i); S.holds_def Frames (bare i);
  Earth.area_def g r; Earth.cm2_is g r; Earth.has_def g r;
  if r < e.row || e.row + e.height <= r || c < e.col || e.col + e.width <= c then Source_laws.all_counted (bare i) e r c
  else row_has g e.row e.height (r - e.row)

(* {1 An area is a number of pixels times their area, row by row} *)

(* The measures that count a pixel or do not. *)
let[@def] counting (m : Land_spec.measure) = match m with Class _ | Land -> true | Volume _ -> false
type counting = {m : Land_spec.measure | counting m}

type side = Shared_sums.side

let (bounds @ total) (f : frame) (r : int) : {u : unit | let a = Earth.area f in 0 <= a r && a r <= 2_000_000_000} =
  Earth.area_def f r; Earth.cm2_is f r

(* The area of a class, or of all land with data: for each row the number of its pixels times the area of one, with
   nothing lost to the size of a machine number. A pixel counts when its weight is 1, and otherwise its weight is 0. *)
let (area_figure @ total) (m : counting) (i : input) (f : {f : S.figures | right i (Figures f)}) (j : int)
    (p : Shared_sums.place) :
    {u : unit | let e = f.extent in let cm2 = Earth.area (frame_of i.covers) in let at = S.share m (scene i) j in
      Bigint.( = ) (Bigint.of_int (S.total m (scene i) cm2 j)) (Shared_sums.Sum.area S.times at cm2 e.row e.height e.col e.width)
      && 0 <= S.total m (scene i) cm2 j && (at p = 0 || at p = 1)
      && (at p = 1) = (Land_spec.counts (S.code (scene i) j p.r p.c) && Land_spec.weight m (S.land_at (scene i) j p.r p.c) = 1)} =
  let e = f.extent in let g = frame_of i.covers in let cm2 = Earth.area g in let s = scene i in let at = S.share m s j in
  answer_is i f; S.figures_right_def (bare i) cm2 f; S.extent_right_def (bare i) e;
  let (outside @ total) (r : int) (c : {c : int | Shared_sums.out e.row e.height e.col e.width r c}) :
      {u : unit | Outline_spec.belongs s.grid s.region r c = false} =
    Shared_sums.out_def e.row e.height e.col e.width r c; Source_laws.all_counted (bare i) e r c in
  let (each @ total) (r : int) : {u : unit | 0 <= cm2 r && cm2 r <= 2_000_000_000} = bounds g r in
  let (is @ total) (p : Shared_sums.place) : {u : unit | Shared_sums.counts S.times at cm2 p && (at p = 0 || at p = 1)
      && (at p = 1) = (Land_spec.counts (S.code s j p.r p.c) && Land_spec.weight m (S.land_at s j p.r p.c) = 1)} =
    counting_def m; S.share_def m s j p; Land_spec.weight_def m (S.land_at s j p.r p.c); Shared_sums.counts_def S.times at cm2 p;
    each p.r; S.times_def (at p) 1; S.times_def (at p) (cm2 p.r);
    Arith.one_left 1; Arith.zero_left 1; Arith.one_left (cm2 p.r); Arith.zero_left (cm2 p.r) in
  let (counted @ total) (p : Shared_sums.place) : {u : unit | Shared_sums.counts S.times at cm2 p} = is p in
  is p; Source_laws.total_window m s cm2 j e.row e.height e.col e.width outside;
  Shared_sums.over_counts S.times at cm2 e.row e.height e.col e.width each counted

(* {1 Refusals} *)

(* The refusal for an area names a row of the outline that has none. *)
let rec (gap @ total) (f : frame) (row : Source_laws.place) (n : side) (l : {l : Earth.lack | Earth.lacks f row n l}) :
    {u : unit | all_have f row n = false} =
  Earth.lacks_def f row n l; Earth.lacks_def f row (n - 1) l; all_have_def f row n; Earth.has_def f (row + (n - 1));
  if n <= 0 then () else (match l with Beyond r | Size r -> if r = row + (n - 1) then () else gap f row (n - 1) l)
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The extent of the figures has the rows of the smallest window. *)
let[@def] framed_by (e : S.extent) : Outline_answer.window =
  { row = e.row; col = e.col; height = e.height; width = e.width; rows = [] }
let (extent_tight @ total) (i : input) (e : {e : S.extent | S.extent_right (bare i) e}) :
    {u : unit | let w = framed_by e in Rows.tight (scene i).grid (scene i).region w && w.row = e.row && w.height = e.height} =
  let s = scene i in let w = framed_by e in framed_by_def e; scene_def i; S.extent_right_def (bare i) e;
  Rows.tight_def s.grid s.region w; Rows.bounded_def w

(* No input can be both refused and answered. *)
let (one_answer @ total) (i : input) (f : {f : S.figures | right i (Figures f)}) (r : {r : refusal | right i (Refused r)}) :
    {u : unit | match r with No_window _ -> true | Not _ | No_area _ -> false} =
  right_def i (Figures f); right_def i (Refused r); refusal_right_def i r; S.good_def (bare i);
  let cm2 = Earth.area (frame_of i.covers) in S.figures_right_def (bare i) cm2 f;
  let s = scene i in
  match r with
  | Not c -> (match c with Names | Numbers | Years | Frames | Bytes | Cells | Bins -> ())
  | No_window _ -> ()
  | No_area (w, l) ->
    let e = f.extent in Rows.is_tight s.grid s.region w; extent_tight i e;
    Rows.same_rows s.grid s.region w (framed_by e); Earth.lacks_def (frame_of i.covers) w.row w.height l;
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
