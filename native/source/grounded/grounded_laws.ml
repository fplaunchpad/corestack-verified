(* The sums of [Source_spec] with an array of areas are those of [Grounded_spec], when the array has the areas of
   the rows of the outline. Used in the proofs only. *)
open Stages
open Parts
open Shared_whole
open Rows
open Grounded_spec
module S = Source_spec

(* An input, a window that holds the outline, and an array with the area of each row from row [first] on. It has all rows of the
   window and can have more. *)
type case = { i : input; first : int; cm2 : int iarray; w : Outline_answer.window }
let[@def] ground (k : case) : S.ground = { frame = frame_of k.i.covers; first = k.first; cm2 = k.cm2 }
let[@def] serves (k : case) =
  -1_000_000_000_000 <= k.first && k.first <= k.w.row && k.w.row + k.w.height <= k.first + Iarray.length k.cm2
  && Iarray.length k.cm2 <= 1_000_000_000_000 && Source_laws.fits (scene k.i) k.w
  && Earth.holds k.cm2 (frame_of k.i.covers) k.first (Iarray.length k.cm2)
type good_case = {k : case | serves k}
let[@def] filled (k : case) : S.input = with_ground k.i (ground k)
let[@def] given (k : case) : S.scene = S.scene_of (filled k)

(* The two scenes differ in the array alone. *)
let (scenes @ total) (k : good_case) :
    {u : unit | let a = given k in let b = scene k.i in a.grid === b.grid && a.region === b.region && a.covers === b.covers
      && a.soil === b.soil && a.slope === b.slope && a.bins === b.bins && a.ground === ground k
      && (b.ground : S.ground).frame === frame_of k.i.covers} =
  serves_def k; ground_def k; given_def k; scene_def k.i; bare_def k.i;
  let e : S.ground = { frame = frame_of k.i.covers; first = 0; cm2 = no_area } in
  filled_def k; with_ground_def k.i (ground k); with_ground_def k.i e; S.scene_of_def (filled k);
      S.scene_of_def (with_ground k.i e)

(* {1 A pixel} *)

(* A row beyond the array has no area in it. *)
let (row_same @ total) (k : good_case) (r : int) :
    {u : unit | S.ground_at (ground k) r = (if k.first <= r
        && r < k.first + Iarray.length k.cm2 then Earth.cm2 (frame_of k.i.covers) r else -1)
      && (S.is_area (S.ground_at (ground k) r) = false || Earth.has (frame_of k.i.covers) r)} =
  serves_def k; ground_def k; Source_laws.fits_def (scene k.i) k.w;
  Outline_answer.window_right_def (scene k.i).grid (scene k.i).region k.w;
  S.ground_at_def (ground k) r; Join_spec.cell_def k.cm2 (r - k.first); Ground_answer.at_def k.cm2 (r - k.first);
  S.is_area_def (S.ground_at (ground k) r);
  if k.first <= r && r < k.first + Iarray.length k.cm2 then
    Earth.held k.cm2 (frame_of k.i.covers) k.first (Iarray.length k.cm2) (r - k.first) else ()

let (pixel_same @ total) (m : Land_spec.measure) (k : good_case) (j : int) (r : int) (c : int) :
    {u : unit | (if Land_spec.counts (S.code (given k) j r c)
        then Arith.times (Land_spec.weight m (S.land_at (given k) j r c)) (S.ground_at (given k).ground r) else 0)
      = pixel m (scene k.i) j r c} =
  let a = given k in let b = scene k.i in
  scenes k; serves_def k; ground_def k; pixel_def m b j r c; S.code_def a j r c; S.code_def b j r c;
  S.land_at_def a j r c; S.land_at_def b j r c; row_same k r;
  Source_laws.fits_def b k.w; Outline_answer.window_right_def b.grid b.region k.w;
  if r < k.w.row || k.w.row + k.w.height <= r then Source_laws.beyond b k.w j r c else ()

(* {1 Sums}  Of any number of pixels and rows. *)

let rec (line_same @ total) (m : Land_spec.measure) (k : good_case) (j : int) (r : int) (col : int) (n : int) :
    {u : unit | S.line m (given k) j r col n = line m (scene k.i) j r col n} =
  S.line_def m (given k) j r col n; line_def m (scene k.i) j r col n;
  if n <= 0 then () else begin line_same m k j r col (n - 1); pixel_same m k j r (col + (n - 1)) end
[@@decreases let n : int = n in if 0 < n then n else 0]

let rec (lines_same @ total) (m : Land_spec.measure) (k : good_case) (j : int) (row : int) (n : int) (col : int) (width : int) :
    {u : unit | S.lines m (given k) j row n col width = lines m (scene k.i) j row n col width} =
  S.lines_def m (given k) j row n col width; lines_def m (scene k.i) j row n col width;
  if n <= 0 then () else begin lines_same m k j row (n - 1) col width; line_same m k j (row + (n - 1)) col width end
[@@decreases let n : int = n in if 0 < n then n else 0]

let (total_same @ total) (m : Land_spec.measure) (k : good_case) (j : int) :
    {u : unit | S.total m (given k) j = total m (scene k.i) j} =
  S.total_def m (given k) j; total_def m (scene k.i) j;
  lines_same m k j (-1_000_000_000_000) 2_000_000_000_000 (-1_000_000_000_000) 2_000_000_000_000

let (class_same @ total) (k : good_case) (j : int) (g : int) : {u : unit | S.class_ (given k) j g = class_ (scene k.i) j g} =
  S.class__def (given k) j g; class__def (scene k.i) j g; total_same (Land_spec.Class g) k j

(* {1 Figures} *)

let rec (years_same @ total) (k : good_case) (ys : Crops_spec.good list) (j : int) (m : int) :
    {u : unit | S.are_years ys (given k) j m = are_years ys (scene k.i) j m} =
  S.are_years_def ys (given k) j m; are_years_def ys (scene k.i) j m;
  match ys with
  | [] -> ()
  | y :: rest ->
    S.is_year_def y (given k) j; is_year_def y (scene k.i) j; total_same Land_spec.Land k j;
    class_same k j 8; class_same k j 9; class_same k j 10; class_same k j 11; class_same k j 0; years_same k rest (j + 1) m

let (kharif_same @ total) (k : good_case) (j : int) : {u : unit | S.kharif (given k) j = kharif (scene k.i) j} =
  S.kharif_def (given k) j; kharif_def (scene k.i) j; total_same Land_spec.Land k j;
  class_same k j 8; class_same k j 10; class_same k j 11; class_same k j 0

let rec (kharif_sum_same @ total) (k : good_case) (n : int) : {u : unit | S.kharif_sum (given k) n = kharif_sum (scene k.i) n} =
  S.kharif_sum_def (given k) n; kharif_sum_def (scene k.i) n;
  if n <= 0 then () else begin kharif_sum_same k (n - 1); kharif_same k (n - 1) end
[@@decreases let n : int = n in if 0 < n then n else 0]

let rec (droughts_same @ total) (k : good_case) (ds : Season_join.drought list) (x : Season_spec.weather) (j : int) (m : int) :
    {u : unit | S.are_droughts ds x (given k) j m = are_droughts ds x (scene k.i) j m} =
  S.are_droughts_def ds x (given k) j m; are_droughts_def ds x (scene k.i) j m;
  match ds with
  | [] -> ()
  | d :: rest ->
    S.is_drought_def d x (given k) j; is_drought_def d x (scene k.i) j;
    S.is_season_def d.season x (given k) j; is_season_def d.season x (scene k.i) j;
    kharif_same k j; kharif_sum_same k 8; droughts_same k rest x (j + 1) m

let (day_same @ total) (k : good_case) (wet : bool) (rain : int iarray) (d : int) :
    {u : unit | S.day (given k) wet rain d = day (scene k.i) wet rain d} =
  let j = Join_spec.year_of d 0 in let q = Join_spec.season_of d j in
  S.day_def (given k) wet rain d; day_def (scene k.i) wet rain d;
  S.day_in_def (given k) wet rain j q d; day_in_def (scene k.i) wet rain j q d; total_same Land_spec.Land k j;
  total_same (Land_spec.Volume (wet, q, Join_spec.column (Spec.wetness (Spec.five rain d)), Spec.at rain d)) k j

let rec (days_same @ total) (k : good_case) (q : int iarray) (wet : bool) (rain : int iarray) (a : int) (m : int) :
    {u : unit | S.holds_days q (given k) wet rain a m = holds_days q (scene k.i) wet rain a m} =
  S.holds_days_def q (given k) wet rain a m; holds_days_def q (scene k.i) wet rain a m;
  if 0 <= a && a < m then begin day_same k wet rain (a + 5); days_same k q wet rain (a + 1) m end else ()
[@@decreases let k : int = a in let m : int = m in if 0 <= k && k < m then m - k else 0]

let rec (gaps_same @ total) (k : good_case) (l : int list) (j : int) (m : int) :
    {u : unit | S.are_gaps l (given k) j m = are_gaps l (scene k.i) j m} =
  S.are_gaps_def l (given k) j m; are_gaps_def l (scene k.i) j m;
  match l with [] -> () | _ :: rest -> class_same k j 0; gaps_same k rest (j + 1) m

(* {1 The contract} *)

let (condition_same @ total) (k : good_case) (c : S.condition) :
    {u : unit | S.holds c (filled k) = S.holds c (bare k.i)} =
  serves_def k; ground_def k; bare_def k.i;
  let e : S.ground = { frame = frame_of k.i.covers; first = 0; cm2 = no_area } in
  filled_def k; with_ground_def k.i (ground k); with_ground_def k.i e; S.holds_def c (filled k); S.holds_def c (with_ground k.i e)

let (dry_same @ total) (k : good_case) (d : S.dry) : {u : unit | S.dry_right (filled k) d = dry_right k.i d} =
  filled_def k; with_ground_def k.i (ground k); given_def k; S.dry_right_def (filled k) d; dry_right_def k.i d;
  let m = S.years_of k.i.covers in years_same k d.years 0 m; droughts_same k d.drought k.i.climate.weather 0 m

let (water_same @ total) (k : good_case) (wet : bool) (w : S.water) :
    {u : unit | S.water_right (filled k) wet w = water_right k.i wet w
      && S.balanced (filled k) w = S.balanced (bare k.i) w} =
  let e : S.ground = { frame = frame_of k.i.covers; first = 0; cm2 = no_area } in
  filled_def k; with_ground_def k.i (ground k); with_ground_def k.i e; bare_def k.i; given_def k;
  S.water_right_def (filled k) wet w; water_right_def k.i wet w;
  S.balanced_def (filled k) w; S.balanced_def (bare k.i) w;
  days_same k w.runoff wet k.i.climate.rain 0 (14 * Iarray.length k.i.climate.et); gaps_same k w.no_data 0 (S.years_of k.i.covers)

(* Soil, slope and the kinds of land use no area. *)
let rec (known_line_same @ total) (k : good_case) (r : int) (col : int) (n : int) :
    {u : unit | S.known_line (given k) r col n = S.known_line (scene k.i) r col n} =
  let a = given k in let b = scene k.i in let c = col + (n - 1) in
  scenes k; S.known_line_def a r col n; S.known_line_def b r col n; S.inside_def a r c; S.inside_def b r c;
  S.soil_known_def a r c; S.soil_known_def b r c; S.slope_known_def a r c; S.slope_known_def b r c;
  if n <= 0 then () else known_line_same k r col (n - 1)
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (known_same @ total) (k : good_case) (row : int) (n : int) (col : int) (width : int) :
    {u : unit | S.known_lines (given k) row n col width = S.known_lines (scene k.i) row n col width} =
  S.known_lines_def (given k) row n col width; S.known_lines_def (scene k.i) row n col width;
  if n <= 0 then () else begin known_line_same k (row + (n - 1)) col width; known_same k row (n - 1) col width end
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (land_fits_same @ total) (k : good_case) (m : int) : {u : unit | S.land_fits (given k) m = land_fits (scene k.i) m} =
  S.land_fits_def (given k) m; land_fits_def (scene k.i) m;
  if m <= 0 then () else begin total_same Land_spec.Land k (m - 1); land_fits_same k (m - 1) end
[@@decreases let m : int = m in if 0 < m then m else 0]
let (land_of_same @ total) (k : good_case) (p : S.spot) :
    {u : unit | S.land_of (given k) p === S.land_of (scene k.i) p && S.inside (given k) p.r p.c = S.inside (scene k.i) p.r p.c} =
  let a = given k in let b = scene k.i in
  scenes k; S.land_of_def a p; S.land_of_def b p; S.land_at_def a p.year p.r p.c; S.land_at_def b p.year p.r p.c;
  S.code_def a p.year p.r p.c; S.code_def b p.year p.r p.c; S.inside_def a p.r p.c; S.inside_def b p.r p.c
let rec (kinds_same @ total) (k : good_case) (m : int) (l : S.spot list) :
    {u : unit | S.kinds (given k) m l = S.kinds (scene k.i) m l} =
  S.kinds_def (given k) m l; S.kinds_def (scene k.i) m l;
  match l with
  | [] -> ()
  | p :: rest -> land_of_same k p; kinds_same k m rest; (match rest with [] -> () | q :: _ -> land_of_same k q)

let (bare_is @ total) (k : good_case) :
    {u : unit | let b = bare k.i in let f = filled k in S.scene_of b === scene k.i && S.scene_of f === given k
        && b.climate === k.i.climate
      && b.covers === k.i.covers && f.climate === k.i.climate && f.covers === k.i.covers} =
  filled_def k; with_ground_def k.i (ground k); with_ground_def k.i { frame = frame_of k.i.covers; first = 0; cm2 = no_area };
  bare_def k.i; given_def k; scene_def k.i

let (water_input_same @ total) (k : good_case) (e : S.extent) : {u : unit | S.water_input (filled k) e = water_input k.i e} =
  bare_is k; S.water_input_def (filled k) e; water_input_def k.i e; known_same k e.row e.height e.col e.width;
  land_fits_same k (S.years_of k.i.covers)

let (no_dry_same @ total) (k : good_case) (l : S.no_dry) : {u : unit | S.lacks_dry (filled k) l = lacks_dry k.i l} =
  bare_is k; S.lacks_dry_def (filled k) l; S.lacks_dry_def (bare k.i) l; lacks_dry_def k.i l;
  match l with
  | Weather -> ()
  | Zone j -> S.zone_of_def (given k) j; zone_of_def (scene k.i) j; total_same Land_spec.Land k j; class_same k j 0

let (no_water_same @ total) (k : good_case) (l : S.no_water) : {u : unit | S.lacks_water (filled k) l = lacks_water k.i l} =
  bare_is k; scenes k; S.lacks_water_def (filled k) l; S.lacks_water_def (bare k.i) l; lacks_water_def k.i l;
  let a = given k in let b = scene k.i in
  match l with
  | Days | Rain | Evaporation -> ()
  | No_soil (r, c) | No_slope (r, c) ->
    S.inside_def a r c; S.inside_def b r c; S.soil_known_def a r c; S.soil_known_def b r c; S.slope_known_def a r c;
        S.slope_known_def b r c
  | Land j -> total_same Land_spec.Land k j
  | Kinds l -> kinds_same k (S.years_of k.i.covers) l

(* Rows of the window have an area in the array when they have one on the ellipsoid. *)
let rec (areas_same @ total) (k : good_case) (row : int) (n : {n : int | n <= 0 || (k.w.row <= row
    && row + n <= k.w.row + k.w.height
    && row <= 1_000_000_000_000 && n <= 40_000)}) :
    {u : unit | S.all_areas (ground k) row n = all_have (frame_of k.i.covers) row n} =
  S.all_areas_def (ground k) row n; all_have_def (frame_of k.i.covers) row n;
  if n <= 0 then () else begin
    let r = row + (n - 1) in
    areas_same k row (n - 1); serves_def k; row_same k r; S.is_area_def (S.ground_at (ground k) r);
    Earth.cm2_is (frame_of k.i.covers) r
  end
[@@decreases let n : int = n in if 0 < n then n else 0]

(* {1 The extent of the figures has the rows of the window} *)

let[@def] framed_by (e : S.extent) : Outline_answer.window =
  { row = e.row; col = e.col; height = e.height; width = e.width; rows = [] }
let (extent_tight @ total) (i : input) (e : {e : S.extent | S.extent_right (bare i) e}) :
    {u : unit | let w = framed_by e in tight (scene i).grid (scene i).region w && w.row = e.row && w.height = e.height} =
  let s = scene i in let w = framed_by e in framed_by_def e; scene_def i; S.extent_right_def (bare i) e;
      tight_def s.grid s.region w; bounded_def w

(* {1 The answer} *)

type tight_case = {k : good_case | Outline_answer.smallest (scene k.i).grid (scene k.i).region k.w}

(* Figures are right for [Source_spec] with the array exactly when they are right for [Grounded_spec], which has none. *)
let (same_figures @ total) (k : tight_case) (f : S.figures) :
    {u : unit | S.right (filled k) (Figures f) = right k.i (Figures f)} =
  let i = filled k in filled_def k; with_ground_def k.i (ground k); S.right_def i (Figures f); right_def k.i (Figures f);
  scenes k; given_def k; serves_def k; ground_def k; S.good_def i; S.good_def (bare k.i);
  condition_same k Names; condition_same k Numbers; condition_same k Years; condition_same k Frames; condition_same k Bytes;
  condition_same k Cells; condition_same k Bins;
  let e = f.extent in S.extent_right_def i e; S.extent_right_def (bare k.i) e; scene_def k.i;
  if S.extent_right (bare k.i) e then begin
    let s = scene k.i in Source_laws.fits_def s k.w; is_tight s.grid s.region k.w; extent_tight k.i e;
    same_rows s.grid s.region k.w (framed_by e); areas_same k e.row e.height
  end else ();
  water_input_same k e;
  (match f.dry with None -> () | Some d -> dry_same k d); (match f.no_dry with None -> () | Some l -> no_dry_same k l);
  (match f.on with None -> () | Some w -> water_same k true w); (match f.off with None -> () | Some w -> water_same k false w);
  (match f.no_water with None -> () | Some l -> no_water_same k l)

(* The answer in the words of [Grounded_spec]. *)
let[@def] seen (a : S.answer) : answer option =
  match a with
  | Figures f -> Some (Figures f)
  | Refused (Not c) -> Some (Refused (Not c))
  | Refused (No_window o) -> Some (Refused (No_window o))
  | Refused (No_area _) -> None

(* What is right with the array is right without it, and no row is refused for its area. *)
let (carried @ total) (k : tight_case)
    (a : {a : S.answer | S.right (filled k) a}) :
    {u : unit | match seen a with Some b -> right k.i b | None -> false} =
  let i = filled k in filled_def k; with_ground_def k.i (ground k);
  seen_def a; S.right_def i a; scenes k; given_def k; serves_def k; ground_def k;
  match a with
  | Refused f ->
    S.refusal_right_def i f;
    (match f with
     | Not c -> let b = Not c in condition_same k c; refusal_right_def k.i b; right_def k.i (Refused b)
     | No_window o -> let b = No_window o in refusal_right_def k.i b; right_def k.i (Refused b)
     | No_area (w, r) -> let s = scene k.i in Source_laws.fits_def s k.w; 
       is_tight s.grid s.region w; is_tight s.grid s.region k.w; same_rows s.grid s.region w k.w; row_same k r;
           Earth.cm2_is (frame_of k.i.covers) r; S.is_area_def (S.ground_at (ground k) r);
       if k.w.row <= r && r < k.w.row + k.w.height then Earth.held k.cm2 (frame_of k.i.covers) k.first (Iarray.length k.cm2)
           (r - k.first) else ())
  | Figures f -> same_figures k f
