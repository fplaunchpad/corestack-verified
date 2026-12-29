(* From the numbers of the files to the figures of one watershed. *)
open Stages
open Parts
open Shared_whole
open Source_spec
open Source_laws
open Source_layers

(* {1 The input} *)

(* The first condition that does not hold. *)
let (fault @ total) (i : input) : {o : condition option | match o with None -> good i | Some c -> holds c i = false} =
  ghost_ (good_def i);
  if not (holds Names i) then Some Names else if not (holds Numbers i) then Some Numbers
  else if not (holds Years i) then Some Years else if not (holds Frames i) then Some Frames
  else if not (holds Bytes i) then Some Bytes else if not (holds Cells i) then Some Cells
  else if not (holds Bins i) then Some Bins else None

(* What good input means for the scene. *)
let (scene_good @ total) (i : {i : input | good i}) :
    {u : unit | let s = scene_of i in all_whole s.covers && years_from s.covers 2017 && 1 <= years_of s.covers
      && years_of s.covers <= 80
      && Grid_spec.good s.soil.rows && Grid_spec.good s.soil.cols && s.soil.rows.size <= 1_000_000_000_000
        && s.soil.cols.size <= 1_000_000_000_000
      && Grid_spec.good s.slope.rows && Grid_spec.good s.slope.cols && s.slope.rows.size <= 1_000_000_000_000
        && s.slope.cols.size <= 1_000_000_000_000} =
  good_def i; holds_def Numbers i; holds_def Years i; holds_def Bytes i; holds_def Cells i; scene_of_def i;
  let one (s : {s : sheet | frame_exact s.frame && has_cells s}) :
      {u : unit | let l = layer_of s in Grid_spec.good l.rows && Grid_spec.good l.cols && l.rows.size <= 1_000_000_000_000
        && l.cols.size <= 1_000_000_000_000} =
    frame_exact_def s.frame; has_cells_def s; sized_def s; layer_of_def s;
    strip_def (Bigint.neg (Exact.units s.frame.top)) (Exact.units s.frame.high) s.row (Iarray.length s.cells);
    strip_def (Exact.units s.frame.left) (Exact.units s.frame.wide) s.col s.across;
    Grid_spec.good_def (layer_of s).rows; Grid_spec.good_def (layer_of s).cols in
  one i.soil; one i.slope; few_years i.covers 2017; years_of_def i.covers;
  match i.covers with [] -> () | _ :: rest -> years_from_def i.covers 2017; few_years rest 2018

(* {1 The pixels in the arrays} *)

let (code_in @ total) (h : is_held) (j : {j : year | j < Iarray.length h.pixels.maps}) (i : {i : int | 0 <= i
  && i < h.window.height})
    (c : {c : int | 0 <= c && c < h.window.width}) :
    {v : int | let r = h.window.row + i in let k = h.window.col + c in v = code h.scene j r k && (v <> 15) = inside h.scene r k} =
  let s = h.scene in let w = h.window in let x = h.pixels in
  ghost_ (is_held_def h; pixels_held_def s w x; fits_def s w; Outline_answer.window_right_def s.grid s.region w;
    map_at s w s.covers x.maps 0 j; Outline_map.item_def x.maps j; code_def s j (w.row + i) (w.col + c);
    inside_def s (w.row + i) (w.col + c));
  let z : Zone.rows = Iarray.Refined.get x.maps j in
  ghost_ (match cover_of s.covers j with
    | None -> ()
    | Some t ->
      map_held_def s w t z; Outline_map.row_is s.grid s.region t.raster z w.row w.col w.width 0 i; Outline_map.item_def z i;
      let a : Zone.row = Iarray.Refined.get z i in
      Outline_map.cell_is s.grid s.region t.raster a (w.row + i) w.col 0 c;
      Zone.meaning_def (Outline_spec.belongs s.grid s.region (w.row + i) (w.col + c)) (Outline_map.value_at t.raster
        (w.row + i) (w.col + c)));
  let a : Zone.row = Iarray.Refined.get z i in Zone_kernel.get a c

let (soil_in @ total) (h : is_held) (i : {i : int | 0 <= i && i < h.window.height})
    (c : {c : int | 0 <= c && c < h.window.width}) :
    {v : int | v = under h.scene.soil h.scene.grid (h.window.row + i) (h.window.col + c)} =
  let s = h.scene in let w = h.window in let x = h.pixels in
  ghost_ (is_held_def h; pixels_held_def s w x; fits_def s w; Outline_answer.window_right_def s.grid s.region w;
    row_at Soil s x.soil w.row w.height w.col w.width i; cell_at Soil s x.soil i (w.row + i) w.col w.width c;
    wanted_def Soil s (w.row + i) (w.col + c));
  cell x.soil i c

let (gradient_in @ total) (h : is_held) (i : {i : int | 0 <= i && i < h.window.height}) (c : {c : int | 0 <= c
  && c < h.window.width}) :
    {v : int | v = gradient h.scene.bins (under h.scene.slope h.scene.grid (h.window.row + i) (h.window.col + c))} =
  let s = h.scene in let w = h.window in let x = h.pixels in
  ghost_ (is_held_def h; pixels_held_def s w x; fits_def s w; Outline_answer.window_right_def s.grid s.region w;
    row_at Gradient s x.gradient w.row w.height w.col w.width i; cell_at Gradient s x.gradient i (w.row + i) w.col w.width c;
    wanted_def Gradient s (w.row + i) (w.col + c));
  cell x.gradient i c

let (land_in @ total) (h : is_held) (j : {j : year | j < Iarray.length h.pixels.maps}) (i : {i : int | 0 <= i
  && i < h.window.height})
    (c : {c : int | 0 <= c && c < h.window.width}) : {l : Land_spec.land_
      | l === land_at h.scene j (h.window.row + i) (h.window.col + c)} =
  ghost_ (land_at_def h.scene j (h.window.row + i) (h.window.col + c));
  { kind = Land_spec.kind_of (code_in h j i c); soil = soil_in h i c; gradient = gradient_in h i c }

(* {1 What is missing} *)

(* The first year has the pixels that are inside, as each year has. *)
type with_maps = {h : is_held | 1 <= Iarray.length h.pixels.maps && Iarray.length h.pixels.maps <= 80}

let[@def] is_unknown (s : scene) (l : no_water) =
  match l with
  | No_soil (r, c) -> inside s r c && soil_known s r c = false
  | No_slope (r, c) -> inside s r c && slope_known s r c = false
  | Days | Rain | Evaporation | Land _ | Kinds _ -> false

let rec (unknown_in @ total) (h : with_maps) (i : {i : int | 0 <= i && i < h.window.height}) (n : {n : int | 0 <= n
  && n <= h.window.width}) :
    {o : no_water option | match o with None -> known_line h.scene (h.window.row + i) h.window.col n
      | Some l -> is_unknown h.scene l} =
  let s = h.scene in let r = h.window.row + i in
  ghost_ (known_line_def s r h.window.col n);
  if n = 0 then None else begin
    let k = h.window.col + (n - 1) in
    ghost_ (soil_known_def s r k; slope_known_def s r k);
    if code_in h 0 i (n - 1) = 15 then unknown_in h i (n - 1)
    else if Join_kernel.group_of (soil_in h i (n - 1)) < 0 then begin let l = No_soil (r, k) in ghost_ (is_unknown_def s l);
      Some l end
    else if Join_kernel.slope_of (gradient_in h i (n - 1)) < 0
      then begin let l = No_slope (r, k) in ghost_ (is_unknown_def s l); Some l end
    else unknown_in h i (n - 1)
  end
[@@decreases let n : int = n in n]

let rec (unknown @ total) (h : with_maps) (n : {n : int | 0 <= n && n <= h.window.height}) :
    {o : no_water option | match o with None -> known_lines h.scene h.window.row n h.window.col h.window.width
      | Some l -> is_unknown h.scene l} =
  ghost_ (known_lines_def h.scene h.window.row n h.window.col h.window.width; is_held_def h;
    pixels_held_def h.scene h.window h.pixels;
    fits_def h.scene h.window; Outline_answer.window_right_def h.scene.grid h.scene.region h.window);
  if n = 0 then None else match unknown_in h (n - 1) h.window.width with Some l -> Some l | None -> unknown h (n - 1)
[@@decreases let n : int = n in n]

let rec (up @ total) (areas : int iarray) (j : {j : int | 0 <= j && j < 81}) (g : {g : int | 0 <= g && g <= 14}) :
    {t : int | t = Season_spec.up_to areas j g} =
  ghost_ (Season_spec.up_to_def areas j g); if g = 0 then 0 else up areas j (g - 1) + Season_join.class_at areas j g
[@@decreases let g : int = g in g]

(* The last of the first [n] years with more land than the runoff takes, and with more than the crops take. *)
let rec (large_land @ total) (cm2 : (int -> int) @ total) (h : {h : with_maps | weighed cm2 h})
    (areas : {a : int iarray | Pixel_laws.years_hold a h.pixels.maps h.pixels.ground 0
    (Iarray.length h.pixels.maps)}) (n : {n : int | 0 <= n && n <= Iarray.length h.pixels.maps}) :
    {o : int option | match o with None -> land_fits h.scene cm2 n | Some j -> 0 <= j && j < n
      && 2_000_000_000_000 < total Land_spec.Land h.scene cm2 j} =
  ghost_ (land_fits_def h.scene cm2 n);
  if n = 0 then None else begin
    ghost_ (land_held cm2 h areas (n - 1));
    if 2_000_000_000_000 < up areas (n - 1) 13 then Some (n - 1) else large_land cm2 h areas (n - 1)
  end
[@@decreases let n : int = n in n]

let rec (large_zone @ total) (cm2 : (int -> int) @ total) (h : {h : with_maps | weighed cm2 h})
    (areas : {a : int iarray | Pixel_laws.years_hold a h.pixels.maps h.pixels.ground 0
    (Iarray.length h.pixels.maps)}) (n : {n : int | 0 <= n && n <= Iarray.length h.pixels.maps}) :
    {o : int option | match o with None -> true | Some j -> 0 <= j && j < n && 100_000_000_000_000 < zone_of h.scene cm2 j} =
  if n = 0 then None else begin
    ghost_ (land_held cm2 h areas (n - 1));
    if 100_000_000_000_000 < up areas (n - 1) 14 then Some (n - 1) else large_zone cm2 h areas (n - 1)
  end
[@@decreases let n : int = n in n]

(* A place for each combination of class, soil and gradient, in order. Library code finds them, and [are_kinds] checks them. *)
let places (h : with_maps) : spot list =
  let w = h.window in let found = Hashtbl.create 4096 in
  for j = 0 to Iarray.length h.pixels.maps - 1 do for i = 0 to w.height - 1 do for c = 0 to w.width - 1 do
    if 0 <= j && j < Iarray.length h.pixels.maps && 0 <= i && i < w.height && 0 <= c && c < w.width
      && code_in h j i c <> 15 then begin
      let l : Land_spec.land_ = land_in h j i c in
      Hashtbl.replace found (l.kind, l.soil, l.gradient) { year = j; r = w.row + i; c = w.col + c }
    end done done done;
  List.map snd (List.sort compare (List.of_seq (Hashtbl.to_seq found)))

let rec (are_kinds @ total) (h : with_maps)
    (l : spot list) : {b : bool | not b || kinds h.scene (Iarray.length h.pixels.maps) l} =
  ghost_ (kinds_def h.scene (Iarray.length h.pixels.maps) l);
  let w = h.window in let m = Iarray.length h.pixels.maps in
  let (at @ total) (p : spot) : {o : Land_spec.land_ option | match o with None -> true
      | Some l -> 0 <= p.year && p.year < m && inside h.scene p.r p.c && l === land_of h.scene p} =
    ghost_ (land_of_def h.scene p; is_held_def h; pixels_held_def h.scene w h.pixels; fits_def h.scene w;
      Outline_answer.window_right_def h.scene.grid h.scene.region w);
    if 0 <= p.year && p.year < m && w.row <= p.r && p.r < w.row + w.height && w.col <= p.c && p.c < w.col + w.width then begin
      let i = p.r - w.row in let c = p.c - w.col in
      if code_in h p.year i c = 15 then None else Some (land_in h p.year i c)
    end else None in
  match l with
  | [] -> true
  | p :: rest ->
    match at p with
    | None -> false
    | Some a -> (match rest with [] -> true | q :: _ -> (match at q with None -> false | Some b -> Land_tree.before a b))
      && are_kinds h rest

(* {1 The stages} *)

type 'a part = Given of 'a | Missing of no_dry

(* The areas of the classes in each year. *)
type areas = int iarray

let class_areas (h : with_maps) : {a : areas
  | Pixel_laws.years_hold a h.pixels.maps h.pixels.ground 0 (Iarray.length h.pixels.maps)} =
  let r = Pixel_kernel.class_areas h.pixels.maps h.pixels.ground in if r.held then r.areas else wrong ()

let dry (i : input) (cm2 : (int -> int) @ total)
    (h : {h : with_maps | weighed cm2 h && h.scene === scene_of i && Iarray.length h.pixels.maps = years_of i.covers})
    (areas : {a : areas | Pixel_laws.years_hold a h.pixels.maps h.pixels.ground 0 (Iarray.length h.pixels.maps)}) :
    {o : dry part | match o with Missing l -> lacks_dry i cm2 l | Given d -> dry_right i cm2 d} =
  let maps = h.pixels.maps in let ground = h.pixels.ground in let x = i.climate.weather in let m = Iarray.length maps in
  if not (Season_join.weather_is_good x m) then begin let l = Weather in ghost_ (lacks_dry_def i cm2 l); Missing l end
  else match large_zone cm2 h areas m with
  | Some j -> let l = Zone j in ghost_ (lacks_dry_def i cm2 l); Missing l
  | None ->
    let c = Pixel_kernel.crops maps ground areas in
    let d = Pixel_kernel.droughts maps ground x areas 0 in
    if c.accepted && d.known then begin
      let o = { years = c.of_years; crops = c.figures; drought = d.years; compared = d.compared } in
      ghost_ (Season_spec.good_weather_def x m; years_same cm2 h c.of_years 0 m; droughts_same cm2 h x d.years 0 m;
        compared_same cm2 h d.compared 0 m;
        dry_right_def i cm2 o);
      Given o
    end else wrong ()

let (extent_of @ total) (w : window) : {e : extent | e.row = w.row && e.col = w.col && e.height = w.height && e.width = w.width} =
  { row = w.row; col = w.col; height = w.height; width = w.width }

(* What runoff and balance lack, when it is not the number of kinds of land. *)
let (lack @ total) (i : input) (cm2 : (int -> int) @ total)
    (h : {h : with_maps | weighed cm2 h && h.scene === scene_of i && Iarray.length h.pixels.maps = years_of i.covers})
    (areas : {a : areas | Pixel_laws.years_hold a h.pixels.maps h.pixels.ground 0 (Iarray.length h.pixels.maps)}) :
    {o : no_water option | match o with None -> water_input i cm2 (extent_of h.window) | Some l -> lacks_water i cm2 l} =
  let rain = i.climate.rain in let et = i.climate.et in let m = Iarray.length h.pixels.maps in let f = Iarray.length et in
  ghost_ (water_input_def i cm2 (extent_of h.window); Join_laws.order (m - 1); days_fit_def (Iarray.length rain) f m;
    good_rain_def rain;
    good_et_def et; is_held_def h; pixels_held_def h.scene h.window h.pixels; fits_def h.scene h.window;
    Outline_answer.window_right_def h.scene.grid h.scene.region h.window);
  let some (l : {l : no_water | lacks_water i cm2 l}) : {o : no_water option | match o with None -> false
    | Some l -> lacks_water i cm2 l} = Some l in
  if f > 2_800 || Iarray.length rain > 40_000 || 14 * f + 5 > Iarray.length rain || 14 * f + 5 > Join_kernel.first_of (m - 1) 3
  then begin let l = Days in ghost_ (lacks_water_def i cm2 l); some l end
  else if not (Join_kernel.all_within rain (-1) 2_000_000 0)
      then begin let l = Rain in ghost_ (lacks_water_def i cm2 l); some l end
  else if not (Join_kernel.all_within et (-1) 1_000_000_000 0) then begin let l = Evaporation in ghost_ (lacks_water_def i cm2 l);
    some l end
  else match unknown h h.window.height with
  | Some l -> ghost_ (lacks_water_def i cm2 l; is_unknown_def h.scene l); some l
  | None ->
    match large_land cm2 h areas m with
    | Some j -> let l = Land j in ghost_ (lacks_water_def i cm2 l); some l
    | None -> None

let water (i : input) (cm2 : (int -> int) @ total) (wet : bool)
    (h : {h : with_maps | weighed cm2 h && h.scene === scene_of i && Iarray.length h.pixels.maps = years_of i.covers
        && h.pixels.water_runs_off = wet
      && water_input i cm2 (extent_of h.window)}) :
    {o : water option | match o with None -> true | Some w -> water_right i cm2 wet w && balanced i w} =
  let et = i.climate.et in let rain = i.climate.rain in
  ghost_ (water_input_def i cm2 (extent_of h.window);
    days_fit_def (Iarray.length rain) (Iarray.length et) (Iarray.length h.pixels.maps));
  let a = Land_kernel.water h.pixels rain et in
  if not a.accepted then None
  else begin
    let b = a.balance in
    let w = { no_data = b.no_data; daily_rain = b.rain; runoff = b.runoff; periods = b.periods } in
    ghost_ (let m = Iarray.length h.pixels.maps in let f = Iarray.length et in
            Join_laws.order (m - 1); days_same cm2 h b.runoff rain m 0 (14 * f); gaps_same cm2 h b.no_data 0 m;
            same_itself b.periods; water_right_def i cm2 wet w; balanced_def i w);
    Some w
  end

type waters = Both of water * water | Lack of no_water

(* Runoff and balance in both forms. [on] and [off] are the same pixels. *)
let waters (i : input) (cm2 : (int -> int) @ total)
    (on : {h : with_maps | weighed cm2 h && h.scene === scene_of i && Iarray.length h.pixels.maps = years_of i.covers
      && h.pixels.water_runs_off = true})
    (off : {h : with_maps | weighed cm2 h && h.scene === scene_of i && h.window === on.window
        && Iarray.length h.pixels.maps = years_of i.covers
      && h.pixels.water_runs_off = false})
    (areas : {a : areas | Pixel_laws.years_hold a on.pixels.maps on.pixels.ground 0 (Iarray.length on.pixels.maps)}) :
    {o : waters | match o with
      | Both (a, b) -> water_input i cm2 (extent_of on.window) && water_right i cm2 true a && balanced i a
          && water_right i cm2 false b && balanced i b
      | Lack l -> lacks_water i cm2 l} =
  match lack i cm2 on areas with
  | Some l -> Lack l
  | None ->
    match water i cm2 true on with
    | Some a -> (match water i cm2 false off with Some b -> Both (a, b) | None -> wrong ())
    | None ->
      let l = places on in
      if longer l 1_000_000 && are_kinds on l
          then begin let l = Kinds l in ghost_ (lacks_water_def i cm2 l); Lack l end else wrong ()

(* {1 The whole way} *)

(* The figures of good input in the smallest window of its outline, with [ground] for the areas of its rows. Not total: memory can
   run out, and it stops when library code filled an array wrongly. *)
let figures (i : {i : input | good i}) (cm2 : (int -> int) @ total)
    (w : {w : window | let s = scene_of i in Outline_answer.window_right s.grid s.region w
        && Outline_answer.smallest s.grid s.region w})
    (ground : {a : Zone.areas | ground_held cm2 a w.row w.height}) :
    {f : figures | figures_right i cm2 f && f.extent.row = w.row && f.extent.height = w.height} =
  let s = scene_of i in
  ghost_ (scene_good i; scene_of_def i; fits_def s w; Outline_answer.window_right_def s.grid s.region w);
  let maps = maps s w (years_of s.covers) in
  let soil = layer Soil s s.soil w in let gradient = layer Gradient s s.slope w in
  let held (water_runs_off : bool) : {h : is_held | weighed cm2 h && h.scene === s && h.window === w && h.pixels.maps === maps
    && h.pixels.ground === ground && h.pixels.water_runs_off = water_runs_off} =
    let pixels : Land_spec.pixels = { maps; ground; soil; gradient; water_runs_off } in
    let h = { scene = s; window = w; pixels } in ghost_ (is_held_def h; weighed_def cm2 h; pixels_held_def s w pixels); h in
  if Iarray.length maps <> years_of s.covers then wrong ()
  else begin
    let extent = extent_of w in let on = held true in let areas = class_areas on in
    let dry = dry i cm2 on areas in let waters = waters i cm2 on (held false) areas in
    let f = {
      extent;
      dry = (match dry with Given d -> Some d | Missing _ -> None);
      no_dry = (match dry with Given _ -> None | Missing l -> Some l);
      on = (match waters with Both (a, _) -> Some a | Lack _ -> None);
      off = (match waters with Both (_, b) -> Some b | Lack _ -> None);
      no_water = (match waters with Both _ -> None | Lack l -> Some l) } in
    ghost_ (figures_right_def i cm2 f; extent_right_def i extent; Outline_answer.smallest_def s.grid s.region w;
      Outline_answer.smallest_def s.grid s.region { row = w.row; col = w.col; height = w.height; width = w.width; rows = [] });
    f
  end

(* The refusals leave nothing but their reason. *)
let run (i : input) : {a : answer | right i a} =
  let refused (f : {f : refusal | refusal_right i f}) : {a : answer | right i a} =
    let a = Refused f in ghost_ (right_def i a); a in
  match fault i with
  | Some c -> let f = Not c in ghost_ (refusal_right_def i f); refused f
  | None ->
    let s = scene_of i in let g = i.ground in let at = ground_at g in
    match Outline_kernel.outline s.grid s.region with
    | Outline w ->
      ghost_ (Outline_answer.right_def s.grid s.region (Outline w); Outline_answer.window_right_def s.grid s.region w);
      (match without g w.row w.height with
       | Some k -> let f = No_area (w, w.row + k) in ghost_ (refusal_right_def i f); refused f
       | None ->
         let (value @ total) (k : {k : int | 0 <= k && k < w.height}) : {v : int | v = at (w.row + k)} = area_of g (w.row + k) in
         let a = Figures (figures i at w (areas at w.row w.height value)) in ghost_ (right_def i a); a)
    | a -> let f = No_window a in ghost_ (Outline_answer.right_def s.grid s.region a; refusal_right_def i f); refused f
