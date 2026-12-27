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

(* {1 The stages} *)

let dry (i : input) (h : {h : is_held | h.scene === scene_of i && Iarray.length h.pixels.maps = years_of i.covers}) :
    {o : dry option | match o with None -> true | Some d -> dry_right i d} =
  let maps = h.pixels.maps in let ground = h.pixels.ground in let x = i.climate.weather in
  let r = Pixel_kernel.class_areas maps ground in
  if not r.held || Iarray.length maps < 1 then None
  else begin
    let m : {m : year | m = Iarray.length maps} = ghost_ (Iarray.length maps) in
    let c = Pixel_kernel.crops maps ground r.areas in
    let d = Pixel_kernel.droughts maps ground x r.areas 0 in
    if c.accepted && d.known then begin
      let o = { years = c.of_years; crops = c.figures; drought = d.years } in
      ghost_ (Season_spec.good_weather_def x m; years_same h c.of_years 0 m; droughts_same h x d.years 0 m; dry_right_def i o);
      Some o
    end else None
  end

(* The days have to be those of the maps. *)
let water (i : input) (wet : bool)
    (h : {h : is_held | h.scene === scene_of i && Iarray.length h.pixels.maps = years_of i.covers
      && h.pixels.water_runs_off = wet}) :
    {o : water option | match o with None -> true | Some w -> water_right i wet w && balanced i w} =
  let m = Iarray.length h.pixels.maps in let et = i.climate.et in let rain = i.climate.rain in let f = Iarray.length et in
  if m < 1 || m > 80 || f > 2_800 || 14 * f + 5 > Join_kernel.first_of (m - 1) 3 then None
  else begin
    let a = Land_kernel.water h.pixels rain et in
    if not a.accepted then None
    else begin
      let b = a.balance in
      let w = { no_data = b.no_data; daily_rain = b.rain; runoff = b.runoff; periods = b.periods } in
      ghost_ (Join_laws.order (m - 1); days_same h b.runoff rain m 0 (14 * f); gaps_same h b.no_data 0 m;
              same_itself b.periods; water_right_def i wet w; balanced_def i w);
      Some w
    end
  end

(* {1 The whole way} *)

(* The refusals leave nothing but their reason. Not total: memory can run out, and it stops when
   library code filled an array wrongly. *)
let run (i : input) : {a : answer | right i a} =
  let refused (f : {f : refusal | refusal_right i f}) : {a : answer | right i a} =
    let a = Refused f in ghost_ (right_def i a); a in
  match fault i with
  | Some c -> let f = Not c in ghost_ (refusal_right_def i f); refused f
  | None ->
    let s = scene_of i in
    ghost_ (scene_good i; scene_of_def i);
    match Outline_kernel.outline s.grid s.region with
    | Outline w ->
      ghost_ (Outline_answer.right_def s.grid s.region (Outline w); fits_def s w;
        Outline_answer.window_right_def s.grid s.region w);
      (match without s.ground w.row w.height with
       | Some k -> let f = No_area (w, w.row + k) in ghost_ (refusal_right_def i f); refused f
       | None ->
         let maps = maps s w (years_of s.covers) in
         let ground = areas s.ground w.row w.height in
         let soil = layer Soil s s.soil w in let gradient = layer Gradient s s.slope w in
         let held (water_runs_off : bool) : {h : is_held | h.scene === s && h.pixels.maps === maps && h.pixels.water_runs_off =
           water_runs_off} =
           let pixels : Land_spec.pixels = { maps; ground; soil; gradient; water_runs_off } in
           let h = { scene = s; window = w; pixels } in ghost_ (is_held_def h; pixels_held_def s w pixels); h in
         if Iarray.length maps <> years_of s.covers then wrong ()
         else begin
           let extent = { row = w.row; col = w.col; height = w.height; width = w.width } in
           let a = Figures { extent; dry = dry i (held true); on = water i true (held true); off = water i false (held false) } in
           ghost_ (right_def i a; extent_right_def i extent); a
         end)
    | a -> let f = No_window a in ghost_ (Outline_answer.right_def s.grid s.region a; refusal_right_def i f); refused f
