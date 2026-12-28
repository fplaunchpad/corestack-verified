(* What is refused, in both directions (section 14), and the contract of the whole result. *)
open Bigint
open Area_spec
open Figures_spec
open Laws
open Order
open Weigh
open Maps
open Crops
open Answers
open Plain
open Direct

(* {1 The pixels are on the grid} *)

let rec (along_grid @ total) (s : surface) (u : t) (w : shape) (g : grid) (east : t) (row : {r : t | 0Z <= r && r < g.rows}) (c : {c : t | 0Z <= c}) (rest : {l : pixel list | on_grid g l}) :
    {u' : unit | on_grid g (along s u w g east row c rest)} =
  along_def s u w g east row c rest;
  if c < g.columns && g.left + c * g.wide < east then begin
    along_grid s u w g east row (c + 1Z) rest; on_grid_def g (along s u w g east row c rest)
  end else ()
[@@decreases if c < g.columns then g.columns - c else 0Z]
let rec (down_grid @ total) (s : surface) (u : t) (w : shape) (g : grid) (west : t) (east : t) (south : t) (r : {r : t | 0Z <= r}) : {u' : unit | on_grid g (down s u w g west east south r)} =
  down_def s u w g west east south r; on_grid_def g [];
  if r < g.rows && south < g.top - r * g.high then begin
    down_grid s u w g west east south (r + 1Z); let c = most 0Z ((west - g.left) / g.wide) in most_def 0Z ((west - g.left) / g.wide);
    along_grid s u w g east r c (down s u w g west east south (r + 1Z))
  end else ()
[@@decreases if r < g.rows then g.rows - r else 0Z]
let (pixels_grid @ total) (s : surface) (u : t) (w : shape) (g : grid) : {u' : unit | on_grid g (pixels s u w g)} =
  pixels_def s u w g; on_grid_def g [];
  match shape_box w Nothing with
  | Nothing -> ()
  | Box (west, east, south, north) -> most_def 0Z ((g.top - north) / g.high); down_grid s u w g west east south (most 0Z ((g.top - north) / g.high))

(* {1 Corners out of range} *)

(* More than 180 degrees from the meridian of Greenwich, or more than [north] degrees from the equator. *)
let[@def] beyond (u : t) (north : t) (c : corner) : bool =
  let degree = 100Z * u in c.x > 180Z * degree || c.x < -180Z * degree || c.y > north * degree || c.y < 0Z - north * degree
let[@def] rec ring_beyond (u : t) (north : t) (r : corner list) : t = match r with [] -> 0Z | c :: later -> (if beyond u north c then 1Z else 0Z) + ring_beyond u north later
let[@def] rec part_beyond (u : t) (north : t) (p : corner list list) : t = match p with [] -> 0Z | r :: later -> ring_beyond u north r + part_beyond u north later
let[@def] rec shape_beyond (u : t) (north : t) (w : shape) : t = match w with [] -> 0Z | p :: later -> part_beyond u north p + shape_beyond u north later
let[@def] rec layer_beyond (u : t) (l : polygon list) : t = match l with [] -> 0Z | p :: later -> shape_beyond u 90Z p.parts + layer_beyond u later

let rec (ring_counts @ total) (u : t) (h : t) (r : corner list) : {u' : unit | 0Z <= ring_beyond u h r && (if ring_in u (100Z * h) r then ring_beyond u h r = 0Z else 0Z < ring_beyond u h r)} =
  ring_beyond_def u h r; ring_in_def u (100Z * h) r;
  match r with
  | [] -> ()
  | c :: later -> ring_counts u h later; beyond_def u h c; corner_in_def u (100Z * h) c; let _ : {u' : unit | h * (100Z * u) = 100Z * h * u} = () in ()
let rec (part_counts @ total) (u : t) (h : t) (p : corner list list) : {u' : unit | 0Z <= part_beyond u h p && (if part_in u (100Z * h) p then part_beyond u h p = 0Z else 0Z < part_beyond u h p)} =
  part_beyond_def u h p; part_in_def u (100Z * h) p; match p with [] -> () | r :: later -> ring_counts u h r; part_counts u h later
let rec (shape_counts @ total) (u : t) (h : t) (w : shape) : {u' : unit | 0Z <= shape_beyond u h w && (if shape_in u (100Z * h) w then shape_beyond u h w = 0Z else 0Z < shape_beyond u h w)} =
  shape_beyond_def u h w; shape_in_def u (100Z * h) w; match w with [] -> () | p :: later -> part_counts u h p; shape_counts u h later
let rec (layer_counts @ total) (u : t) (l : polygon list) : {u' : unit | 0Z <= layer_beyond u l && (if layer_in u l then layer_beyond u l = 0Z else 0Z < layer_beyond u l)} =
  layer_beyond_def u l; layer_in_def u l; match l with [] -> () | p :: later -> shape_counts u 90Z p.parts; layer_counts u later

(* {1 Numbers and grids} *)

let[@def] rec too_low (low : t) (l : polygon list) : bool = match l with [] -> false | p :: later -> p.key < low || too_low low later
let[@def] rec too_high (high : t) (l : polygon list) : bool = match l with [] -> false | p :: later -> high < p.key || too_high high later
let rec (numbers_say @ total) (low : t) (high : t) (l : polygon list) : {u : unit | if numbers_in low high l then not (too_low low l || too_high high l) else too_low low l || too_high high l} =
  numbers_in_def low high l; too_low_def low l; too_high_def high l; match l with [] -> () | _ :: later -> numbers_say low high later

let[@def] rec how_many (l : t list) : t = match l with [] -> 0Z | _ :: later -> 1Z + how_many later
let[@def] rec how_many_rows (l : t list list) : t = match l with [] -> 0Z | _ :: later -> 1Z + how_many_rows later
let[@def] rec odd_row (columns : t) (l : t list list) : bool = match l with [] -> false | r :: later -> how_many r <> columns || odd_row columns later
let rec (width_says @ total) (columns : t) (r : t list) : {u : unit | 0Z <= how_many r && (if width_is columns r then how_many r = columns else how_many r <> columns)} =
  width_is_def columns r; how_many_def r; match r with [] -> () | _ :: later -> width_says (columns - 1Z) later
let rec (size_says @ total) (rows : t) (columns : t) (l : t list list) :
    {u : unit | 0Z <= how_many_rows l && (if size_is rows columns l then how_many_rows l = rows && not (odd_row columns l) else how_many_rows l <> rows || odd_row columns l)} =
  size_is_def rows columns l; how_many_rows_def l; odd_row_def columns l; match l with [] -> () | r :: later -> width_says columns r; size_says (rows - 1Z) columns later

(* A grid without a pixel or with a pixel without a size, a unit below 1, or not one value for each pixel. *)
let[@def] broken (m : raster) : bool =
  let g = m.of_grid in g.wide < 1Z || g.high < 1Z || g.rows < 1Z || g.columns < 1Z || m.per < 1Z || how_many_rows m.values <> g.rows || odd_row g.columns m.values
let[@def] rec any_broken (l : raster list) : bool = match l with [] -> false | m :: later -> broken m || any_broken later
let rec (broken_says @ total) (l : raster list) : {u : unit | if all_pixels l then not (any_broken l) else any_broken l} =
  all_pixels_def l; any_broken_def l; match l with [] -> () | m :: later -> broken_says later; broken_def m; has_pixels_def m; size_says m.of_grid.rows m.of_grid.columns m.values

(* The number of maps of land cover whose values are parts of a unit. *)
let[@def] rec with_parts (l : raster list) : t = match l with [] -> 0Z | m :: later -> (if m.per <> 1Z then 1Z else 0Z) + with_parts later
let[@def] no_codes (r : request) : bool = match r with Intensity (_, _, l) -> 0Z < with_parts l | _ -> false
let rec (parts_say @ total) (l : raster list) : {u : unit | 0Z <= with_parts l && (if in_whole_units l then with_parts l = 0Z else 0Z < with_parts l)} =
  with_parts_def l; in_whole_units_def l; match l with [] -> () | _ :: later -> parts_say later

(* A border of the grid is more than 180 or 60 degrees out. *)
let[@def] too_far (u : t) (g : grid) : bool =
  let degree = 100Z * u in
  g.left < -180Z * degree || 180Z * degree < g.left + g.columns * g.wide || 60Z * degree < g.top || g.top - g.rows * g.high < -60Z * degree
let[@def] rec another_grid (g : grid) (l : raster list) : bool =
  match l with
  | [] -> false
  | m :: later ->
    let h = m.of_grid in
    h.left <> g.left || h.top <> g.top || h.wide <> g.wide || h.high <> g.high || h.rows <> g.rows || h.columns <> g.columns || another_grid g later
let rec (another_says @ total) (g : grid) (l : raster list) : {u : unit | if one_grid g l then not (another_grid g l) else another_grid g l} =
  one_grid_def g l; another_grid_def g l; match l with [] -> () | m :: later -> same_grid_def g m.of_grid; another_says g later

(* {1 The refusal of a run} *)

let[@def] bad_number (r : request) (l : polygon list) : bool =
  match r with
  | Yield _ -> too_low (-1Z) l || too_high 10_000Z l
  | Rocks (a, _) -> a < 1Z || 1_000_000_000Z < a || too_low 0Z l || too_high 1_000_000_000Z l
  | Shares | Largest _ | Listed _ | Stage _ | Villages | Mean _ | Intensity _ -> too_low 0Z l || too_high 1_000_000_000Z l
let[@def] bad_fraction (f : fraction) : bool = f.d < 1Z || f.n < 0Z || f.d < f.n
let[@def] bad_limit (r : request) : bool =
  match r with
  | Shares | Rocks _ | Villages -> false
  | Largest f -> bad_fraction f | Listed f -> bad_fraction f | Yield f -> bad_fraction f | Stage f -> bad_fraction f
  | Mean (f, _) -> bad_fraction f | Intensity (f, _, _) -> bad_fraction f
let[@def] maps_of (r : request) : raster list = match r with Mean (_, No_raster) -> [] | Mean (_, Raster m) -> [m] | Intensity (_, _, l) -> l | Shares | Largest _ | Listed _ | Yield _ | Rocks _ | Stage _ | Villages -> []
let[@def] without_map (r : request) : bool = match r with Mean (_, No_raster) -> true | Intensity (_, _, []) -> true | _ -> false
let[@def] in_degrees (i : input) : bool = match i.request with Villages -> (match i.surface with Degrees -> true | Steps -> false) | _ -> false
let[@def] first_too_far (u : t) (l : raster list) : bool = match l with [] -> false | m :: _ -> too_far u m.of_grid
let[@def] grids_differ (l : raster list) : bool = match l with [] -> false | m :: later -> another_grid m.of_grid later

(* The causes in their order: a refusal names the first that holds, and without a refusal none holds. *)
let[@def] refusal_says (i : input) (r : reason option) : bool =
  let maps = maps_of i.request in
  if i.u < 1Z then (match r with Some No_unit -> true | _ -> false)
  else if 0Z < layer_beyond i.u i.layer then (match r with Some Layer_corner -> true | _ -> false)
  else if bad_number i.request i.layer then (match r with Some Bad_number -> true | _ -> false)
  else if bad_limit i.request then (match r with Some Bad_limit -> true | _ -> false)
  else if in_degrees i then (match r with Some No_square_metres -> true | _ -> false)
  else if without_map i.request then (match r with Some No_map -> true | _ -> false)
  else if any_broken maps then (match r with Some No_pixel -> true | _ -> false)
  else if no_codes i.request then (match r with Some Not_codes -> true | _ -> false)
  else if first_too_far i.u maps then (match r with Some Grid_range -> true | _ -> false)
  else if grids_differ maps then (match r with Some Other_grid -> true | _ -> false)
  else (match r with None -> true | _ -> false)

let (limit_says @ total) (r : request) : {u : unit | if is_limit (limit r) then not (bad_limit r) else bad_limit r} =
  limit_def r; bad_limit_def r; is_limit_def (limit r); bad_fraction_def (limit r); zero_def ();
  match r with
  | Shares -> () | Rocks _ -> () | Villages -> () | Largest f -> bad_fraction_def f | Listed f -> bad_fraction_def f | Yield f -> bad_fraction_def f
  | Stage f -> bad_fraction_def f | Mean (f, _) -> bad_fraction_def f | Intensity (f, _, _) -> bad_fraction_def f

let (refusal_right @ total) (i : input) : {u : unit | refusal_says i (refusal i)} =
  refusal_def i; refusal_says_def i (refusal i); layer_counts i.u i.layer; limit_says i.request;
  numbers_right_def i.request i.layer; bad_number_def i.request i.layer; numbers_say (-1Z) 10_000Z i.layer; numbers_say 0Z 1_000_000_000Z i.layer;
  in_degrees_def i; without_map_def i.request; needs_map_def i.request; rasters_def i.request; maps_of_def i.request;
  let maps = maps_of i.request in
  codes_right_def i.request; no_codes_def i.request; parts_say maps;
  any_broken_def maps; first_too_far_def i.u maps; grids_differ_def maps; broken_says maps;
  let more (m : raster) (later : raster list) : {u : unit | (if in_range i.u m.of_grid then not (too_far i.u m.of_grid) else too_far i.u m.of_grid)
      && (if one_grid m.of_grid later then not (another_grid m.of_grid later) else another_grid m.of_grid later)} =
    in_range_def i.u m.of_grid; too_far_def i.u m.of_grid; another_says m.of_grid later in
  match i.request with
  | Mean (_, m) -> (match m with No_raster -> () | Raster m -> more m [])
  | Intensity (_, _, l) -> (match l with [] -> () | m :: later -> more m later)
  | Shares -> () | Largest _ -> () | Listed _ -> () | Yield _ -> () | Rocks _ -> () | Stage _ -> () | Villages -> ()

(* {1 The answer for a shape} *)

(* The figures are those of the calculation that was asked for, on the areas of this shape. For yields, stages and the
   largest single polygon the areas are those of the polygons one by one, each at its place in the list. *)
let[@def] figures_say (i : input) (w : shape) (f : figures) : bool =
  let s = i.surface in let u = i.u in
  match i.request with
  | Shares -> let m = measure s u w i.layer in shares_say s m f
  | Largest enough -> let m = measure s u w i.layer in largest_says s enough m f
  | Listed least -> let m = measure s u w i.layer in listed_says s least m f
  | Yield known -> let m = measure s u w (yield_places 1Z i.layer) in yield_says known i.layer m f
  | Rocks (alluvium, by) ->
    let m = measure s u w i.layer in let single = (match by with Rock -> m | Polygon -> measure s u w (rock_places 1Z i.layer)) in
    rocks_say s alluvium by i.layer m single f
  | Stage enough -> let m = measure s u w (every_place 1Z i.layer) in stage_says s enough i.layer m f
  | Villages -> let m = measure s u w i.layer in area_list_says m f
  | Mean (enough, m) ->
    (match m with
     | No_raster -> false
     | Raster m -> let whole = area s u w in let l = pixels s u w m.of_grid in Maps.mean_says enough m whole l f)
  | Intensity (enough, gap, maps) ->
    (match maps with
     | [] -> false
     | m :: _ ->
       let whole = area s u w in let l = pixels s u w m.of_grid in
       years_say enough gap maps whole l f)

(* [Unsound] says that a predicate fails that lean/Layer.lean proves for every shape in range. *)
let[@def] unsound (i : input) (w : shape) : bool =
  let s = i.surface in let u = i.u in
  match i.request with
  | Shares -> not (sound (measure s u w i.layer)) | Largest _ -> not (sound (measure s u w i.layer)) | Listed _ -> not (sound (measure s u w i.layer))
  | Yield _ -> not (sound (measure s u w (yield_places 1Z i.layer)))
  | Rocks (_, by) -> not (sound (measure s u w i.layer)) || (match by with Rock -> false | Polygon -> not (sound (measure s u w (rock_places 1Z i.layer))))
  | Stage _ -> not (sound (measure s u w (every_place 1Z i.layer)))
  | Villages -> not (sound (measure s u w i.layer))
  | Mean (_, m) -> (match m with No_raster -> false | Raster m -> not (sound_pixels (area s u w) (pixels s u w m.of_grid)))
  | Intensity (_, _, maps) -> (match maps with [] -> false | m :: _ -> not (sound_pixels (area s u w) (pixels s u w m.of_grid)))

let[@def] answer_says (i : input) (w : shape) (a : answer) : bool =
  if 0Z < shape_beyond i.u 60Z w then (match a with Out_of_range -> true | _ -> false)
  else if (area i.surface i.u w).n < 1Z then (match a with No_area -> true | _ -> false)
  else (match a with Figures f -> figures_say i w f | Unsound -> unsound i w | Out_of_range -> false | No_area -> false)

let rec (maps_fit @ total) (g : grid) (l : {l : raster list | all_pixels l && one_grid g l}) : {u : unit | fit g l} =
  all_pixels_def l; one_grid_def g l; fit_def g l; match l with [] -> () | m :: later -> same_grid_def g m.of_grid; maps_fit g later

type accepted = {i : input | match refusal i with None -> true | Some _ -> false}

let (whole_is @ total) (s : surface) (u : t) (w : shape) (layer : polygon list) : {u' : unit | let a = area s u w in let b = (measure s u w layer).whole in a.n = b.n && a.d = b.d} = measure_def s u w layer

let (for_layer_right @ total) (i : accepted) (w : {w : shape | 0Z < (area i.surface i.u w).n}) :
    {u : unit | match for_layer i w with Figures f -> figures_say i w f && figures_plain i w f | Unsound -> unsound i w && not (lean_says i w) | Out_of_range -> false | No_area -> false} =
  let s = i.surface in let u = i.u in
  refusal_def i; for_layer_def i w; unsound_def i w; limit_def i.request; is_limit_def (limit i.request); rasters_def i.request; zero_def (); needs_map_def i.request;
  numbers_right_def i.request i.layer; codes_right_def i.request; lean_says_def i w; maps_in_def i.request;
  match i.request with
  | Shares -> let m = measure s u w i.layer in whole_is s u w i.layer; if sound m then begin shares_right s m; shares_plain_right s m (shares_of s m); about_right i w i.layer; figures_plain_def i w (shares_of s m); figures_say_def i w (shares_of s m) end else ()
  | Largest enough -> let m = measure s u w i.layer in whole_is s u w i.layer; if sound m then begin largest_right s enough m; largest_plain_right s enough m (largest_of s enough m); about_right i w i.layer; figures_plain_def i w (largest_of s enough m); figures_say_def i w (largest_of s enough m) end else ()
  | Listed least -> let m = measure s u w i.layer in whole_is s u w i.layer; if sound m then begin listed_right s least m; list_plain_right s least m; about_right i w i.layer; figures_plain_def i w (list_of s least m); figures_say_def i w (list_of s least m) end else ()
  | Yield known ->
    let l = by_position 0Z 1Z i.layer in let m = measure s u w l in
    yield_places_is 1Z 10_000Z i.layer; whole_is s u w l; measure_comes s u w l;
    if sound m then begin sound_parts m; yield_right known i.layer m; yield_plain_right known i.layer m (yield_of known i.layer m); about_right i w l; figures_plain_def i w (yield_of known i.layer m); figures_say_def i w (yield_of known i.layer m) end else ()
  | Rocks (alluvium, by) ->
    let m = measure s u w i.layer in whole_is s u w i.layer;
    (match by with
     | Rock -> if sound m then begin rocks_right s alluvium by i.layer m m; rocks_plain_right s alluvium by i.layer m m (rocks_of s alluvium by i.layer m m); about_right i w i.layer; figures_plain_def i w (rocks_of s alluvium by i.layer m m); figures_say_def i w (rocks_of s alluvium by i.layer m m) end else ()
     | Polygon ->
       let l = by_position 1Z 1Z i.layer in let single = measure s u w l in rock_places_is 1Z 1_000_000_000Z i.layer; whole_is s u w l;
       if sound m && sound single then begin rocks_right s alluvium by i.layer m single; rocks_plain_right s alluvium by i.layer m single (rocks_of s alluvium by i.layer m single); about_right i w i.layer; about_right i w l; figures_plain_def i w (rocks_of s alluvium by i.layer m single); figures_say_def i w (rocks_of s alluvium by i.layer m single) end else ())
  | Stage enough ->
    let l = by_position 0Z 1Z i.layer in let m = measure s u w l in
    every_place_is 1Z 1_000_000_000Z i.layer; whole_is s u w l;
    if sound m then begin stage_right s enough i.layer m; stage_plain_right s enough i.layer m (stage_of s enough i.layer m); about_right i w l; figures_plain_def i w (stage_of s enough i.layer m); figures_say_def i w (stage_of s enough i.layer m) end else ()
  | Villages ->
    let m = measure s u w i.layer in whole_is s u w i.layer;
    if sound m then begin
      sound_parts m; villages_right m.whole m.each; metres_say m.whole; let f = Villages_are { square_metres = metres m.whole; villages = villages_of m.whole m.each; villages_double = share (minus (total m.each) m.cover) m.whole } in
      total_sign m.whole m.each; at_most_def m.cover (total m.each); rest_says (total m.each) m.cover m.whole;
      area_list_says_def m f; villages_plain_right m f; about_right i w i.layer; figures_plain_def i w f; figures_say_def i w f
    end else ()
  | Mean (_, No_raster) -> ()
  | Mean (enough, Raster m) ->
    all_pixels_def [m]; grids_sound_def i w [m]; about_pixels_right i w m.of_grid; let whole = area s u w in let l = pixels s u w m.of_grid in
    pixels_grid s u w m.of_grid; if sound_pixels whole l then begin sound_below whole l; mean_right enough m whole l; mean_plain_right enough m whole l (mean_of enough m whole l); figures_plain_def i w (mean_of enough m whole l); figures_say_def i w (mean_of enough m whole l) end else ()
  | Intensity (enough, gap, maps) ->
    (match maps with
     | [] -> ()
     | m :: later ->
       let whole = area s u w in let l = pixels s u w m.of_grid in
       all_pixels_def maps; one_grid_def m.of_grid maps; same_grid_def m.of_grid m.of_grid; maps_fit m.of_grid maps;
       pixels_grid s u w m.of_grid; grids_sound_def i w maps; about_pixels_right i w m.of_grid;
       if sound_pixels whole l then begin sound_below whole l; years_right_all enough gap m.of_grid maps whole l; let out = years_of enough gap maps whole l maps in
         years_say_def enough gap maps whole l (Years_are out); from_self maps l; years_plain_right enough gap m.of_grid maps whole l maps out; figures_plain_def i w (Years_are out); figures_say_def i w (Years_are out) end else ())

let (shape_right @ total) (i : accepted) (w : shape) : {u : unit | answer_says i w (for_shape i w) && answer_plain i w (for_shape i w)} =
  for_shape_def i w; answer_says_def i w (for_shape i w); shape_counts i.u 60Z w; refusal_def i;
  let o = { x = 0Z; y = 0Z } in answer_plain_def i w (for_shape i w); far_shape_is i.u 60Z w o; reaches_to_def i.u 60Z o;
  if shape_in i.u 6_000Z w && 0Z < (area i.surface i.u w).n then for_layer_right i w else ()

(* One answer for each shape, in order, each by itself. *)
let[@def] rec answers_say (i : input) (l : shape list) (out : answer list) : bool =
  match l, out with [], [] -> true | w :: later, a :: rest -> answer_says i w a && answers_say i later rest | _ -> false
let[@def] result_says (i : input) (r : result) : bool =
  match r with Refused why -> refusal_says i (Some why) && refusal_plain i (Some why) | Answers out -> refusal_says i None && refusal_plain i None && answers_say i i.shapes out && answers_plain i i.shapes out

let rec (answers_right @ total) (i : accepted) (l : shape list) : {u : unit | answers_say i l (for_shapes i l) && answers_plain i l (for_shapes i l)} =
  for_shapes_def i l; answers_say_def i l (for_shapes i l); answers_plain_def i l (for_shapes i l); match l with [] -> () | w :: later -> shape_right i w; answers_right i later

(* {1 The contract} *)

let (figures @ total) (i : input) : {r : result | result_says i r} =
  ghost_ (refusal_right i); ghost_ (refusal_plain_right i); ghost_ (result_def i);
  match refusal i with
  | Some why -> let r = Refused why in ghost_ (result_says_def i r); r
  | None -> let out = for_shapes i i.shapes in ghost_ (answers_right i i.shapes); let r = Answers out in ghost_ (result_says_def i r); r
