(* The figures and the refusals once more, from the input itself: which surface, which polygons, which corners and which
   numbers. [plain.ml] says what a figure is when the areas are given. This file says which areas they are, by [area] and
   [shared] of area_spec.ml, whose values lean/Results.lean proves. *)
open Bigint
open Area_spec
open Figures_spec
open Laws
open Order
open Weigh
open Maps
open Plain

(* {1 The parts that count} *)

let[@def] rec followed (a : shape) (b : shape) : shape = match a with [] -> b | p :: later -> p :: followed later b
(* All parts of the polygons with the number [k], and all parts of all polygons with a number above 0. *)
let[@def] rec parts_of (k : t) (layer : polygon list) : shape = match layer with [] -> [] | p :: later -> if p.key = k then followed p.parts (parts_of k later) else parts_of k later
let[@def] rec counted_parts (layer : polygon list) : shape = match layer with [] -> [] | p :: later -> if 1Z <= p.key then followed p.parts (counted_parts later) else counted_parts later

let[@def] rec is_met (k : t) (l : met list) : bool = match l with [] -> false | m :: later -> m.of_key = k || is_met k later
(* Each key that is met has a number above 0, and its area is what the shape shares with the parts of that number. *)
let[@def] rec mets_from (s : surface) (u : t) (w : shape) (layer : polygon list) (l : met list) : bool =
  match l with
  | [] -> true
  | m :: later -> let a = shared s u w (parts_of m.of_key layer) in 1Z <= m.of_key && m.amount.n = a.n && m.amount.d = a.d && mets_from s u w layer later
(* No polygon with a number is left out when its number shares an area above 0. *)
let[@def] rec none_missing (s : surface) (u : t) (w : shape) (layer : polygon list) (l : met list) (part : polygon list) : bool =
  match part with [] -> true | p :: later -> (p.key < 1Z || (shared s u w (parts_of p.key layer)).n <= 0Z || is_met p.key l) && none_missing s u w layer l later
(* The areas [m] are those of the shape [w] and of the polygons [layer], on the surface that the input names. *)
let[@def] about (i : input) (w : shape) (layer : polygon list) (m : measure) : bool =
  let whole = area i.surface i.u w in let cover = shared i.surface i.u w (counted_parts layer) in
  m.whole.n = whole.n && m.whole.d = whole.d && m.cover.n = cover.n && m.cover.d = cover.d && mets_from i.surface i.u w layer m.each && none_missing i.surface i.u w layer m.each layer

(* {2 Boxes}  A polygon whose box does not meet that of the shape can be passed over: no part of it is near. *)

let[@def] within_box (a : box) (b : box) : bool =
  match a with Nothing -> true | Box (w, e, s, n) -> (match b with Nothing -> false | Box (w2, e2, s2, n2) -> w2 <= w && e <= e2 && s2 <= s && n <= n2)
let rec (ring_grows @ total) (r : corner list) (a : box) (b : {b : box | within_box a b}) : {u : unit | within_box (ring_box r a) (ring_box r b) && within_box b (ring_box r b)} =
  ring_box_def r a; ring_box_def r b; within_box_def a b; within_box_def b b;
  match r with
  | [] -> ()
  | c :: later ->
    ring_grows later a b; let x = ring_box later a in let y = ring_box later b in with_corner_def c x; with_corner_def c y;
    within_box_def x y; within_box_def b y; within_box_def (with_corner c x) (with_corner c y); within_box_def b (with_corner c y);
    (match y with Nothing -> () | Box (w, e, s, n) -> least_def c.x w; most_def c.x e; least_def c.y s; most_def c.y n);
    (match x with Nothing -> () | Box (w, e, s, n) -> least_def c.x w; most_def c.x e; least_def c.y s; most_def c.y n)
let (within_through @ total) (a : box) (b : {b : box | within_box a b}) (c : {c : box | within_box b c}) : {u : unit | within_box a c} = within_box_def a b; within_box_def b c; within_box_def a c
let rec (part_grows @ total) (p : corner list list) (a : box) (b : {b : box | within_box a b}) : {u : unit | within_box (part_box p a) (part_box p b) && within_box b (part_box p b)} =
  part_box_def p a; part_box_def p b; within_box_def b b;
  match p with [] -> () | r :: later -> part_grows later a b; ring_grows r (part_box later a) (part_box later b); within_through b (part_box later b) (part_box p b)
let (apart_within @ total) (b : box) (y : {y : box | apart b y}) (x : {x : box | within_box x y}) : {u : unit | apart b x} = apart_def b y; apart_def b x; within_box_def x y
let rec (near_none @ total) (b : box) (l : {l : shape | apart b (shape_box l Nothing)}) : {u : unit | near b l === []} =
  near_def b l; shape_box_def l Nothing;
  match l with
  | [] -> ()
  | p :: later ->
    let rest = shape_box later Nothing in within_box_def Nothing rest; part_grows p Nothing rest;
    apart_within b (shape_box l Nothing) (part_box p Nothing); apart_within b (shape_box l Nothing) rest; near_none b later

let rec (near_joined @ total) (b : box) (a : shape) (c : shape) (d : {d : shape | near b c === near b d}) : {u : unit | near b (joined a c) === near b (followed a d)} =
  joined_def a c; followed_def a d; near_def b (joined a c); near_def b (followed a d); match a with [] -> () | _ :: later -> near_joined b later c d
let rec (near_followed @ total) (b : box) (a : {a : shape | near b a === []}) (d : shape) : {u : unit | near b (followed a d) === near b d} =
  near_def b a; followed_def a d; near_def b (followed a d); match a with [] -> () | _ :: later -> near_followed b later d
let rec (near_counted @ total) (b : box) (layer : polygon list) : {u : unit | near b (all_regions (around b layer)) === near b (counted_parts layer)} =
  around_def b layer; all_regions_def (around b layer); counted_parts_def layer;
  match layer with
  | [] -> ()
  | p :: later ->
    near_counted b later;
    if p.key <= 0Z then () else if apart b (shape_box p.parts Nothing) then begin near_none b p.parts; near_followed b p.parts (counted_parts later) end
    else near_joined b p.parts (all_regions (around b later)) (counted_parts later)
let rec (near_parts @ total) (b : box) (k : {k : t | 1Z <= k}) (layer : polygon list) : {u : unit | near b (region k (around b layer)) === near b (parts_of k layer)} =
  around_def b layer; region_def k (around b layer); parts_of_def k layer;
  match layer with
  | [] -> ()
  | p :: later ->
    near_parts b k later;
    if p.key <= 0Z then () else if apart b (shape_box p.parts Nothing) then (if p.key = k then begin near_none b p.parts; near_followed b p.parts (parts_of k later) end else ())
    else if p.key = k then near_joined b p.parts (region k (around b later)) (parts_of k later) else ()
let (shared_near @ total) (s : surface) (u : t) (w : shape) (a : shape) (b : {b : shape | near (shape_box w Nothing) a === near (shape_box w Nothing) b}) : {u' : unit | shared s u w a === shared s u w b} =
  shared_def s u w a; shared_def s u w b

(* {2 The areas are about the input} *)

let rec (mets_right @ total) (s : surface) (u : t) (w : shape) (layer : polygon list) (cover : fraction) (last : {l : t | 0Z <= l}) (wanted : t list)
    (l : {l : met list | l === amounts s u w (around (shape_box w Nothing) layer) wanted && each_sound cover last l}) : {u' : unit | mets_from s u w layer l} =
  let near = around (shape_box w Nothing) layer in amounts_def s u w near wanted; mets_from_def s u w layer l; each_sound_def cover last l;
  match wanted with
  | [] -> ()
  | k :: later ->
    let rest = amounts s u w near later in
    if 0Z < (shared s u w (region k near)).n then begin near_parts (shape_box w Nothing) k layer; shared_near s u w (region k near) (parts_of k layer); mets_right s u w layer cover k later rest end
    else mets_right s u w layer cover last later rest

let[@def] rec among_keys (k : t) (l : t list) : bool = match l with [] -> false | j :: later -> j = k || among_keys k later
let rec (with_key_has @ total) (k : t) (j : t) (l : t list) : {u : unit | among_keys k (with_key k l) && (not (among_keys j l) || among_keys j (with_key k l))} =
  with_key_def k l; among_keys_def k l; among_keys_def j l; among_keys_def k (with_key k l); among_keys_def j (with_key k l); match l with [] -> among_keys_def j [] | _ :: later -> with_key_has k j later
(* A key has no parts, or it is among the keys. *)
let rec (keys_have @ total) (k : t) (layer : polygon list) : {u : unit | among_keys k (keys layer) || region k layer === []} =
  keys_def layer; region_def k layer; match layer with [] -> () | p :: later -> keys_have k later; with_key_has p.key k (keys later)
let rec (amounts_have @ total) (s : surface) (u : t) (w : shape) (layer : polygon list) (k : {k : t | 0Z < (shared s u w (region k layer)).n}) (wanted : {l : t list | among_keys k l}) : {u' : unit | is_met k (amounts s u w layer wanted)} =
  amounts_def s u w layer wanted; among_keys_def k wanted; is_met_def k (amounts s u w layer wanted);
  match wanted with [] -> () | j :: later -> if j = k then () else amounts_have s u w layer k later
let (nothing_shared @ total) (s : surface) (u : t) (w : shape) : {u' : unit | (shared s u w []).n = 0Z} =
  shared_def s u w []; near_def (shape_box w Nothing) []; shape_box_def [] Nothing; zero_def ()
let rec (missing_right @ total) (s : surface) (u : t) (w : shape) (layer : polygon list) (l : {l : met list | let near = around (shape_box w Nothing) layer in l === amounts s u w near (keys near)}) (part : polygon list) :
    {u' : unit | none_missing s u w layer l part} =
  none_missing_def s u w layer l part;
  match part with
  | [] -> ()
  | p :: later ->
    missing_right s u w layer l later;
    if 1Z <= p.key then begin
      let near = around (shape_box w Nothing) layer in let r = region p.key near in
      near_parts (shape_box w Nothing) p.key layer; shared_near s u w r (parts_of p.key layer); keys_have p.key near; nothing_shared s u w;
      if 0Z < (shared s u w r).n then amounts_have s u w near p.key (keys near) else ()
    end else ()

let (about_right @ total) (i : input) (w : shape) (layer : {l : polygon list | sound (measure i.surface i.u w l)}) : {u : unit | about i w layer (measure i.surface i.u w layer)} =
  let s = i.surface in let u = i.u in let m = measure s u w layer in let near = around (shape_box w Nothing) layer in
  measure_def s u w layer; about_def i w layer m; sound_def m; near_counted (shape_box w Nothing) layer; shared_near s u w (all_regions near) (counted_parts layer);
  mets_right s u w layer m.cover 0Z (keys near) m.each; missing_right s u w layer m.each layer

(* {1 The pixels}  Row 0 lies along the northern border and column 0 along the western one. That no pixel with a shared
   area is left out is [pixels_ok] in Lean. *)

let[@def] cell_of (g : grid) (row : t) (column : t) : shape =
  let west = g.left + g.wide * column in let east = west + g.wide in let south = g.top - g.high * (row + 1Z) in let north = south + g.high in
  [[[{ x = west; y = south }; { x = east; y = south }; { x = east; y = north }; { x = west; y = north }]]]
let[@def] rec pixels_from (s : surface) (u : t) (w : shape) (g : grid) (l : pixel list) : bool =
  match l with
  | [] -> true
  | p :: later -> let a = shared s u w (cell_of g p.row p.column) in p.inside_it.n = a.n && p.inside_it.d = a.d && pixels_from s u w g later
let[@def] about_pixels (i : input) (w : shape) (g : grid) (whole : fraction) (l : pixel list) : bool =
  let a = area i.surface i.u w in whole.n = a.n && whole.d = a.d && pixels_from i.surface i.u w g l

let (cell_is @ total) (g : grid) (row : t) (column : t) : {u : unit | rectangle g row column === cell_of g row column} =
  rectangle_def g row column; cell_of_def g row column; let _ : {u : unit | g.high * (row + 1Z) = row * g.high + g.high && g.wide * column = column * g.wide} = () in ()
let rec (along_from @ total) (s : surface) (u : t) (w : shape) (g : grid) (east : t) (row : t) (c : t) (rest : {l : pixel list | pixels_from s u w g l}) : {u' : unit | pixels_from s u w g (along s u w g east row c rest)} =
  along_def s u w g east row c rest;
  if c < g.columns && g.left + c * g.wide < east then begin along_from s u w g east row (c + 1Z) rest; cell_is g row c; pixels_from_def s u w g (along s u w g east row c rest) end else ()
[@@decreases if c < g.columns then g.columns - c else 0Z]
let rec (down_from @ total) (s : surface) (u : t) (w : shape) (g : grid) (west : t) (east : t) (south : t) (r : t) : {u' : unit | pixels_from s u w g (down s u w g west east south r)} =
  down_def s u w g west east south r; pixels_from_def s u w g [];
  if r < g.rows && south < g.top - r * g.high then begin
    down_from s u w g west east south (r + 1Z); along_from s u w g east r (most 0Z ((west - g.left) / g.wide)) (down s u w g west east south (r + 1Z)) end else ()
[@@decreases if r < g.rows then g.rows - r else 0Z]
let (about_pixels_right @ total) (i : input) (w : shape) (g : grid) : {u : unit | about_pixels i w g (area i.surface i.u w) (pixels i.surface i.u w g)} =
  let s = i.surface in let u = i.u in pixels_def s u w g; pixels_from_def s u w g []; about_pixels_def i w g (area s u w) (pixels s u w g);
  match shape_box w Nothing with Nothing -> () | Box (west, east, south, north) -> down_from s u w g west east south (most 0Z ((g.top - north) / g.high))

(* {1 The figures of a shape} *)

let[@def] first_map (r : request) : raster option = match r with Mean (_, Raster m) -> Some m | Intensity (_, _, m :: _) -> Some m | _ -> None

(* Each calculation on its areas. The numbers of the polygons are keys, or for a yield, for a stage and for the largest single
   polygon their places in the list: of the polygons with a yield, of all, and of those with a rock. *)
let[@def] figures_plain (i : input) (w : shape) (f : figures) : bool =
  let s = i.surface in let u = i.u in let layer = i.layer in
  match i.request with
  | Shares -> let m = measure s u w layer in about i w layer m && shares_plain s m f
  | Largest enough -> let m = measure s u w layer in about i w layer m && largest_plain s enough m f
  | Listed least -> let m = measure s u w layer in about i w layer m && list_plain s least m f
  | Villages -> let m = measure s u w layer in about i w layer m && villages_plain m f
  | Yield known -> let one = yield_places 1Z layer in let m = measure s u w one in about i w one m && yield_plain known layer m f
  | Stage enough -> let one = every_place 1Z layer in let m = measure s u w one in about i w one m && stage_plain s enough layer m f
  | Rocks (alluvium, Rock) -> let m = measure s u w layer in about i w layer m && rocks_plain s alluvium Rock layer m m f
  | Rocks (alluvium, Polygon) ->
    let one = rock_places 1Z layer in let m = measure s u w layer in let single = measure s u w one in
    about i w layer m && about i w one single && rocks_plain s alluvium Polygon layer m single f
  | Mean (enough, r) ->
    (match r with No_raster -> false | Raster m -> let whole = area s u w in let l = pixels s u w m.of_grid in about_pixels i w m.of_grid whole l && mean_plain enough m whole l f)
  | Intensity (enough, gap, maps) ->
    (match maps, f with
     | m :: _, Years_are out -> let whole = area s u w in let l = pixels s u w m.of_grid in about_pixels i w m.of_grid whole l && years_plain enough gap maps whole l maps out
     | _ -> false)

(* What Lean proves for every shape in range and every layer ([measures_are_sound]) and grid ([pixels_are_sound]). *)
let[@def] rec grids_sound (i : input) (w : shape) (l : raster list) : bool =
  match l with [] -> true | m :: later -> sound_pixels (area i.surface i.u w) (pixels i.surface i.u w m.of_grid) && grids_sound i w later
let[@def] maps_in (r : request) : raster list = match r with Mean (_, Raster m) -> [m] | Intensity (_, _, l) -> l | _ -> []
let[@def] lean_says (i : input) (w : shape) : bool =
  let s = i.surface in let u = i.u in
  sound (measure s u w i.layer) && sound (measure s u w (yield_places 1Z i.layer)) && sound (measure s u w (every_place 1Z i.layer)) && sound (measure s u w (rock_places 1Z i.layer))
  && grids_sound i w (maps_in i.request)

(* {1 The corners}  The farthest corner from the meridian of Greenwich and from the equator, in units and without a sign. *)

let[@def] far (a : t) (b : t) : t = let a = if a < 0Z then 0Z - a else a in if a < b then b else a
let[@def] rec far_ring (r : corner list) (m : corner) : corner = match r with [] -> m | c :: later -> let m = far_ring later m in { x = far c.x m.x; y = far c.y m.y }
let[@def] rec far_part (p : corner list list) (m : corner) : corner = match p with [] -> m | r :: later -> far_ring r (far_part later m)
let[@def] rec far_shape (w : shape) (m : corner) : corner = match w with [] -> m | p :: later -> far_part p (far_shape later m)
let[@def] rec far_layer (l : polygon list) (m : corner) : corner = match l with [] -> m | p :: later -> far_shape p.parts (far_layer later m)
(* No corner lies beyond 180 degrees and [north] degrees. *)
let[@def] reaches_to (u : t) (north : t) (m : corner) : bool = m.x <= 180Z * (100Z * u) && m.y <= north * (100Z * u)

let rec (far_ring_is @ total) (u : t) (h : t) (r : corner list) (m : corner) : {u' : unit | if ring_in u (100Z * h) r && reaches_to u h m then reaches_to u h (far_ring r m) else not (reaches_to u h (far_ring r m))} =
  far_ring_def r m; ring_in_def u (100Z * h) r; reaches_to_def u h m; reaches_to_def u h (far_ring r m);
  match r with
  | [] -> ()
  | c :: later -> let n = far_ring later m in far_ring_is u h later m; reaches_to_def u h n; corner_in_def u (100Z * h) c; far_def c.x n.x; far_def c.y n.y; let _ : {u' : unit | h * (100Z * u) = 100Z * h * u} = () in ()
let rec (far_part_is @ total) (u : t) (h : t) (p : corner list list) (m : corner) : {u' : unit | if part_in u (100Z * h) p && reaches_to u h m then reaches_to u h (far_part p m) else not (reaches_to u h (far_part p m))} =
  far_part_def p m; part_in_def u (100Z * h) p; match p with [] -> () | r :: later -> far_part_is u h later m; far_ring_is u h r (far_part later m)
let rec (far_shape_is @ total) (u : t) (h : t) (w : shape) (m : corner) : {u' : unit | if shape_in u (100Z * h) w && reaches_to u h m then reaches_to u h (far_shape w m) else not (reaches_to u h (far_shape w m))} =
  far_shape_def w m; shape_in_def u (100Z * h) w; match w with [] -> () | p :: later -> far_shape_is u h later m; far_part_is u h p (far_shape later m)
let rec (far_layer_is @ total) (u : t) (l : polygon list) (m : corner) : {u' : unit | if layer_in u l && reaches_to u 90Z m then reaches_to u 90Z (far_layer l m) else not (reaches_to u 90Z (far_layer l m))} =
  far_layer_def l m; layer_in_def u l; match l with [] -> () | p :: later -> far_layer_is u later m; far_shape_is u 90Z p.parts (far_layer later m)

(* {1 The answer for a shape} *)

(* A shape beyond 180 or 60 degrees is refused, on both surfaces; of the others one without an area; every other one has its
   figures. [Unsound] would need that something fails that Lean proves. *)
let[@def] answer_plain (i : input) (w : shape) (a : answer) : bool =
  let beyond = not (reaches_to i.u 60Z (far_shape w { x = 0Z; y = 0Z })) in let empty = not (0Z < (area i.surface i.u w).n) in
  match a with
  | Out_of_range -> beyond
  | No_area -> not beyond && empty
  | Figures f -> not beyond && not empty && figures_plain i w f
  | Unsound -> not beyond && not empty && not (lean_says i w)
let[@def] rec answers_plain (i : input) (l : shape list) (out : answer list) : bool =
  match l, out with [], [] -> true | w :: l, a :: out -> answer_plain i w a && answers_plain i l out | _ -> false

(* {1 The refusal of a run} *)

let[@def] rec entries (l : t list) : t = match l with [] -> 0Z | _ :: later -> 1Z + entries later
let[@def] rec lines_of_map (l : t list list) : t = match l with [] -> 0Z | _ :: later -> 1Z + lines_of_map later
let[@def] rec all_long (columns : t) (l : t list list) : bool = match l with [] -> true | r :: later -> entries r = columns && all_long columns later
let[@def] map_whole (m : raster) : bool =
  let g = m.of_grid in 1Z <= g.wide && 1Z <= g.high && 1Z <= g.rows && 1Z <= g.columns && 1Z <= m.per && lines_of_map m.values = g.rows && all_long g.columns m.values
let[@def] rec maps_whole (l : raster list) : bool = match l with [] -> true | m :: later -> map_whole m && maps_whole later
let[@def] rec all_codes (l : raster list) : bool = match l with [] -> true | m :: later -> not (m.per < 1Z) && not (1Z < m.per) && all_codes later
(* The four borders of a grid, without a sign. *)
let[@def] grid_reaches (u : t) (g : grid) : bool = reaches_to u 60Z { x = far g.left (far (g.left + g.wide * g.columns) 0Z); y = far g.top (far (g.top - g.high * g.rows) 0Z) }
let[@def] numbers_of (g : grid) : t list = [g.left; g.top; g.wide; g.high; g.rows; g.columns]
let[@def] rec equal_all (a : t list) (b : t list) : bool = match a, b with [], [] -> true | x :: a, y :: b -> not (x < y) && not (y < x) && equal_all a b | _ -> false
let[@def] rec grids_equal (g : grid) (l : raster list) : bool = match l with [] -> true | m :: later -> equal_all (numbers_of g) (numbers_of m.of_grid) && grids_equal g later

(* The input is free of the cause. *)
let[@def] free_of (i : input) (c : reason) : bool =
  let maps = maps_in i.request in
  match c with
  | No_unit -> 0Z < i.u
  | Layer_corner -> reaches_to i.u 90Z (far_layer i.layer { x = 0Z; y = 0Z })
  | Bad_number -> numbers_fit i.request i.layer
  | Bad_limit -> limit_fits i.request
  | No_square_metres -> (match i.request, i.surface with Villages, Degrees -> false | _ -> true)
  | No_map -> (match i.request, maps with Mean _, [] -> false | Intensity _, [] -> false | _ -> true)
  | No_pixel -> maps_whole maps
  | Not_codes -> (match i.request with Intensity _ -> all_codes maps | _ -> true)
  | Grid_range -> (match maps with [] -> true | m :: _ -> grid_reaches i.u m.of_grid)
  | Other_grid -> (match maps with [] -> true | m :: later -> grids_equal m.of_grid later)
let[@def] in_turn (_ : unit) : reason list = [No_unit; Layer_corner; Bad_number; Bad_limit; No_square_metres; No_map; No_pixel; Not_codes; Grid_range; Other_grid]
let[@def] is_reason (a : reason) (b : reason) : bool =
  match a, b with
  | No_unit, No_unit -> true | Layer_corner, Layer_corner -> true | Bad_number, Bad_number -> true | Bad_limit, Bad_limit -> true | No_square_metres, No_square_metres -> true | No_map, No_map -> true
  | No_pixel, No_pixel -> true | Not_codes, Not_codes -> true | Grid_range, Grid_range -> true | Other_grid, Other_grid -> true | _ -> false
(* The cause that is named is the first of which the input is not free, and without a refusal it is free of all. *)
let[@def] rec refused_for (i : input) (l : reason list) (r : reason option) : bool =
  match l with
  | [] -> (match r with None -> true | Some _ -> false)
  | c :: later -> if free_of i c then refused_for i later r else (match r with None -> false | Some x -> is_reason x c)
let[@def] refusal_plain (i : input) (r : reason option) : bool = refused_for i (in_turn ()) r

let rec (entries_is @ total) (columns : t) (r : t list) : {u : unit | 0Z <= entries r && (if width_is columns r then entries r = columns else entries r <> columns)} =
  width_is_def columns r; entries_def r; match r with [] -> () | _ :: later -> entries_is (columns - 1Z) later
let rec (lines_is @ total) (rows : t) (columns : t) (l : t list list) : {u : unit | 0Z <= lines_of_map l && (if size_is rows columns l then lines_of_map l = rows && all_long columns l else not (lines_of_map l = rows && all_long columns l))} =
  size_is_def rows columns l; lines_of_map_def l; all_long_def columns l; match l with [] -> () | r :: later -> entries_is columns r; lines_is (rows - 1Z) columns later
let rec (whole_maps_is @ total) (l : raster list) : {u : unit | if all_pixels l then maps_whole l else not (maps_whole l)} =
  all_pixels_def l; maps_whole_def l; match l with [] -> () | m :: later -> whole_maps_is later; has_pixels_def m; map_whole_def m; lines_is m.of_grid.rows m.of_grid.columns m.values
let rec (codes_is @ total) (l : raster list) : {u : unit | if in_whole_units l then all_codes l else not (all_codes l)} = in_whole_units_def l; all_codes_def l; match l with [] -> () | _ :: later -> codes_is later
let (grid_reaches_is @ total) (u : {u : t | 0Z < u}) (m : {m : raster | has_pixels m}) : {u' : unit | if in_range u m.of_grid then grid_reaches u m.of_grid else not (grid_reaches u m.of_grid)} =
  let g = m.of_grid in has_pixels_def m; in_range_def u g; grid_reaches_def u g; above_0 g.columns g.wide; above_0 g.rows g.high; let e = g.left + g.wide * g.columns in let s = g.top - g.high * g.rows in
  far_def e 0Z; far_def g.left (far e 0Z); far_def s 0Z; far_def g.top (far s 0Z); reaches_to_def u 60Z { x = far g.left (far e 0Z); y = far g.top (far s 0Z) }
let rec (grids_is @ total) (g : grid) (l : raster list) : {u : unit | if one_grid g l then grids_equal g l else not (grids_equal g l)} =
  one_grid_def g l; grids_equal_def g l;
  match l with
  | [] -> ()
  | m :: later ->
    let h = m.of_grid in grids_is g later; same_grid_def g h; numbers_of_def g; numbers_of_def h; equal_all_def (numbers_of g) (numbers_of h);
    equal_all_def [g.top; g.wide; g.high; g.rows; g.columns] [h.top; h.wide; h.high; h.rows; h.columns]; equal_all_def [g.wide; g.high; g.rows; g.columns] [h.wide; h.high; h.rows; h.columns];
    equal_all_def [g.high; g.rows; g.columns] [h.high; h.rows; h.columns]; equal_all_def [g.rows; g.columns] [h.rows; h.columns]; equal_all_def [g.columns] [h.columns]; equal_all_def [] []
let (corners_free @ total) (i : {i : input | 0Z < i.u}) : {u : unit | if layer_in i.u i.layer then free_of i Layer_corner else not (free_of i Layer_corner)} =
  let o = { x = 0Z; y = 0Z } in free_of_def i Layer_corner; far_layer_is i.u i.layer o; reaches_to_def i.u 90Z o

let (refusal_plain_right @ total) (i : input) : {u : unit | refusal_plain i (refusal i)} =
  let r = refusal i in let q = i.request in let maps = maps_in q in
  refusal_def i; refusal_plain_def i r; in_turn_def (); refused_for_def i (in_turn ()) r; free_of_def i No_unit; is_reason_def No_unit No_unit;
  if i.u <= 0Z then () else begin
  corners_free i; numbers_fit_is q i.layer; whole_maps_is maps; codes_is maps; rasters_def q; maps_in_def q; needs_map_def q; codes_right_def q;
  free_of_def i Bad_number; free_of_def i Bad_limit; free_of_def i No_square_metres; free_of_def i No_map; free_of_def i No_pixel; free_of_def i Not_codes; free_of_def i Grid_range; free_of_def i Other_grid;
  is_reason_def Layer_corner Layer_corner; is_reason_def Bad_number Bad_number; is_reason_def Bad_limit Bad_limit; is_reason_def No_square_metres No_square_metres; is_reason_def No_map No_map;
  is_reason_def No_pixel No_pixel; is_reason_def Not_codes Not_codes; is_reason_def Grid_range Grid_range; is_reason_def Other_grid Other_grid;
  refused_for_def i [Layer_corner; Bad_number; Bad_limit; No_square_metres; No_map; No_pixel; Not_codes; Grid_range; Other_grid] r;
  refused_for_def i [Bad_number; Bad_limit; No_square_metres; No_map; No_pixel; Not_codes; Grid_range; Other_grid] r;
  refused_for_def i [Bad_limit; No_square_metres; No_map; No_pixel; Not_codes; Grid_range; Other_grid] r; refused_for_def i [No_square_metres; No_map; No_pixel; Not_codes; Grid_range; Other_grid] r;
  refused_for_def i [No_map; No_pixel; Not_codes; Grid_range; Other_grid] r; refused_for_def i [No_pixel; Not_codes; Grid_range; Other_grid] r; refused_for_def i [Not_codes; Grid_range; Other_grid] r;
  refused_for_def i [Grid_range; Other_grid] r; refused_for_def i [Other_grid] r; refused_for_def i [] r;
  all_pixels_def maps; maps_whole_def maps; all_codes_def maps;
  match maps with [] -> () | m :: later -> grids_is m.of_grid later; if has_pixels m then grid_reaches_is i.u m else ()
  end
