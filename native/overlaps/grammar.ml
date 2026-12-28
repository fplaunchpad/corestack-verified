(* What a text says, word by word, and which texts are read as an input: exactly those whose words are the ones of [tokens]. *)
open Area_spec
open Figures_spec
open Text
open Words

(* {1 The words of an input}  In the order of the text: the calculation and what belongs to it, the surface and the unit,
   the polygons, the shapes and the maps. *)

let[@def] name (w : word) (rest : word list) : word list = w :: rest
let[@def] rec row (l : Bigint.t list) (rest : word list) : word list = match l with [] -> rest | v :: later -> Number v :: row later rest

let[@def] rec flat_corners (r : corner list) : Bigint.t list = match r with [] -> [] | c :: later -> c.x :: c.y :: flat_corners later
let[@def] ring (r : corner list) (rest : word list) : word list = name Ring (row (flat_corners r) rest)
let[@def] rec rings (p : corner list list) (rest : word list) : word list = match p with [] -> rest | r :: later -> ring r (rings later rest)
let[@def] rec parts (w : shape) (rest : word list) : word list = match w with [] -> rest | p :: later -> name Part (rings p (parts later rest))
let[@def] rec shapes (l : shape list) (rest : word list) : word list = match l with [] -> rest | w :: later -> name Shape (parts w (shapes later rest))
let[@def] rec polygons (l : polygon list) (rest : word list) : word list = match l with [] -> rest | p :: later -> name Polygon_ (row [p.key] (parts p.parts (polygons later rest)))
let[@def] rec rows (l : Bigint.t list list) (rest : word list) : word list = match l with [] -> rest | r :: later -> name Row (row r (rows later rest))
let[@def] rec maps (l : raster list) (rest : word list) : word list =
  match l with
  | [] -> rest
  | m :: later -> let g = m.of_grid in name Map (row [g.left; g.top; g.wide; g.high; g.rows; g.columns; m.per] (rows m.values (maps later rest)))

let[@def] of_fraction (f : fraction) (rest : word list) : word list = row [f.n; f.d] rest
let[@def] asking (r : request) (rest : word list) : word list =
  match r with
  | Shares -> name Shares_ rest
  | Villages -> name Villages_ rest
  | Largest f -> name Largest_ (of_fraction f rest)
  | Listed f -> name List_ (of_fraction f rest)
  | Yield f -> name Yield_ (of_fraction f rest)
  | Stage f -> name Stage_ (of_fraction f rest)
  | Rocks (a, by) -> name Rocks_ (row [a] (name (match by with Rock -> By_rock | Polygon -> By_polygon) rest))
  | Mean (f, _) -> name Mean_ (of_fraction f rest)
  | Intensity (f, gap, _) -> name Intensity_ (of_fraction f (name (match gap with Known -> Gap_known | Zero -> Gap_zero) rest))

(* The calculation and what belongs to it, the surface and the unit, the layer, the shapes and the maps. *)
let[@def] tokens (i : input) : word list =
  asking i.request (name (match i.surface with Steps -> Steps_ | Degrees -> Degrees_) (row [i.u] (polygons i.layer (shapes i.shapes (maps (rasters i.request) [])))))


(* The numbers of a map in their order: west, north, width of a pixel, height, rows, columns, and parts of a unit. *)
let (map_order @ total) (west : Bigint.t) (north : Bigint.t) (width : Bigint.t) (height : Bigint.t) (down : Bigint.t) (across : Bigint.t) (per : Bigint.t) :
    {u : unit | maps [{ of_grid = { left = west; top = north; wide = width; high = height; rows = down; columns = across }; per; values = [] }] []
      === [Map; Number west; Number north; Number width; Number height; Number down; Number across; Number per]} =
  let m = { of_grid = { left = west; top = north; wide = width; high = height; rows = down; columns = across }; per; values = [] } in
  maps_def [m] []; maps_def [] []; rows_def [] []; name_def Map (row [west; north; width; height; down; across; per] []);
  row_def [west; north; width; height; down; across; per] []; row_def [north; width; height; down; across; per] []; row_def [width; height; down; across; per] [];
  row_def [height; down; across; per] []; row_def [down; across; per] []; row_def [across; per] []; row_def [per] []; row_def [] []

(* {1 Every input is read from its words} *)

(* The reader over words. *)
let[@def] rec state_of (l : word list) : state = match l with [] -> start () | w :: later -> step w (state_of later)
let[@def] understood (l : word list) : read = input_of (state_of l)
let (reads_name @ total) (w : word) (rest : word list) : {u : unit | state_of (name w rest) === step w (state_of rest)} = name_def w rest; state_of_def (name w rest)

(* {1 Lists} *)

let[@def] fresh (s : state) : bool = not s.failed && unasked s

let[@def] rec joined_numbers (l : Bigint.t list) (m : Bigint.t list) : Bigint.t list = match l with [] -> m | v :: later -> v :: joined_numbers later m
let rec (joined_none @ total) (l : Bigint.t list) : {u : unit | joined_numbers l [] === l} = joined_numbers_def l []; match l with [] -> () | _ :: later -> joined_none later

let rec (reads_row @ total) (l : Bigint.t list) (rest : {r : word list | fresh (state_of r)}) :
    {u : unit | let s = state_of rest in state_of (row l rest) === { s with numbers = joined_numbers l s.numbers } && fresh (state_of (row l rest))} =
  row_def l rest; joined_numbers_def l (state_of rest).numbers; fresh_def (state_of rest); fresh_def (state_of (row l rest)); unasked_def (state_of rest); unasked_def (state_of (row l rest));
  match l with
  | [] -> ()
  | v :: later -> reads_row later rest; fresh_def (state_of (row later rest)); state_of_def (row l rest); step_def (Number v) (state_of (row later rest))

(* No number, ring, part or row stands ready. *)
let[@def] clear (s : state) : bool = fresh s && none_left s && no_rings s && no_parts s && no_rows s && before_unit s
(* The same, but rows may. *)
let[@def] in_maps (s : state) : bool = fresh s && none_left s && among_maps s

let rec (corners_back @ total) (r : corner list) : {u : unit | corners (flat_corners r) === r && is_even (flat_corners r)} =
  flat_corners_def r; corners_def (flat_corners r); is_even_def (flat_corners r);
  match r with [] -> () | c :: later -> corners_back later

type ready = {r : word list | let s = state_of r in fresh s && none_left s && among_shapes s}

(* Rings before [rest] are added to those that stand ready. *)
let[@def] rec rings_then (p : corner list list) (l : corner list list) : corner list list = match p with [] -> l | r :: later -> r :: rings_then later l
let rec (rings_none @ total) (p : corner list list) : {u : unit | rings_then p [] === p} = rings_then_def p []; match p with [] -> () | _ :: later -> rings_none later

let rec (reads_rings @ total) (p : corner list list) (rest : ready) :
    {u : unit | let s = state_of rest in let r = state_of (rings p rest) in r === { s with rings = rings_then p s.rings } && fresh r && none_left r && among_shapes r} =
  rings_def p rest; let s = state_of rest in fresh_def s; unasked_def s; none_left_def s; plain_def s; no_maps_def s; no_rings_def s; no_parts_def s; no_rows_def s; with_unit_def s; before_unit_def s; among_shapes_def s; no_polygons_def s; among_maps_def s; rings_then_def p s.rings; none_left_def s;
  match p with
  | [] -> ()
  | r :: later ->
    reads_rings later rest; let t = rings later rest in let s1 = state_of t in fresh_def s1; unasked_def s1; none_left_def s1; plain_def s1; no_maps_def s1; no_rings_def s1; no_parts_def s1; no_rows_def s1; with_unit_def s1; before_unit_def s1; among_shapes_def s1; no_polygons_def s1; among_maps_def s1; none_left_def s1; ring_def r t;
    let l = flat_corners r in
    reads_row l t; joined_none l; reads_name Ring (row l t); let s2 = state_of (row l t) in fresh_def s2; unasked_def s2; none_left_def s2; plain_def s2; no_maps_def s2; no_rings_def s2; no_parts_def s2; no_rows_def s2; with_unit_def s2; before_unit_def s2; among_shapes_def s2; no_polygons_def s2; among_maps_def s2; fresh_def s2; step_def Ring s2; corners_back r;
    let s3 = state_of (rings p rest) in fresh_def s3; unasked_def s3; none_left_def s3; plain_def s3; no_maps_def s3; no_rings_def s3; no_parts_def s3; no_rows_def s3; with_unit_def s3; before_unit_def s3; among_shapes_def s3; no_polygons_def s3; among_maps_def s3; fresh_def s3; none_left_def s3; unasked_def s3; unasked_def s2

let[@def] rec parts_then (w : shape) (l : shape) : shape = match w with [] -> l | p :: later -> p :: parts_then later l
let rec (parts_none @ total) (w : shape) : {u : unit | parts_then w [] === w} = parts_then_def w []; match w with [] -> () | _ :: later -> parts_none later

type open_text = {r : word list | let s = state_of r in fresh s && none_left s && no_rings s && among_shapes s}

let rec (reads_parts @ total) (w : shape) (rest : open_text) :
    {u : unit | let s = state_of rest in let r = state_of (parts w rest) in r === { s with parts = parts_then w s.parts } && fresh r && none_left r && no_rings r && among_shapes r} =
  parts_def w rest; let s = state_of rest in fresh_def s; unasked_def s; none_left_def s; plain_def s; no_maps_def s; no_rings_def s; no_parts_def s; no_rows_def s; with_unit_def s; before_unit_def s; among_shapes_def s; no_polygons_def s; among_maps_def s; parts_then_def w s.parts; no_rings_def s; none_left_def s;
  match w with
  | [] -> ()
  | p :: later ->
    reads_parts later rest; let t = parts later rest in let s1 = state_of t in fresh_def s1; unasked_def s1; none_left_def s1; plain_def s1; no_maps_def s1; no_rings_def s1; no_parts_def s1; no_rows_def s1; with_unit_def s1; before_unit_def s1; among_shapes_def s1; no_polygons_def s1; among_maps_def s1; no_rings_def s1; reads_rings p t; rings_none p;
    let s2 = state_of (rings p t) in fresh_def s2; unasked_def s2; none_left_def s2; plain_def s2; no_maps_def s2; no_rings_def s2; no_parts_def s2; no_rows_def s2; with_unit_def s2; before_unit_def s2; among_shapes_def s2; no_polygons_def s2; among_maps_def s2; reads_name Part (rings p t); fresh_def s2; step_def Part s2; none_left_def s2;
    let s3 = state_of (parts w rest) in fresh_def s3; unasked_def s3; none_left_def s3; plain_def s3; no_maps_def s3; no_rings_def s3; no_parts_def s3; no_rows_def s3; with_unit_def s3; before_unit_def s3; among_shapes_def s3; no_polygons_def s3; among_maps_def s3; fresh_def s3; none_left_def s3; no_rings_def s3; unasked_def s3; unasked_def s2

(* Nothing stands ready but shapes, polygons and maps. *)
type clear_text = {r : word list | clear (state_of r)}

let[@def] rec shapes_then (l : shape list) (m : shape list) : shape list = match l with [] -> m | w :: later -> w :: shapes_then later m
let rec (shapes_none @ total) (l : shape list) : {u : unit | shapes_then l [] === l} = shapes_then_def l []; match l with [] -> () | _ :: later -> shapes_none later
let rec (reads_shapes @ total) (l : shape list) (rest : {r : word list | clear (state_of r) && no_polygons (state_of r)}) :
    {u : unit | let s = state_of rest in let r = state_of (shapes l rest) in r === { s with shapes_read = shapes_then l s.shapes_read } && clear r && no_polygons r} =
  shapes_def l rest; let s = state_of rest in fresh_def s; unasked_def s; none_left_def s; plain_def s; no_maps_def s; no_rings_def s; no_parts_def s; no_rows_def s; with_unit_def s; before_unit_def s; among_shapes_def s; no_polygons_def s; among_maps_def s; shapes_then_def l s.shapes_read;
  match l with
  | [] -> ()
  | w :: later ->
    reads_shapes later rest; let t = shapes later rest in let s1 = state_of t in fresh_def s1; unasked_def s1; none_left_def s1; plain_def s1; no_maps_def s1; no_rings_def s1; no_parts_def s1; no_rows_def s1; with_unit_def s1; before_unit_def s1; among_shapes_def s1; no_polygons_def s1; among_maps_def s1; clear_def s1; no_parts_def s1; reads_parts w t; parts_none w;
    let s2 = state_of (parts w t) in fresh_def s2; unasked_def s2; none_left_def s2; plain_def s2; no_maps_def s2; no_rings_def s2; no_parts_def s2; no_rows_def s2; with_unit_def s2; before_unit_def s2; among_shapes_def s2; no_polygons_def s2; among_maps_def s2; reads_name Shape (parts w t); fresh_def s2; step_def Shape s2;
    let s3 = state_of (shapes l rest) in fresh_def s3; unasked_def s3; none_left_def s3; plain_def s3; no_maps_def s3; no_rings_def s3; no_parts_def s3; no_rows_def s3; with_unit_def s3; before_unit_def s3; among_shapes_def s3; no_polygons_def s3; among_maps_def s3; clear_def s3; fresh_def s3; none_left_def s3; no_rings_def s3; no_parts_def s3; unasked_def s3; unasked_def s2; no_rings_def s2; none_left_def s2

let[@def] rec polygons_then (l : polygon list) (m : polygon list) : polygon list = match l with [] -> m | p :: later -> p :: polygons_then later m
let rec (polygons_none @ total) (l : polygon list) : {u : unit | polygons_then l [] === l} = polygons_then_def l []; match l with [] -> () | _ :: later -> polygons_none later
let rec (reads_polygons @ total) (l : polygon list) (rest : clear_text) :
    {u : unit | let s = state_of rest in let r = state_of (polygons l rest) in r === { s with polygons = polygons_then l s.polygons } && clear r} =
  polygons_def l rest; let s = state_of rest in fresh_def s; unasked_def s; none_left_def s; plain_def s; no_maps_def s; no_rings_def s; no_parts_def s; no_rows_def s; with_unit_def s; before_unit_def s; among_shapes_def s; no_polygons_def s; among_maps_def s; polygons_then_def l s.polygons;
  match l with
  | [] -> ()
  | p :: later ->
    reads_polygons later rest; let t = polygons later rest in let s1 = state_of t in fresh_def s1; unasked_def s1; none_left_def s1; plain_def s1; no_maps_def s1; no_rings_def s1; no_parts_def s1; no_rows_def s1; with_unit_def s1; before_unit_def s1; among_shapes_def s1; no_polygons_def s1; among_maps_def s1; clear_def s1; no_parts_def s1; reads_parts p.parts t; parts_none p.parts;
    let q = parts p.parts t in let s2 = state_of q in fresh_def s2; unasked_def s2; none_left_def s2; plain_def s2; no_maps_def s2; no_rings_def s2; no_parts_def s2; no_rows_def s2; with_unit_def s2; before_unit_def s2; among_shapes_def s2; no_polygons_def s2; among_maps_def s2; none_left_def s2; reads_row [p.key] q; joined_none [p.key];
    let s4 = state_of (row [p.key] q) in fresh_def s4; unasked_def s4; none_left_def s4; plain_def s4; no_maps_def s4; no_rings_def s4; no_parts_def s4; no_rows_def s4; with_unit_def s4; before_unit_def s4; among_shapes_def s4; no_polygons_def s4; among_maps_def s4; reads_name Polygon_ (row [p.key] q); fresh_def s4; step_def Polygon_ s4; no_rings_def s4; no_rings_def s2;
    let s3 = state_of (polygons l rest) in fresh_def s3; unasked_def s3; none_left_def s3; plain_def s3; no_maps_def s3; no_rings_def s3; no_parts_def s3; no_rows_def s3; with_unit_def s3; before_unit_def s3; among_shapes_def s3; no_polygons_def s3; among_maps_def s3; clear_def s3; fresh_def s3; none_left_def s3; no_rings_def s3; no_parts_def s3; unasked_def s3; unasked_def s4

(* {1 Maps} *)

let[@def] rec rows_then (l : Bigint.t list list) (m : Bigint.t list list) : Bigint.t list list = match l with [] -> m | r :: later -> r :: rows_then later m
let rec (rows_none @ total) (l : Bigint.t list list) : {u : unit | rows_then l [] === l} = rows_then_def l []; match l with [] -> () | _ :: later -> rows_none later
let rec (reads_rows @ total) (l : Bigint.t list list) (rest : {r : word list | in_maps (state_of r)}) :
    {u : unit | let s = state_of rest in let r = state_of (rows l rest) in r === { s with rows = rows_then l s.rows } && in_maps r} =
  rows_def l rest; let s = state_of rest in fresh_def s; unasked_def s; none_left_def s; plain_def s; no_maps_def s; no_rings_def s; no_parts_def s; no_rows_def s; with_unit_def s; before_unit_def s; among_shapes_def s; no_polygons_def s; among_maps_def s; rows_then_def l s.rows;
  match l with
  | [] -> ()
  | w :: later ->
    reads_rows later rest; let t = rows later rest in let s1 = state_of t in fresh_def s1; unasked_def s1; none_left_def s1; plain_def s1; no_maps_def s1; no_rings_def s1; no_parts_def s1; no_rows_def s1; with_unit_def s1; before_unit_def s1; among_shapes_def s1; no_polygons_def s1; among_maps_def s1; in_maps_def s1; none_left_def s1; reads_row w t; joined_none w;
    let s2 = state_of (row w t) in fresh_def s2; unasked_def s2; none_left_def s2; plain_def s2; no_maps_def s2; no_rings_def s2; no_parts_def s2; no_rows_def s2; with_unit_def s2; before_unit_def s2; among_shapes_def s2; no_polygons_def s2; among_maps_def s2; reads_name Row (row w t); fresh_def s2; step_def Row s2;
    let s3 = state_of (rows l rest) in fresh_def s3; unasked_def s3; none_left_def s3; plain_def s3; no_maps_def s3; no_rings_def s3; no_parts_def s3; no_rows_def s3; with_unit_def s3; before_unit_def s3; among_shapes_def s3; no_polygons_def s3; among_maps_def s3; in_maps_def s3; fresh_def s3; none_left_def s3; no_rings_def s3; no_parts_def s3; no_rings_def s1; no_parts_def s1; unasked_def s3; unasked_def s2

let[@def] rec maps_then (l : raster list) (m : raster list) : raster list = match l with [] -> m | p :: later -> p :: maps_then later m
let rec (maps_none @ total) (l : raster list) : {u : unit | maps_then l [] === l} = maps_then_def l []; match l with [] -> () | _ :: later -> maps_none later
let rec (reads_maps @ total) (l : raster list) (rest : {r : word list | in_maps (state_of r) && no_rows (state_of r)}) :
    {u : unit | let s = state_of rest in let r = state_of (maps l rest) in r === { s with maps = maps_then l s.maps } && in_maps r && no_rows r} =
  maps_def l rest; let s = state_of rest in fresh_def s; unasked_def s; none_left_def s; plain_def s; no_maps_def s; no_rings_def s; no_parts_def s; no_rows_def s; with_unit_def s; before_unit_def s; among_shapes_def s; no_polygons_def s; among_maps_def s; maps_then_def l s.maps;
  match l with
  | [] -> ()
  | m :: later ->
    reads_maps later rest; let t = maps later rest in let s1 = state_of t in fresh_def s1; unasked_def s1; none_left_def s1; plain_def s1; no_maps_def s1; no_rings_def s1; no_parts_def s1; no_rows_def s1; with_unit_def s1; before_unit_def s1; among_shapes_def s1; no_polygons_def s1; among_maps_def s1; no_rows_def s1; reads_rows m.values t; rows_none m.values;
    let q = rows m.values t in let s2 = state_of q in fresh_def s2; unasked_def s2; none_left_def s2; plain_def s2; no_maps_def s2; no_rings_def s2; no_parts_def s2; no_rows_def s2; with_unit_def s2; before_unit_def s2; among_shapes_def s2; no_polygons_def s2; among_maps_def s2; in_maps_def s2; none_left_def s2;
    let g = m.of_grid in let n = [g.left; g.top; g.wide; g.high; g.rows; g.columns; m.per] in reads_row n q; joined_none n;
    let s4 = state_of (row n q) in fresh_def s4; unasked_def s4; none_left_def s4; plain_def s4; no_maps_def s4; no_rings_def s4; no_parts_def s4; no_rows_def s4; with_unit_def s4; before_unit_def s4; among_shapes_def s4; no_polygons_def s4; among_maps_def s4; reads_name Map (row n q); fresh_def s4; step_def Map s4;
    let s3 = state_of (maps l rest) in fresh_def s3; unasked_def s3; none_left_def s3; plain_def s3; no_maps_def s3; no_rings_def s3; no_parts_def s3; no_rows_def s3; with_unit_def s3; before_unit_def s3; among_shapes_def s3; no_polygons_def s3; among_maps_def s3; in_maps_def s3; fresh_def s3; none_left_def s3; no_rings_def s3; no_parts_def s3; no_rows_def s3; no_rings_def s2; no_parts_def s2; unasked_def s3; unasked_def s4

(* {1 The whole text} *)

let (reads_fraction @ total) (f : fraction) (rest : {r : word list | let s = state_of r in fresh s && none_left s}) :
    {u : unit | let s = state_of rest in let r = state_of (of_fraction f rest) in r === { s with numbers = [f.n; f.d] } && fresh r} =
  of_fraction_def f rest; none_left_def (state_of rest); reads_row [f.n; f.d] rest; joined_none [f.n; f.d]


let (reads_asking @ total) (i : input) (rest : {r : word list | let s = state_of r in fresh s && none_left s && plain s && with_unit s
      && s.unit_read === Some i.surface && s.u_read = i.u && s.polygons === i.layer && s.shapes_read === i.shapes && s.maps === rasters i.request}) :
    {u : unit | input_of (state_of (asking i.request rest)) === Input i} =
  let s = state_of rest in fresh_def s; unasked_def s; none_left_def s; plain_def s; no_maps_def s; no_rings_def s; no_parts_def s; no_rows_def s; with_unit_def s; before_unit_def s; among_shapes_def s; no_polygons_def s; among_maps_def s; fresh_def s; unasked_def s; none_left_def s; plain_def s; with_unit_def s; no_maps_def s;
  asking_def i.request rest; rasters_def i.request; input_of_def (state_of (asking i.request rest));
  let word (w : word) (t : word list) (r : request) : {u : unit | state_of (name w t) === step w (state_of t) && ask (state_of t) r === { (state_of t) with numbers = []; by_read = None; gap_read = None; maps = []; asked = Some r }} =
    reads_name w t; ask_def (state_of t) r in
  let r = i.request in
  match r with
  | Shares -> word Shares_ rest r; step_def Shares_ s
  | Villages -> word Villages_ rest r; step_def Villages_ s
  | Largest f ->
    let t = of_fraction f rest in let q = state_of t in fresh_def q; unasked_def q; none_left_def q; plain_def q; no_maps_def q; no_rings_def q; no_parts_def q; no_rows_def q; with_unit_def q; before_unit_def q; among_shapes_def q; no_polygons_def q; among_maps_def q; reads_fraction f rest; word Largest_ t r; step_def Largest_ q; fresh_def q; unasked_def q; none_left_def q; plain_def q; with_unit_def q; no_maps_def q
  | Listed f ->
    let t = of_fraction f rest in let q = state_of t in fresh_def q; unasked_def q; none_left_def q; plain_def q; no_maps_def q; no_rings_def q; no_parts_def q; no_rows_def q; with_unit_def q; before_unit_def q; among_shapes_def q; no_polygons_def q; among_maps_def q; reads_fraction f rest; word List_ t r; step_def List_ q; fresh_def q; unasked_def q; none_left_def q; plain_def q; with_unit_def q; no_maps_def q
  | Yield f ->
    let t = of_fraction f rest in let q = state_of t in fresh_def q; unasked_def q; none_left_def q; plain_def q; no_maps_def q; no_rings_def q; no_parts_def q; no_rows_def q; with_unit_def q; before_unit_def q; among_shapes_def q; no_polygons_def q; among_maps_def q; reads_fraction f rest; word Yield_ t r; step_def Yield_ q; fresh_def q; unasked_def q; none_left_def q; plain_def q; with_unit_def q; no_maps_def q
  | Stage f ->
    let t = of_fraction f rest in let q = state_of t in fresh_def q; unasked_def q; none_left_def q; plain_def q; no_maps_def q; no_rings_def q; no_parts_def q; no_rows_def q; with_unit_def q; before_unit_def q; among_shapes_def q; no_polygons_def q; among_maps_def q; reads_fraction f rest; word Stage_ t r; step_def Stage_ q; fresh_def q; unasked_def q; none_left_def q; plain_def q; with_unit_def q; no_maps_def q
  | Rocks (a, by) ->
    let w = (match by with Rock -> By_rock | Polygon -> By_polygon) in reads_name w rest; step_def w s;
    let t = name w rest in let q = state_of t in fresh_def q; unasked_def q; none_left_def q; plain_def q; no_maps_def q; no_rings_def q; no_parts_def q; no_rows_def q; with_unit_def q; before_unit_def q; among_shapes_def q; no_polygons_def q; among_maps_def q; fresh_def q; unasked_def q; none_left_def q; plain_def q; with_unit_def q; no_maps_def q;
    reads_row [a] t; joined_none [a]; let v = row [a] t in let p = state_of v in fresh_def p; unasked_def p; none_left_def p; plain_def p; no_maps_def p; no_rings_def p; no_parts_def p; no_rows_def p; with_unit_def p; before_unit_def p; among_shapes_def p; no_polygons_def p; among_maps_def p; fresh_def p; unasked_def p; none_left_def p; plain_def p; with_unit_def p; no_maps_def p;
    word Rocks_ v r; step_def Rocks_ p
  | Mean (f, m) ->
    let t = of_fraction f rest in let q = state_of t in fresh_def q; unasked_def q; none_left_def q; plain_def q; no_maps_def q; no_rings_def q; no_parts_def q; no_rows_def q; with_unit_def q; before_unit_def q; among_shapes_def q; no_polygons_def q; among_maps_def q; reads_fraction f rest; word Mean_ t r; step_def Mean_ q; fresh_def q; unasked_def q; none_left_def q; plain_def q; with_unit_def q; no_maps_def q
  | Intensity (f, gap, _) ->
    let w = (match gap with Known -> Gap_known | Zero -> Gap_zero) in reads_name w rest; step_def w s;
    let t = name w rest in let q = state_of t in fresh_def q; unasked_def q; none_left_def q; plain_def q; no_maps_def q; no_rings_def q; no_parts_def q; no_rows_def q; with_unit_def q; before_unit_def q; among_shapes_def q; no_polygons_def q; among_maps_def q; fresh_def q; unasked_def q; none_left_def q; plain_def q; with_unit_def q; no_maps_def q;
    let v = of_fraction f t in let p = state_of v in fresh_def p; unasked_def p; none_left_def p; plain_def p; no_maps_def p; no_rings_def p; no_parts_def p; no_rows_def p; with_unit_def p; before_unit_def p; among_shapes_def p; no_polygons_def p; among_maps_def p; reads_fraction f t; fresh_def p; unasked_def p; none_left_def p; plain_def p; with_unit_def p; no_maps_def p;
    word Intensity_ v r; step_def Intensity_ p

(* **Every input is read from its words.** *)
let (round @ total) (i : input) : {u : unit | understood (tokens i) === Input i} =
  tokens_def i; understood_def (tokens i);
  let s0 = state_of [] in state_of_def []; start_def (); clear_def s0; in_maps_def s0; fresh_def s0; unasked_def s0; none_left_def s0; plain_def s0; no_maps_def s0; no_rings_def s0; no_parts_def s0; no_rows_def s0; with_unit_def s0; before_unit_def s0; among_shapes_def s0; no_polygons_def s0; among_maps_def s0;
  let l = rasters i.request in let t1 = maps l [] in reads_maps l []; maps_none l; let s1 = state_of t1 in clear_def s1; in_maps_def s1; fresh_def s1; unasked_def s1; none_left_def s1; plain_def s1; no_maps_def s1; no_rings_def s1; no_parts_def s1; no_rows_def s1; with_unit_def s1; before_unit_def s1; among_shapes_def s1; no_polygons_def s1; among_maps_def s1;
  let t2 = shapes i.shapes t1 in reads_shapes i.shapes t1; shapes_none i.shapes;
  let t3 = polygons i.layer t2 in reads_polygons i.layer t2; polygons_none i.layer;
  let s3 = state_of t3 in clear_def s3; fresh_def s3; unasked_def s3; none_left_def s3; plain_def s3; no_maps_def s3; no_rings_def s3; no_parts_def s3; no_rows_def s3; with_unit_def s3; before_unit_def s3; among_shapes_def s3; no_polygons_def s3; among_maps_def s3;
  reads_row [i.u] t3; joined_none [i.u];
  let t4 = row [i.u] t3 in let s4 = state_of t4 in fresh_def s4; unasked_def s4; none_left_def s4; plain_def s4; no_maps_def s4; no_rings_def s4; no_parts_def s4; no_rows_def s4; with_unit_def s4; before_unit_def s4; among_shapes_def s4; no_polygons_def s4; among_maps_def s4;
  let w = (match i.surface with Steps -> Steps_ | Degrees -> Degrees_) in reads_name w t4; step_def w s4;
  let t5 = name w t4 in let s5 = state_of t5 in fresh_def s5; unasked_def s5; none_left_def s5; plain_def s5; no_maps_def s5; no_rings_def s5; no_parts_def s5; no_rows_def s5; with_unit_def s5; before_unit_def s5; among_shapes_def s5; no_polygons_def s5; among_maps_def s5;
  reads_asking i t5

(* {1 Nothing else is read}  What stands ready in a state, written again as words, is what has been read. *)

let[@def] mode (s : state) (rest : word list) : word list =
  let l = (match s.gap_read with None -> rest | Some g -> name (match g with Known -> Gap_known | Zero -> Gap_zero) rest) in
  match s.by_read with None -> l | Some b -> name (match b with Rock -> By_rock | Polygon -> By_polygon) l
let[@def] unit_words (s : state) (rest : word list) : word list =
  match s.unit_read with None -> rest | Some x -> name (match x with Steps -> Steps_ | Degrees -> Degrees_) (row [s.u_read] rest)
let[@def] places (s : state) (l : raster list) : word list = polygons s.polygons (shapes s.shapes_read (maps l []))
let[@def] again (s : state) : word list =
  match s.asked with
  | Some r -> asking r (unit_words s (places s (rasters r)))
  | None -> row s.numbers (rings s.rings (parts s.parts (rows s.rows (mode s (unit_words s (places s s.maps))))))

let rec (corners_flat @ total) (l : Bigint.t list) : {u : unit | not (is_even l) || flat_corners (corners l) === l} =
  is_even_def l; corners_def l; flat_corners_def (corners l);
  match l with [] -> () | _ :: m -> (match m with [] -> () | _ :: later -> corners_flat later)

let (empty_ones @ total) (l : word list) :
    {u : unit | row [] l === l && rings [] l === l && parts [] l === l && rows [] l === l && shapes [] l === l && polygons [] l === l && maps [] l === l} =
  row_def [] l; rings_def [] l; parts_def [] l; rows_def [] l; shapes_def [] l; polygons_def [] l; maps_def [] l

(* A word that does not fail is the first of what stands ready then. *)
let (kept @ total) (w : word) (s : state) : {u : unit | (step w s).failed || again (step w s) === w :: again s} =
  let r = step w s in step_def w s; fail_def s; again_def s; again_def r; fresh_def s; unasked_def s; none_left_def s; plain_def s; no_maps_def s; no_rings_def s; no_parts_def s; no_rows_def s; with_unit_def s; before_unit_def s; among_shapes_def s; no_polygons_def s; among_maps_def s; corners_flat s.numbers;
  let m = maps s.maps [] in let h = shapes s.shapes_read m in let p = polygons s.polygons h in let v = unit_words s p in let o = mode s v in
  places_def s s.maps; places_def r r.maps; mode_def s v; mode_def r v; mode_def r p; unit_words_def s p; unit_words_def r (places r r.maps); mode_def r (unit_words r (places r r.maps));
  let q = rows s.rows o in let t = parts s.parts q in let g = rings s.rings t in
  empty_ones []; empty_ones m; empty_ones h; empty_ones p; empty_ones v; empty_ones o; empty_ones q; empty_ones t; empty_ones g;
  match w with
  | Number _ -> row_def r.numbers g
  | Ring -> rings_def r.rings t; let g2 = rings r.rings t in empty_ones g2; (match r.rings with [] -> () | c :: _ -> ring_def c g; name_def Ring (row (flat_corners c) g))
  | Part -> parts_def r.parts q; let t2 = parts r.parts q in empty_ones t2; name_def Part g
  | Shape -> shapes_def r.shapes_read m; name_def Shape (parts s.parts h); let h2 = shapes r.shapes_read m in empty_ones h2
  | Polygon_ -> polygons_def r.polygons h; let p2 = polygons r.polygons h in empty_ones p2; name_def Polygon_ (row s.numbers t)
  | Row -> rows_def r.rows o; name_def Row (row s.numbers q); let q2 = rows r.rows o in empty_ones q2
  | Map -> maps_def r.maps []; let m2 = maps r.maps [] in empty_ones m2; name_def Map (row s.numbers q)
  | Steps_ | Degrees_ -> let v2 = unit_words r p in empty_ones v2; name_def w (row s.numbers p)
  | By_rock | By_polygon | Gap_known | Gap_zero -> let o2 = mode r v in empty_ones o2; name_def w v
  | Unknown -> ()
  | _ ->
    ask_def s Shares; ask_def s Villages;
    (match s.numbers with
     | [n; d] ->
       let f = { n; d } in
       ask_def s (Largest f); ask_def s (Listed f); ask_def s (Yield f); ask_def s (Stage f); ask_def s (Mean (f, No_raster));
       (match s.maps with [m] -> ask_def s (Mean (f, Raster m)) | _ -> ());
       (match s.gap_read with Some gap -> ask_def s (Intensity (f, gap, s.maps)) | None -> ())
     | [a] -> (match s.by_read with Some by -> ask_def s (Rocks (a, by)) | None -> ())
     | _ -> ());
    (match r.asked with
     | None -> ()
     | Some x ->
       ask_def s x; rasters_def x; asking_def x v; places_def r (rasters x); unit_words_def r (places r (rasters x)); name_def w (row s.numbers o); name_def w v;
       (match s.numbers with [n; d] -> of_fraction_def { n; d } v; of_fraction_def { n; d } o | _ -> ());
       (match s.by_read with Some b -> name_def (match b with Rock -> By_rock | Polygon -> By_polygon) v | None -> ());
       (match s.gap_read with Some b -> name_def (match b with Known -> Gap_known | Zero -> Gap_zero) v | None -> ()))

(* A state that has failed stays so. *)
let (stays_failed @ total) (w : word) (s : {s : state | s.failed}) : {u : unit | (step w s).failed} = step_def w s; fail_def s

let rec (all_kept @ total) (l : word list) : {u : unit | (state_of l).failed || again (state_of l) === l} =
  state_of_def l;
  match l with
  | [] ->
    let s = start () in start_def (); again_def s; mode_def s []; unit_words_def s []; places_def s []; empty_ones []
  | w :: later -> all_kept later; let s = state_of later in kept w s; if s.failed then stays_failed w s else ()

(* **What is read are the words of the input, all of them and in their order.** *)
let (nothing_lost @ total) (l : word list) : {u : unit | match understood l with Input i -> l === tokens i | Unreadable -> true} =
  understood_def l; let s = state_of l in input_of_def s; all_kept l; again_def s;
  match understood l with
  | Unreadable -> ()
  | Input i ->
    tokens_def i; let p = places s (rasters i.request) in places_def s (rasters i.request); unit_words_def s p

(* {1 From characters} *)

let[@def] rec heard (l : text list) : word list = match l with [] -> [] | w :: later -> word_of w :: heard later

let rec (scans @ total) (l : text) : {u : unit | match cut l with [] -> false | w :: more -> let s = scanned l in s.letters_of === w && s.state === state_of (heard (filled more))} =
  cut_def l; scanned_def l; begun_def (); heard_def []; filled_def []; state_of_def [];
  match l with
  | [] -> ()
  | c :: later ->
    scans later; let s = scanned later in next_def c s; blank_def c; ended_def s;
    match cut later with [] -> () | w :: more -> filled_def (w :: more); heard_def (filled (w :: more)); state_of_def (heard (filled (w :: more)))

let (reads_words @ total) (l : text) : {u : unit | reading l === understood (heard (words l))} =
  reading_def l; understood_def (heard (words l)); words_def l; scans l; ended_def (scanned l);
  match cut l with [] -> () | w :: more -> filled_def (w :: more); heard_def (filled (w :: more)); state_of_def (heard (filled (w :: more)))

let rec (heard_said @ total) (l : text list) : {u : unit | (state_of (heard l)).failed || say l (heard l)} =
  heard_def l; say_def l (heard l); state_of_def (heard l);
  match l with
  | [] -> ()
  | w :: later ->
    heard_said later; word_right w Unknown; let s = state_of (heard later) in step_def (word_of w) s; fail_def s; if s.failed then stays_failed (word_of w) s else ()
let rec (said_heard @ total) (l : text list) (t : {t : word list | say l t}) : {u : unit | heard l === t} =
  heard_def l; say_def l t; match l, t with w :: l, x :: t -> word_right w x; said_heard l t | _ -> ()

(* **A text is read as [i] exactly when its words are those of [i].** So a text that is unreadable is that of no input,
   whatever [i] is taken here. *)
let (read_right @ total) (l : text) (i : input) :
    {u : unit | (match reading l with Input j -> say (words l) (tokens j) | Unreadable -> true) && (not (say (words l) (tokens i)) || reading l === Input i)} =
  let h = heard (words l) in
  reads_words l; nothing_lost h; heard_said (words l); understood_def h; input_of_def (state_of h);
  if say (words l) (tokens i) then begin said_heard (words l) (tokens i); round i end else ()
