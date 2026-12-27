(* The labels of [native/terrain] from the published map of landforms, with the moving of that map inside
   the contract. Both maps of landforms that the labels need come from the one source: [forms], the source's
   own pixels in the watershed, and [relief], the landforms on the grid of the land cover. *)
open Grid_spec
open Regrid

(* [landforms] is on the grid [source]. The watershed is a window of that grid, which begins at row [top] and column [left].
   [own_outline] has a row for each row of the window, and 15 for the pixels that are outside the watershed. [cover] is the
   window on the grid of the land cover, whose maps [a], [b] and [c] are three years, the latest last. [a] has the
   outline. [own_ground] and [ground] are the areas of a pixel by row. *)
type site = {
  landforms : Zone.rows; source : grid;
  top : int; left : int; own_outline : Zone.rows; own_ground : Zone.areas;
  cover : grid; a : Zone.rows; b : Zone.rows; c : Zone.rows; ground : Zone.areas }

(* The window on the source's own grid. *)
let[@def] own (l : site) : grid =
  { rows = Grid_laws.Window.window l.source.rows l.top (Iarray.length l.own_outline);
    cols = Grid_laws.Window.window l.source.cols l.left (width l.own_outline 0) }

let[@def] for_own (l : site) : input = { from = l.landforms; source = l.source; target = own l; outline = l.own_outline }
let[@def] for_cover (l : site) : input = { from = l.landforms; source = l.source; target = l.cover; outline = l.a }

(* {1 The two windows are of one place} *)

module Ends = struct
  open Bigint
  (* Two places, in half units, that are at most one step apart. *)
  let[@def] near (step : place) (p : place) (q : place) = p - q <= 2Z * step && q - p <= 2Z * step
end

(* The window [t] begins and ends at most one pixel of the source from where the window [o] does. *)
let[@def] close (s : axis) (o : axis) (t : axis) =
  Ends.near s.step (Twice.start o 0) (Twice.start t 0) && Ends.near s.step (Twice.start o o.size) (Twice.start t t.size)

(* Pixels [first] to [first + size - 1] are pixels of the grid. *)
let[@def] within (s : axis) (first : int) (size : int) = 0 <= first && 0 <= s.size && first <= s.size - size

let[@def] joined (l : site) =
  within l.source.rows l.top (own l).rows.size && within l.source.cols l.left (own l).cols.size
  && close l.source.rows (own l).rows l.cover.rows && close l.source.cols (own l).cols l.cover.cols

(* {1 The rule} *)

let[@def] maps_of (l : site) (own : Regrid.outcome) (relief : Regrid.outcome) : Terrain_zone.maps =
  { forms = own.map; forms_ground = l.own_ground; relief = relief.map; a = l.a; b = l.b; c = l.c; ground = l.ground }

type answer = { moved_own : Regrid.outcome; moved_cover : Regrid.outcome; labels : Terrain_labels.outcome }

let[@def] no_map (o : Regrid.outcome) =
  o.status = 1 && Iarray.length o.map = 0 && Iarray.length o.row_of = 0 && Iarray.length o.col_of = 0

(* Status 1, no zone and no figure. *)
let[@def] no_labels (o : Terrain_labels.outcome) =
  o.status = 1 && Iarray.length o.plains_zone = 0 && Iarray.length o.slopes_zone = 0
  && Terrain_labels.blank 5 o.terrain && Terrain_labels.blank 7 o.plains && Terrain_labels.blank 7 o.slopes

(* There are no labels when the windows are not of one place, or when a map could not be moved. *)
let[@def] all_right (e : edge) (rule : Terrain_spec.rule) (c : Terrain_spec.centres) (l : site) (size : int) (o : answer) =
  if joined l then
    Regrid.right e (for_own l) o.moved_own && Regrid.right e (for_cover l) o.moved_cover
    && (if o.moved_own.status = 0 && o.moved_cover.status = 0 then
          Terrain_labels.right rule c (maps_of l o.moved_own o.moved_cover) size o.labels
        else no_labels o.labels)
  else no_map o.moved_own && no_map o.moved_cover && no_labels o.labels

(* {1 What it says} *)

(* Each map, grid and area is used for what its name says, and the years in their order. *)
let (counted_from @ total) (e : edge) (rule : Terrain_spec.rule) (c : Terrain_spec.centres) (l : site) (size : int)
    (o : {o : answer | all_right e rule c l size o && o.labels.status = 0}) :
    {u : unit | joined l && o.moved_own.status = 0 && o.moved_cover.status = 0
      && Regrid.right e { from = l.landforms; source = l.source; outline = l.own_outline; target = {
             rows = Grid_laws.Window.window l.source.rows l.top (Iarray.length l.own_outline);
             cols = Grid_laws.Window.window l.source.cols l.left (width l.own_outline 0) } } o.moved_own
      && Regrid.right e { from = l.landforms; source = l.source; target = l.cover; outline = l.a } o.moved_cover
      && Terrain_labels.right rule c { forms = o.moved_own.map; forms_ground = l.own_ground; relief = o.moved_cover.map;
           a = l.a; b = l.b; c = l.c; ground = l.ground } size o.labels} =
  all_right_def e rule c l size o; for_own_def l; for_cover_def l; own_def l; maps_of_def l o.moved_own o.moved_cover;
  no_labels_def o.labels

(* An answer without labels has no figure, whatever the reason, and no zone when input was refused. *)
let (nothing_given @ total) (e : edge) (rule : Terrain_spec.rule) (c : Terrain_spec.centres) (l : site) (size : int)
    (o : {o : answer | all_right e rule c l size o && o.labels.status <> 0}) :
    {u : unit | (o.labels.status = 2 || (Iarray.length o.labels.plains_zone = 0 && Iarray.length o.labels.slopes_zone = 0))
      && Terrain_labels.blank 5 o.labels.terrain && Terrain_labels.blank 7 o.labels.plains && Terrain_labels.blank 7 o.labels.slopes} =
  all_right_def e rule c l size o; no_labels_def o.labels;
  Terrain_labels.right_def rule c (maps_of l o.moved_own o.moved_cover) size o.labels

(* Windows inside the source whose four edges are at most a pixel of the source apart are not refused for their place. *)
let (joined_when @ total) (l : {l : site | let h : int = Iarray.length l.own_outline in let w : int = width l.own_outline 0 in
      0 <= l.top && 0 <= l.source.rows.size && l.top <= l.source.rows.size - h
      && 0 <= l.left && 0 <= l.source.cols.size && l.left <= l.source.cols.size - w
      && Bigint.sub (Twice.start (own l).rows 0) (Twice.start l.cover.rows 0) <= Bigint.mul 2Z l.source.rows.step
      && Bigint.sub (Twice.start l.cover.rows 0) (Twice.start (own l).rows 0) <= Bigint.mul 2Z l.source.rows.step
      && Bigint.sub (Twice.start (own l).rows h) (Twice.start l.cover.rows l.cover.rows.size) <= Bigint.mul 2Z l.source.rows.step
      && Bigint.sub (Twice.start l.cover.rows l.cover.rows.size) (Twice.start (own l).rows h) <= Bigint.mul 2Z l.source.rows.step
      && Bigint.sub (Twice.start (own l).cols 0) (Twice.start l.cover.cols 0) <= Bigint.mul 2Z l.source.cols.step
      && Bigint.sub (Twice.start l.cover.cols 0) (Twice.start (own l).cols 0) <= Bigint.mul 2Z l.source.cols.step
      && Bigint.sub (Twice.start (own l).cols w) (Twice.start l.cover.cols l.cover.cols.size) <= Bigint.mul 2Z l.source.cols.step
      && Bigint.sub (Twice.start l.cover.cols l.cover.cols.size) (Twice.start (own l).cols w) <= Bigint.mul 2Z l.source.cols.step}) :
    {u : unit | joined l} =
  let h = Iarray.length l.own_outline in let w : {w : int | w = width l.own_outline 0} = width l.own_outline 0 in
  joined_def l; own_def l; close_def l.source.rows (own l).rows l.cover.rows; close_def l.source.cols (own l).cols l.cover.cols;
  Grid_laws.window_is l.source.rows l.top h; Grid_laws.window_is l.source.cols l.left w;
  Ends.near_def l.source.rows.step (Twice.start (own l).rows 0) (Twice.start l.cover.rows 0);
  Ends.near_def l.source.rows.step (Twice.start (own l).rows h) (Twice.start l.cover.rows l.cover.rows.size);
  Ends.near_def l.source.cols.step (Twice.start (own l).cols 0) (Twice.start l.cover.cols 0);
  Ends.near_def l.source.cols.step (Twice.start (own l).cols w) (Twice.start l.cover.cols l.cover.cols.size);
  within_def l.source.rows l.top h; within_def l.source.cols l.left w

(* In a window [t] that is close to the window of the source from [first] on, each centre is in a pixel of that
   window or in the pixel just before or after it. *)
let (beside_at_most @ total) (e : edge) (s : Grid_laws.grid_axis) (first : {n : int | 0 <= n && n <= 1_000_000_000_000})
    (size : {n : int | 0 <= n && n <= 1_000_000_000_000}) (t : {t : Grid_laws.grid_axis | close s (Grid_laws.Window.window s first size) t})
    (i : {i : Grid_laws.number | 0 <= i && i < t.size}) (y : {y : Grid_laws.number | inside e s y (Twice.centre t i)}) :
    {u : unit | first - 1 <= y && y <= first + size} =
  let o = Grid_laws.Window.window s first size in let p = Twice.centre t i in
  good_def s; good_def t; close_def s o t; Grid_laws.window_is s first size;
  Ends.near_def s.step (Twice.start o 0) (Twice.start t 0); Ends.near_def s.step (Twice.start o size) (Twice.start t t.size);
  Grid_laws.Window.same_start s first size 0; Grid_laws.Window.same_start s first size size;
  Grid_laws.Exact.next s (first - 1); Grid_laws.Exact.next s (first + size);
  Grid_laws.ordered t 0 i; Grid_laws.ordered t (i + 1) t.size; Grid_laws.Exact.middle t i; Grid_laws.Exact.next t i;
  inside_def e s y p; reached_def e s y p; reached_def e s (y + 1) p;
  if y + 1 <= first - 1 then Grid_laws.ordered s (y + 1) (first - 1)
  else if first + size + 1 <= y then Grid_laws.ordered s (first + size + 1) y else ()

(* So the land cover is not that of another place: the source pixel of each of its pixels is in the watershed's window on
   the source's grid, or next to it. *)
let (one_place @ total) (e : edge) (rule : Terrain_spec.rule) (c : Terrain_spec.centres) (l : site) (size : int)
    (o : {o : answer | all_right e rule c l size o && o.labels.status = 0})
    (r : {r : int | 0 <= r && r < l.cover.rows.size}) (i : {i : int | 0 <= i && i < l.cover.cols.size})
    (y : {y : int | 0 <= y && y < l.source.rows.size && inside e l.source.rows y (Twice.centre l.cover.rows r)})
    (x : {x : int | 0 <= x && x < l.source.cols.size && inside e l.source.cols x (Twice.centre l.cover.cols i)}) :
    {u : unit | l.top - 1 <= y && y <= l.top + Iarray.length l.own_outline
      && l.left - 1 <= x && x <= l.left + width l.own_outline 0} =
  let h = Iarray.length l.own_outline in let w : {w : int | w = width l.own_outline 0} = width l.own_outline 0 in
  counted_from e rule c l size o; for_cover_def l; for_own_def l; right_def e (for_cover l) o.moved_cover; all_right_def e rule c l size o;
  right_def e (for_own l) o.moved_own;
  accepted_def (for_cover l); accepted_def (for_own l); fits_def l.landforms l.source; fits_def l.a l.cover; fits_def l.own_outline (own l);
  joined_def l; own_def l; within_def l.source.rows l.top h; within_def l.source.cols l.left w;
  Grid_laws.window_is l.source.rows l.top h; Grid_laws.window_is l.source.cols l.left w;
  good_def l.source.rows; good_def l.source.cols; good_def l.cover.rows; good_def l.cover.cols; good_def (own l).rows; good_def (own l).cols;
  needed (for_cover l) 0; needed (for_cover l) r;
  Terrain_zone.width_range l.landforms y; Terrain_zone.width_def l.landforms y; width_def l.landforms y; needed (for_cover l) y;
  Terrain_zone.width_range l.a r; Terrain_zone.width_def l.a r; width_def l.a r;
  beside_at_most e l.source.rows l.top h l.cover.rows r y; beside_at_most e l.source.cols l.left w l.cover.cols i x

let (same_place @ total) (z : Zone.rows) (r : int) (i : int) : {u : unit | Terrain_zone.at z r i = Regrid.at z r i} =
  Terrain_zone.at_def z r i; Regrid.at_def z r i

(* With labels, every pixel of the land cover inside the watershed was counted with the landform of the
   source pixel ([y], [x]) that holds its centre. *)
let (counted_with @ total) (e : edge) (rule : Terrain_spec.rule) (c : Terrain_spec.centres) (l : site) (size : int)
    (o : {o : answer | all_right e rule c l size o && o.labels.status = 0})
    (r : {r : int | 0 <= r && r < l.cover.rows.size}) (i : {i : int | 0 <= i && i < l.cover.cols.size && Terrain_zone.at l.a r i <> 15})
    (y : {y : int | 0 <= y && y < l.source.rows.size && inside e l.source.rows y (Twice.centre l.cover.rows r)})
    (x : {x : int | 0 <= x && x < l.source.cols.size && inside e l.source.cols x (Twice.centre l.cover.cols i)}) :
    {u : unit | Terrain_zone.at o.moved_cover.map r i = Zone.meaning true (Terrain_zone.at l.landforms y x)} =
  counted_from e rule c l size o; for_cover_def l;
  arrives e (for_cover l) o.moved_cover r i y x;
  same_place l.a r i; same_place l.landforms y x; same_place o.moved_cover.map r i;
  carried_def (Regrid.at l.a r i) (Regrid.at l.landforms y x)

(* The terrain was counted from the source's own values: row [r] of the window is row [top + r]. *)
let (own_values @ total) (e : edge) (rule : Terrain_spec.rule) (c : Terrain_spec.centres) (l : site) (size : int)
    (o : {o : answer | all_right e rule c l size o && o.labels.status = 0})
    (r : {r : int | 0 <= r && r < Iarray.length l.own_outline}) (i : {i : int | 0 <= i && i < width l.own_outline 0}) :
    {u : unit | Terrain_zone.at o.moved_own.map r i
      = (if Terrain_zone.at l.own_outline r i = 15 then 15 else Zone.meaning true (Terrain_zone.at l.landforms (l.top + r) (l.left + i)))} =
  let h = Iarray.length l.own_outline in let w : {w : int | w = width l.own_outline 0} = width l.own_outline 0 in
  counted_from e rule c l size o; for_own_def l; own_def l; right_def e (for_own l) o.moved_own;
  accepted_def (for_own l); fits_def l.landforms l.source; fits_def l.own_outline (own l);
  joined_def l; within_def l.source.rows l.top h; within_def l.source.cols l.left w;
  Grid_laws.window_is l.source.rows l.top h; Grid_laws.window_is l.source.cols l.left w;
  good_def l.source.rows; good_def l.source.cols;
  needed (for_own l) (l.top + r); Terrain_zone.width_range l.landforms (l.top + r);
  Terrain_zone.width_def l.landforms (l.top + r); width_def l.landforms (l.top + r);
  Grid_laws.Window.same_centre l.source.rows l.top h r; Grid_laws.Window.same_centre l.source.cols l.left w i;
  Grid_laws.itself e l.source.rows (l.top + r); Grid_laws.itself e l.source.cols (l.left + i);
  arrives e (for_own l) o.moved_own r i (l.top + r) (l.left + i);
  same_place l.own_outline r i; same_place l.landforms (l.top + r) (l.left + i); same_place o.moved_own.map r i;
  carried_def (Regrid.at l.own_outline r i) (Regrid.at l.landforms (l.top + r) (l.left + i));
  Zone.meaning_def (Regrid.at l.own_outline r i <> 15) (Regrid.at l.landforms (l.top + r) (l.left + i))

(* {1 Code} *)

let (own_of @ total) (l : site) : {g : grid | g === own l} =
  ghost_ (own_def l);
  { rows = Grid_laws.Window.window l.source.rows l.top (Iarray.length l.own_outline);
    cols = Grid_laws.Window.window l.source.cols l.left (width_of l.own_outline 0) }

let (is_near @ total) (step : place) (p : place) (q : place) : {b : bool | b = Ends.near step p q} =
  ghost_ (Ends.near_def step p q);
  let twice = Bigint.mul 2Z step in Bigint.sub p q <= twice && Bigint.sub q p <= twice

let (is_close @ total) (s : axis) (o : axis) (t : axis) : {b : bool | b = close s o t} =
  ghost_ (close_def s o t);
  is_near s.step (Twice.start o 0) (Twice.start t 0) && is_near s.step (Twice.start o o.size) (Twice.start t t.size)

let (is_joined @ total) (l : site) (g : {g : grid | g === own l}) : {b : bool | b = joined l} =
  ghost_ (joined_def l; within_def l.source.rows l.top g.rows.size; within_def l.source.cols l.left g.cols.size);
  0 <= l.top && 0 <= l.source.rows.size && l.top <= l.source.rows.size - g.rows.size
  && 0 <= l.left && 0 <= l.source.cols.size && l.left <= l.source.cols.size - g.cols.size
  && is_close l.source.rows g.rows l.cover.rows && is_close l.source.cols g.cols l.cover.cols

let (refusal @ total) (u : unit) : {o : Terrain_labels.outcome | no_labels o} =
  let none = Terrain_labels.blank_of 5 in let seven = Terrain_labels.blank_of 7 in
  let o : Terrain_labels.outcome = { status = 1; plains_zone = nothing; slopes_zone = nothing; terrain = none; plains = seven; slopes = seven } in
  ghost_ (no_labels_def o); o

let labels (e : edge) (rule : Terrain_spec.rule) (c : Terrain_spec.centres) (l : site) (size : int) :
    {o : answer | all_right e rule c l size o} =
  let window = own_of l in
  let result =
    if is_joined l window then begin
      let own = regrid e (let m = { from = l.landforms; source = l.source; target = window; outline = l.own_outline } in ghost_ (for_own_def l); m) in
      let relief = regrid e (let m = { from = l.landforms; source = l.source; target = l.cover; outline = l.a } in ghost_ (for_cover_def l); m) in
      ghost_ (for_own_def l; for_cover_def l);
      if own.status = 0 && relief.status = 0 then begin
        let m : Terrain_zone.maps = { forms = own.map; forms_ground = l.own_ground; relief = relief.map; a = l.a; b = l.b; c = l.c;
          ground = l.ground } in
        ghost_ (maps_of_def l own relief);
        { moved_own = own; moved_cover = relief; labels = Terrain_labels.terrain_labels rule c m size }
      end else { moved_own = own; moved_cover = relief; labels = refusal () }
    end else begin
      let none = { status = 1; row_of = no_places; col_of = no_places; map = nothing } in
      ghost_ (no_map_def none);
      { moved_own = none; moved_cover = none; labels = refusal () }
    end in
  ghost_ (all_right_def e rule c l size result);
  result
