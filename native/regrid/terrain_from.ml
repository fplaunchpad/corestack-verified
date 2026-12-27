(* The labels of [native/terrain] from the published map of landforms, with the moving of that map inside
   the contract. Both maps of landforms that the labels need come from the one source: [forms], the source's
   own pixels in the watershed, and [relief], the landforms on the grid of the land cover. *)
open Grid_spec
open Regrid

(* [landforms] is on the grid [source]. [own] is the window of a watershed on that grid, and [own_outline] has 15
   for the pixels there that are outside. [cover] is the window on the grid of the land cover, whose maps
   [a], [b] and [c] are three years, the latest last. [a] has the outline. The areas are those of a pixel by row. *)
type site = {
  landforms : Zone.rows; source : grid;
  own : grid; own_outline : Zone.rows; own_ground : Zone.areas;
  cover : grid; a : Zone.rows; b : Zone.rows; c : Zone.rows; ground : Zone.areas }

let[@def] for_own (l : site) : input = { from = l.landforms; source = l.source; target = l.own; outline = l.own_outline }
let[@def] for_cover (l : site) : input = { from = l.landforms; source = l.source; target = l.cover; outline = l.a }

let[@def] maps_of (l : site) (own : Regrid.outcome) (relief : Regrid.outcome) : Terrain_zone.maps =
  { forms = own.map; forms_ground = l.own_ground; relief = relief.map; a = l.a; b = l.b; c = l.c; ground = l.ground }

(* [labels] has status 1 when a map could not be moved, and is then that of maps without rows. *)
type answer = { moved_own : Regrid.outcome; moved_cover : Regrid.outcome; labels : Terrain_labels.outcome }

let[@def] all_right (e : edge) (rule : Terrain_spec.rule) (c : Terrain_spec.centres) (l : site) (size : int) (o : answer) =
  Regrid.right e (for_own l) o.moved_own && Regrid.right e (for_cover l) o.moved_cover
  && (if o.moved_own.status = 0 && o.moved_cover.status = 0 then
        Terrain_labels.right rule c (maps_of l o.moved_own o.moved_cover) size o.labels
      else o.labels.status = 1)

(* {1 What it says} *)

let (same_place @ total) (z : Zone.rows) (r : int) (i : int) : {u : unit | Terrain_zone.at z r i = Regrid.at z r i} =
  Terrain_zone.at_def z r i; Regrid.at_def z r i

(* With labels, every pixel of the land cover inside the watershed was counted with the landform of the
   source pixel ([y], [x]) that holds its centre. *)
let (counted_with @ total) (e : edge) (rule : Terrain_spec.rule) (c : Terrain_spec.centres) (l : site) (size : int)
    (o : {o : answer | all_right e rule c l size o && o.labels.status = 0})
    (r : {r : int | 0 <= r && r < l.cover.rows.size}) (i : {i : int | 0 <= i && i < l.cover.cols.size && Terrain_zone.at l.a r i <> 15})
    (y : {y : int | 0 <= y && y < l.source.rows.size && inside e l.source.rows y (Twice.centre l.cover.rows r)})
    (x : {x : int | 0 <= x && x < l.source.cols.size && inside e l.source.cols x (Twice.centre l.cover.cols i)}) :
    {u : unit | Terrain_zone.at (maps_of l o.moved_own o.moved_cover).relief r i = Zone.meaning true (Terrain_zone.at l.landforms y x)
      && Terrain_labels.right rule c (maps_of l o.moved_own o.moved_cover) size o.labels} =
  all_right_def e rule c l size o; for_cover_def l; for_own_def l; maps_of_def l o.moved_own o.moved_cover;
  arrives e (for_cover l) o.moved_cover r i y x;
  same_place l.a r i; same_place l.landforms y x; same_place o.moved_cover.map r i;
  carried_def (Regrid.at l.a r i) (Regrid.at l.landforms y x)

(* A window of the source's own grid has the source's own values: row [r] of the window is row [top + r]. *)
let (own_values @ total) (e : edge) (l : site) (top : {t : int | 0 <= t && t <= 1_000_000_000}) (left : {t : int | 0 <= t && t <= 1_000_000_000})
    (h : int) (w : int)
    (o : {o : Regrid.answer | Regrid.right e (for_own l) o
      && l.own.rows === Grid_laws.Window.window l.source.rows top h && l.own.cols === Grid_laws.Window.window l.source.cols left w})
    (r : {r : int | 0 <= r && r < l.own.rows.size && r < 1_000_000_000 && top + r < l.source.rows.size})
    (i : {i : int | 0 <= i && i < l.own.cols.size && i < 1_000_000_000 && left + i < l.source.cols.size}) :
    {u : unit | Regrid.at o.map r i = carried (Regrid.at l.own_outline r i) (Regrid.at l.landforms (top + r) (left + i))} =
  for_own_def l; right_def e (for_own l) o; accepted_def (for_own l); fits_def l.landforms l.source;
  Grid_laws.Window.same_centre l.source.rows top h r; Grid_laws.Window.same_centre l.source.cols left w i;
  Grid_laws.itself e l.source.rows (top + r); Grid_laws.itself e l.source.cols (left + i);
  arrives e (for_own l) o r i (top + r) (left + i)

(* {1 Code} *)

(* The answer without maps: status 1, and no number. *)
let (refusal @ total) (u : unit) : {o : Terrain_labels.outcome | o.status = 1} =
  let none = Terrain_labels.blank_of 5 in let seven = Terrain_labels.blank_of 7 in
  { Terrain_labels.status = 1; plains_zone = nothing; slopes_zone = nothing; terrain = none; plains = seven; slopes = seven }

let labels (e : edge) (rule : Terrain_spec.rule) (c : Terrain_spec.centres) (l : site) (size : int) :
    {o : answer | all_right e rule c l size o} =
  let own = regrid e (let m = { from = l.landforms; source = l.source; target = l.own; outline = l.own_outline } in ghost_ (for_own_def l); m) in
  let relief = regrid e (let m = { from = l.landforms; source = l.source; target = l.cover; outline = l.a } in ghost_ (for_cover_def l); m) in
  ghost_ (for_own_def l; for_cover_def l);
  let result =
    if own.status = 0 && relief.status = 0 then begin
      let m : Terrain_zone.maps = { forms = own.map; forms_ground = l.own_ground; relief = relief.map; a = l.a; b = l.b; c = l.c;
        ground = l.ground } in
      ghost_ (maps_of_def l own relief);
      { moved_own = own; moved_cover = relief; labels = Terrain_labels.terrain_labels rule c m size }
    end else { moved_own = own; moved_cover = relief; labels = refusal () } in
  ghost_ (all_right_def e rule c l size result);
  result
