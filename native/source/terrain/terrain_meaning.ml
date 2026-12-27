(* What the contract of the terrain labels means: which year, grid, landform and ground area each figure is of. *)
open Outline_spec
open Shared_terrain
open Terrain_source

(* {1 What is accepted} *)
let (accepted_is @ total) (c : Terrain_spec.centres) (s : {s : source | accepted c s}) :
    {u : unit | 0 <= s.a.year && s.a.year < s.b.year && s.b.year < s.c.year && s.c.year <= 9999
      && Shared_meaning.region_says s.outline (region s) && Shared_meaning.grid_says s.a.corner (grid s)
      && (match s.landforms with Raster f -> Shared_meaning.grid_says f.corner (own_grid s)
        | Map m -> Shared_meaning.grid_says m.corner (own_grid s) && 0 <= m.top && 0 <= m.left)
      && same_grid s.a s.b && same_grid s.a s.c} =
  accepted_def c s; numbers_def s; in_order_def s; one_grid_def s; own_corner_def s; whole_files_def s; good_year_def s.a.year;
  good_year_def s.c.year; grid_def s; own_grid_def s; region_def s; Shared_meaning.region_is s.outline;
  Shared_meaning.grid_is s.a.corner; Shared_meaning.grid_is (own_corner s)

(* {1 The landform of a pixel}  It is that of the pixel ([i], [j]) of the landforms' own grid that has its centre. *)
let (landform_is @ total) (s : source) (p : place) (i : {i : int | 0 <= i && i < 1_000_000_000})
    (j : {j : int | 0 <= j && j < 1_000_000_000
      && Beside.holds (grid_of (own_corner s)) i j (centre_x (grid_of s.a.corner) p.c) (centre_y (grid_of s.a.corner) p.r)}) :
    {u : unit | landform_under s p = landform s { r = i; c = j }} =
  landform_under_def s p; own_grid_def s; grid_def s; under_found (own_grid s) (grid s) p.r p.c i j

(* Row [r] and column [c] of a map are row [top + r] and column [left + c] of the grid. *)
let (map_is @ total) (s : source)
    (m : {m : map | s.landforms === Map m && 0 <= m.top && m.top <= 1_000_000_000 && 0 <= m.left && m.left <= 1_000_000_000})
    (r : {r : int | 0 <= r && r < 40_000}) (c : {c : int | 0 <= c && c < 40_000}) :
    {u : unit | landform s { r = m.top + r; c = m.left + c } = Terrain_zone.at m.codes r c} =
  landform_def s { r = m.top + r; c = m.left + c }

(* In an answer no pixel of the watershed is without a pixel of the map: a [Map] and a [Raster] with the same numbers give the
   same
   landforms. *)
let (all_reached @ total) (s : {s : source | reached s}) (q : {q : place | Shared_meaning.in_plane q
      && belongs (grid s) (region s) q.r q.c})
    (m : {m : map | s.landforms === Map m}) (p : {p : place | p.r = row_under (own_grid s) (grid s) q.r
      && p.c = column_under (own_grid s) (grid s) q.c}) :
    {u : unit | 0 <= p.r && 0 <= p.c && landform_under s q = Terrain_zone.at m.codes (p.r - m.top) (p.c - m.left)
      && Terrain_zone.at m.codes (p.r - m.top) (p.c - m.left) <> 15} =
  let at = unreached s in
  reached_def s; Shared_meaning.in_plane_def q; unreached_def s q; (if at q then there_is at q else ()); row_next_def s q.r;
    column_next_def s q.c;
  unmapped_def s p; landform_under_def s q; landform_def s p

(* {1 The land cover}  The earliest year first. *)
let (years_are @ total) (s : source) (d : Terrain_spec.side) (t : Terrain_spec.tie)
    (p : {p : place | belongs (grid_of s.a.corner) (region_of s.outline) p.r p.c}) :
    {u : unit | (side_at s d t) p = Terrain_spec.code d t true (Zone.meaning true (landform_under s p))
      (Zone.meaning true (value_of s.a p)) (Zone.meaning true (value_of s.b p)) (Zone.meaning true (value_of s.c p))} =
  side_at_def s d t p; relief_at_def s p; grid_def s; region_def s;
  code_of_def (grid s) (region s) s.a p; code_of_def (grid s) (region s) s.b p; code_of_def (grid s) (region s) s.c p

(* {1 The areas}  Landforms are weighed on their own grid, and both sides on that of the land cover. By number each pixel is
   1. The
   least area and the largest one are of ground, in both ways. *)
let (by_area @ total) (s : {s : source | not s.number}) (d : Terrain_spec.side) (t : Terrain_spec.tie) (g : int) (r : int) :
    {u : unit | let own = weigh false s.own_ground in let ground = weigh false s.ground in
      form_area s g = everywhere (form_at s) own g && side_area s d t g = everywhere (side_at s d t) ground g
      && cover_area s g = everywhere (relief_at s) ground g
      && own r = (ground_at s.own_ground) r && ground r = (ground_at s.ground) r} =
  form_area_def s g; side_area_def s d t g; cover_area_def s g; weigh_def false s.own_ground r; weigh_def false s.ground r
let (by_number @ total) (s : {s : source | s.number}) (d : Terrain_spec.side) (t : Terrain_spec.tie) (g : int) (r : int) :
    {u : unit | let own = weigh true s.own_ground in let ground = weigh true s.ground in
      form_area s g = everywhere (form_at s) own g && side_area s d t g = everywhere (side_at s d t) ground g
      && cover_area s g = everywhere (relief_at s) ground g && own r = 1 && ground r = 1} =
  form_area_def s g; side_area_def s d t g; cover_area_def s g; weigh_def true s.own_ground r; weigh_def true s.ground r
let (sizes_are @ total) (s : source) :
    {u : unit | size s = everywhere (relief_at s) (ground_at s.ground) 15
      && own_size s = everywhere (form_at s) (ground_at s.own_ground) 15} = size_def s; own_size_def s
let (small_is @ total) (s : {s : source | small s}) :
    {u : unit | size s <= 400_000_000_000_000 && own_size s <= 400_000_000_000_000} = small_def s
