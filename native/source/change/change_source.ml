(* Areas of change of land cover, from the numbers and bytes of the files to the figures. *)
open Outline_spec
open Shared_terrain

(* {1 What goes in}  The outline of a watershed, a raster of land cover for each of six years, the early ones first, and the
   ground area of a pixel for each row of their grid. *)
type source = {
  outline : outline; a : file; b : file; c : file; d : file; e : file; f : file; ground : ground }

(* {1 What is accepted} *)

let[@def] numbers (s : source) = good_corner s.a.corner && all_taken s.outline

(* Three years in a row, and then three more. *)
let[@def] periods (s : source) =
  good_year s.a.year && good_year s.f.year &&
  s.b.year = s.a.year + 1 && s.c.year = s.b.year + 1 && s.c.year < s.d.year && s.e.year = s.d.year + 1 && s.f.year = s.e.year + 1

let[@def] one_grid (s : source) =
  same_grid s.a s.b && same_grid s.a s.c && same_grid s.a s.d && same_grid s.a s.e && same_grid s.a s.f

let[@def] whole_files (s : source) =
  Outline_map.whole (raster_of s.a) && Outline_map.whole (raster_of s.b) && Outline_map.whole (raster_of s.c)
  && Outline_map.whole (raster_of s.d) && Outline_map.whole (raster_of s.e) && Outline_map.whole (raster_of s.f)

(* {1 The figures} *)

let[@def] grid (s : source) = grid_of s.a.corner
let[@def] region (s : source) = region_of s.outline

(* The code of change of a pixel, from the six values that the rasters have in its place. *)
let[@def] code_at (s : source) (t : int) (p : place) =
  Change_spec.code t (belongs (grid s) (region s) p.r p.c) (value_of s.a p) (value_of s.b p) (value_of s.c p)
    (value_of s.d p) (value_of s.e p) (value_of s.f p)

(* The ground area of all pixels of the plane with code [g], and with 15 for [g] of all pixels of the watershed. [ground] is the
   area of a pixel of each row. *)
let[@def] area_of (s : source) (ground : (int -> int) @ total) (t : int) (g : int) = everywhere (code_at s t) ground g

(* The sum of the areas of those codes that stand for a change. *)
let[@def] all_changes (t : int) (x : Change_table.table) =
  if t = 4 then x.c1 + (x.c2 + x.c3 + x.c4 + x.c5 + x.c6) else (x.c2 + x.c3 + x.c4 + x.c5 + x.c6) + (x.c7 + x.c8 + x.c9)

let[@def] table_right (s : source) (ground : (int -> int) @ total) (t : int) (x : Change_table.table) =
  let area (g : int) : int = area_of s ground t g in
  x.c1 = area 1 && x.c2 = area 2 && x.c3 = area 3 && x.c4 = area 4 && x.c5 = area 5 && x.c6 = area 6 && x.c7 = area 7
  && x.c8 = area 8 && x.c9 = area 9 && x.other = area 10 && x.missing = area 14 && x.total = area 15
  && x.changed = all_changes t x
  && x.total = x.c1 + (x.c2 + x.c3 + x.c4 + x.c5 + x.c6) + (x.c7 + x.c8 + x.c9) + x.other + x.missing

(* Themes 0 to 5 of [Change_spec]. *)
type figures = {
  urban : Change_table.table; farmland : Change_table.table; trees_lost : Change_table.table; trees_gained : Change_table.table;
  crops : Change_table.table; shrub : Change_table.table }

let[@def] figures_right (s : source) (ground : (int -> int) @ total) (x : figures) =
  table_right s ground 0 x.urban && table_right s ground 1 x.farmland && table_right s ground 2 x.trees_lost
  && table_right s ground 3 x.trees_gained && table_right s ground 4 x.crops && table_right s ground 5 x.shrub

(* {1 Answers} *)

type refusal =
  | Numbers                                     (* a number is no multiple of the unit, or a pixel has no size *)
  | Years
  | Grids
  | Bytes                                       (* a raster has another size than its data *)
  | Outline of Outline_answer.answer            (* too large or too far, with corners that show it *)
  | Ground of Outline_answer.window             (* the smallest window, with a row that has no area *)

(* Each pixel of the watershed has a ground area. Which pixels are in it is the same for all themes. *)
let[@def] grounded (s : source) = all_have_ground (code_at s 0) s.ground

type answer = Figures of figures | Refused of refusal

let[@def] accepted (s : source) = numbers s && periods s && one_grid s && whole_files s

let[@def] right (s : source) (a : answer) =
  match a with
  | Figures x -> let ground = ground_at s.ground in accepted s && grounded s && figures_right s ground x
  | Refused Numbers -> not (numbers s)
  | Refused Years -> not (periods s)
  | Refused Grids -> not (one_grid s)
  | Refused Bytes -> not (whole_files s)
  | Refused (Outline o) -> (match o with Outline _ -> false | _ -> Outline_answer.right (grid s) (region s) o)
  | Refused (Ground w) -> Outline_answer.right (grid s) (region s) (Outline w) && not (has_ground s.ground w.row w.height)

(* {1 What it says} *)

(* The changed area is that of the codes that [Change_laws.changed] names. *)
let (changes_are @ total) (t : Change_spec.theme) (x : Change_table.table) :
    {u : unit | all_changes t x = (if Change_laws.changed t 1 then x.c1 else 0) + (if Change_laws.changed t 2 then x.c2 else 0)
      + (if Change_laws.changed t 3 then x.c3 else 0) + (if Change_laws.changed t 4 then x.c4 else 0)
      + (if Change_laws.changed t 5 then x.c5 else 0) + (if Change_laws.changed t 6 then x.c6 else 0)
      + (if Change_laws.changed t 7 then x.c7 else 0) + (if Change_laws.changed t 8 then x.c8 else 0)
      + (if Change_laws.changed t 9 then x.c9 else 0)} =
  all_changes_def t x; Change_laws.changed_def t 1; Change_laws.changed_def t 2; Change_laws.changed_def t 3;
  Change_laws.changed_def t 4; Change_laws.changed_def t 5; Change_laws.changed_def t 6; Change_laws.changed_def t 7;
  Change_laws.changed_def t 8; Change_laws.changed_def t 9

(* Accepted input with an outline that fits in some window is refused only when a row of the smallest window has no area. *)
let (answered @ total) (s : {s : source | accepted s}) (a : {a : answer | right s a})
    (w : {w : Outline_answer.window | Outline_answer.window_right (grid s) (region s) w}) :
    {u : unit | match a with Figures _ -> true | Refused (Ground _) -> true | _ -> false} =
  accepted_def s; right_def s a;
  match a with
  | Refused (Outline o) -> Outline_window.one_answer (grid s) (region s) w o
  | _ -> ()
