(* The same for change_source.ml. *)
open Outline_spec
open Shared_terrain
open Change_source

(* The ground area of all pixels of the plane with code [g], and with 15 for [g] of all pixels of the watershed. *)
let[@def] o_area_of (s : source) (t : int) (g : int) = everywhere (code_at s t) (ground_at s.ground) g

let[@def] o_table_right (s : source) (t : int) (x : Change_table.table) =
  x.c1 = o_area_of s t 1 && x.c2 = o_area_of s t 2 && x.c3 = o_area_of s t 3 && x.c4 = o_area_of s t 4 && x.c5 = o_area_of s t 5
  && x.c6 = o_area_of s t 6 && x.c7 = o_area_of s t 7 && x.c8 = o_area_of s t 8 && x.c9 = o_area_of s t 9
  && x.other = o_area_of s t 10 && x.missing = o_area_of s t 14 && x.total = o_area_of s t 15 && x.changed = all_changes t x
  && x.total = x.c1 + (x.c2 + x.c3 + x.c4 + x.c5 + x.c6) + (x.c7 + x.c8 + x.c9) + x.other + x.missing

let[@def] o_right (s : source) (a : answer) =
  match a with
  | Figures x -> accepted s && grounded s && o_table_right s 0 x.urban && o_table_right s 1 x.farmland && o_table_right s 2 x.trees_lost
    && o_table_right s 3 x.trees_gained && o_table_right s 4 x.crops && o_table_right s 5 x.shrub
  | Refused Numbers -> not (numbers s)
  | Refused Years -> not (periods s)
  | Refused Grids -> not (one_grid s)
  | Refused Bytes -> not (whole_files s)
  | Refused (Outline o) -> (match o with Outline _ -> false | _ -> Outline_answer.right (grid s) (region s) o)
  | Refused (Ground w) -> Outline_answer.right (grid s) (region s) (Outline w) && not (has_ground s.ground w.row w.height)

