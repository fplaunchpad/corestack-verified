(* The same for grounded_change.ml. *)
open Shared_terrain
open Change_source
open Plane
open Grounded_change

(* {1 The figures} *)

(* The ground area of all pixels of the plane with code [g], and with 15 for [g] of all pixels of the watershed. *)
let[@def] o_theme_area (i : input) (t : int) (g : int) = everywhere (code_at (bare i) t) (area_in i.a.corner) g

let[@def] o_theme_right (i : input) (t : int) (x : Change_table.table) =
  x.c1 = o_theme_area i t 1 && x.c2 = o_theme_area i t 2 && x.c3 = o_theme_area i t 3 && x.c4 = o_theme_area i t 4
      && x.c5 = o_theme_area i t 5
  && x.c6 = o_theme_area i t 6 && x.c7 = o_theme_area i t 7 && x.c8 = o_theme_area i t 8 && x.c9 = o_theme_area i t 9
  && x.other = o_theme_area i t 10 && x.missing = o_theme_area i t 14 && x.total = o_theme_area i t 15 && x.changed = all_changes t x
  && x.total = x.c1 + (x.c2 + x.c3 + x.c4 + x.c5 + x.c6) + (x.c7 + x.c8 + x.c9) + x.other + x.missing

let[@def] o_refusal_right (i : input) (r : refusal) =
  match r with
  | Not (Ground _) -> false
  | Not r -> Old_change.o_right (bare i) (Refused r)
  | No_area (w, l) -> accepted (bare i) && lacks_area i.a.corner (region (bare i)) w l

let[@def] o_is_answer (i : input) (a : answer) =
  match a with
  | Refused r -> o_refusal_right i r
  | Figures x -> accepted (bare i) && all_have (code_at (bare i) 0) i.a.corner && o_theme_right i 0 x.urban
    && o_theme_right i 1 x.farmland && o_theme_right i 2 x.trees_lost && o_theme_right i 3 x.trees_gained && o_theme_right i 4 x.crops
    && o_theme_right i 5 x.shrub

