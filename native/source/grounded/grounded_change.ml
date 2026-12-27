(* Areas of change of land cover without ground areas in the input: ../change with the area of each row worked out from the
   corner of the first raster. Definition, laws and code.

   What [Change_source] says of codes, numbers, years and grids is used as it is. *)
open Shared_terrain
open Change_source
open Plane

(* {1 What goes in}  As in [Change_source], without the ground areas. *)
type input = { outline : outline; a : file; b : file; c : file; d : file; e : file; f : file }

let[@def] with_ground (i : input) (g : ground) : source =
  { outline = i.outline; a = i.a; b = i.b; c = i.c; d = i.d; e = i.e; f = i.f; ground = g }

(* The source for the definitions of [Change_source] that use no area. It has none. *)
let[@def] bare (i : input) : source = with_ground i (nothing ())

(* {1 The figures} *)

(* The ground area of all pixels of the plane with code [g], and with 15 for [g] of all pixels of the watershed. *)
let[@def] theme_area (i : input) (t : int) (g : int) = everywhere (code_at (bare i) t) (area_in i.a.corner) g

let[@def] theme_right (i : input) (t : int) (x : Change_table.table) =
  x.c1 = theme_area i t 1 && x.c2 = theme_area i t 2 && x.c3 = theme_area i t 3 && x.c4 = theme_area i t 4
      && x.c5 = theme_area i t 5
  && x.c6 = theme_area i t 6 && x.c7 = theme_area i t 7 && x.c8 = theme_area i t 8 && x.c9 = theme_area i t 9
  && x.other = theme_area i t 10 && x.missing = theme_area i t 14 && x.total = theme_area i t 15 && x.changed = all_changes t x
  && x.total = x.c1 + (x.c2 + x.c3 + x.c4 + x.c5 + x.c6) + (x.c7 + x.c8 + x.c9) + x.other + x.missing

(* {1 Answers} *)

type refusal =
  | Not of Change_source.refusal              (* for a reason of [Change_source], which is not a ground area *)
  | No_area of window * Earth.lack            (* a row of the smallest window has pixels without an area, and why *)
type answer = Figures of figures | Refused of refusal

let[@def] refusal_right (i : input) (r : refusal) =
  match r with
  | Not (Ground _) -> false
  | Not r -> Change_source.right (bare i) (Refused r)
  | No_area (w, l) -> accepted (bare i) && lacks_area i.a.corner (region (bare i)) w l

let[@def] is_answer (i : input) (a : answer) =
  match a with
  | Refused r -> refusal_right i r
  | Figures x -> accepted (bare i) && all_have (code_at (bare i) 0) i.a.corner && theme_right i 0 x.urban
    && theme_right i 1 x.farmland && theme_right i 2 x.trees_lost && theme_right i 3 x.trees_gained && theme_right i 4 x.crops
    && theme_right i 5 x.shrub

(* {1 The same with the array}  Used in the proofs only. *)

(* An input, and an array with the area of each row of the smallest window. *)
type case = { i : input; w : window; g : ground }
let[@def] served (k : case) = ready k.i.a.corner (region (bare k.i)) k.w k.g
type good_case = {k : case | served k}
let[@def] given (k : case) : source = with_ground k.i k.g

let (sources @ total) (k : case) : {u : unit | let s = given k in let b = bare k.i in
    grid s === grid b && region s === region b && s.a === k.i.a && b.a === k.i.a && s.b === b.b && s.c === b.c && s.d === b.d
    && s.e === b.e && s.f === b.f && s.ground === k.g && s.outline === b.outline && grid b === grid_of k.i.a.corner} =
  given_def k; bare_def k.i; with_ground_def k.i k.g; with_ground_def k.i (nothing ());
  grid_def (given k); grid_def (bare k.i); region_def (given k); region_def (bare k.i)

(* Each pixel has the same code, and one that is inside has the same area. *)
let (pixel_same @ total) (k : good_case) (t : Change_spec.theme) (p : place) :
    {u : unit | (code_at (given k) t) p = (code_at (bare k.i) t) p && ((code_at (given k) t) p = 15
      || ((ground_at k.g) p.r = (area_in k.i.a.corner) p.r && (lacks k.g) p.r = (no_area k.i.a.corner) p.r))} =
  let s = given k in let b = bare k.i in
  sources k; served_def k; code_at_def s t p; code_at_def b t p; inside_same k.i.a.corner (region b) k.w k.g p;
  Change_spec.code_def t (Outline_spec.belongs (grid s) (region s) p.r p.c) (value_of s.a p) (value_of s.b p) (value_of s.c p)
    (value_of s.d p) (value_of s.e p) (value_of s.f p)

let (area_is @ total) (k : good_case) (t : Change_spec.theme) (g : int) :
    {u : unit | Change_source.area_of (given k) t g = theme_area k.i t g} =
  Change_source.area_of_def (given k) t g; theme_area_def k.i t g; sources k;
  let a = code_at (given k) t in let b = code_at (bare k.i) t in let x = ground_at k.g in let y = area_in k.i.a.corner in
  let (same @ total) (p : place) : {u : unit | a p = b p && (a p = 15 || x p.r = y p.r)} = pixel_same k t p in
  area_same a b x y g same

let (table_is @ total) (k : good_case) (t : Change_spec.theme) (x : Change_table.table) :
    {u : unit | Change_source.table_right (given k) t x = theme_right k.i t x} =
  Change_source.table_right_def (given k) t x; theme_right_def k.i t x;
  area_is k t 1; area_is k t 2; area_is k t 3; area_is k t 4; area_is k t 5; area_is k t 6; area_is k t 7; area_is k t 8;
  area_is k t 9; area_is k t 10; area_is k t 14; area_is k t 15

let (grounded_is @ total) (k : good_case) : {u : unit | grounded (given k) = all_have (code_at (bare k.i) 0) k.i.a.corner} =
  let a = code_at (given k) 0 in let b = code_at (bare k.i) 0 in
  grounded_def (given k); all_have_ground_def a k.g; all_have_def b k.i.a.corner; sources k;
  let x = lacks k.g in let y = no_area k.i.a.corner in
  let (same @ total) (p : place) : {u : unit | a p = b p && (a p = 15 || x p.r = y p.r)} = pixel_same k 0 p in
  area_same a b x y 15 same

let (accepted_is @ total) (k : case) : {u : unit | let s = given k in let b = bare k.i in accepted s = accepted b
    && numbers s = numbers b && periods s = periods b && one_grid s = one_grid b && whole_files s = whole_files b} =
  let s = given k in let b = bare k.i in
  sources k; accepted_def s; accepted_def b; numbers_def s; numbers_def b; periods_def s; periods_def b; one_grid_def s;
  one_grid_def b; whole_files_def s; whole_files_def b

(* Figures are right with the array exactly when they are right without it. *)
let (same_figures @ total) (k : good_case) (x : figures) :
    {u : unit | Change_source.right (given k) (Figures x) = is_answer k.i (Figures x)} =
  Change_source.right_def (given k) (Figures x); is_answer_def k.i (Figures x); accepted_is k; grounded_is k;
  table_is k 0 x.urban; table_is k 1 x.farmland; table_is k 2 x.trees_lost; table_is k 3 x.trees_gained; table_is k 4 x.crops;
  table_is k 5 x.shrub

let[@def] seen (a : Change_source.answer) : answer = match a with Figures x -> Figures x | Refused r -> Refused (Not r)

let (carried @ total) (k : good_case) (a : {a : Change_source.answer | Change_source.right (given k) a}) :
    {u : unit | is_answer k.i (seen a)} =
  let s = given k in let b = bare k.i in seen_def a;
  match a with
  | Figures x -> same_figures k x
  | Refused r ->
    let n : refusal = Not r in
    accepted_is k; sources k; Change_source.right_def s a; Change_source.right_def b (Refused r); refusal_right_def k.i n;
    is_answer_def k.i (Refused n);
    match r with
    | Ground v -> served_def k; never_bare k.i.a.corner (region b) k.w k.g v
    | _ -> ()

(* {1 The program} *)

let change (i : input) : {a : answer | is_answer i a} =
  let b = bare i in
  let refuse (r : {r : refusal | refusal_right i r}) : {a : answer | is_answer i a} =
    let a : answer = Refused r in ghost_ (is_answer_def i a); a in
  let reason (r : {r : Change_source.refusal | Change_source.right b (Refused r)
      && (match r with Ground _ -> false | _ -> true)}) :
      {a : answer | is_answer i a} = ghost_ (refusal_right_def i (Not r)); refuse (Not r) in
  ghost_ (accepted_def b; numbers_def b; bare_def i; with_ground_def i (nothing ()); grid_def b;
    Change_source.right_def b (Refused Numbers); Change_source.right_def b (Refused Years);
    Change_source.right_def b (Refused Grids); Change_source.right_def b (Refused Bytes));
  if not (numbers b) then reason Numbers
  else if not (periods b) then reason Years
  else if not (one_grid b) then reason Grids
  else if not (whole_files b) then reason Bytes
  else match find i.a.corner (region b) with
    | Outside o -> ghost_ (Change_source.right_def b (Refused (Outline o))); reason (Outline o)
    | Bare (v, l) -> ghost_ (refusal_right_def i (No_area (v, l))); refuse (No_area (v, l))
    | Found (w, g) ->
      let k : case = { i; w; g } in
      ghost_ (served_def k);
      let a = Change_join.change (given k) in ghost_ (carried k a); seen a
