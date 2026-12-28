(* The program: from the files to the areas of change, by the parts that are proved elsewhere. *)
open Outline_spec
open Shared_sums
open Shared_terrain
open Change_source

(* {1 One theme} *)

(* The maps of the six rasters in the window [w]. *)
let[@def] maps_of (s : source) (w : Outline_answer.window) (y : Change_kernel.years) =
  let g : grid = grid s in let o : region = region s in
  map_of g o s.a w y.a && map_of g o s.b w y.b && map_of g o s.c w y.c && map_of g o s.d w y.d && map_of g o s.e w y.e
    && map_of g o s.f w y.f

(* The code of a pixel, from the maps. *)
let[@inline] (code @ total) (s : source) (t : Change_spec.theme) (g : {g : grid | g === grid s})
    (o : {o : region | o === region s})
    (w : {w : Outline_answer.window | Outline_answer.window_right g o w}) (y : {y : Change_kernel.years | maps_of s w y})
      (p : place) :
    {v : Zone.code | v = (code_at s t) p} =
  ghost_ (maps_of_def s w y; code_at_def s t p);
  let a = look g o s.a w y.a p in let b = look g o s.b w y.b p in let c = look g o s.c w y.c p in
  let d = look g o s.d w y.d p in let e = look g o s.e w y.e p in let f = look g o s.f w y.f p in
  ghost_ (code_of_def g o s.a p; code_of_def g o s.b p; code_of_def g o s.c p; code_of_def g o s.d p; code_of_def g o s.e p;
    code_of_def g o s.f p;
          Change_laws.code_meaning t (belongs g o p.r p.c) (value_of s.a p) (value_of s.b p) (value_of s.c p) (value_of s.d p)
            (value_of s.e p) (value_of s.f p));
  Change_kernel.code_of t (a <> 15) a b c d e f

let rec (row_right @ total) (s : source) (t : Change_spec.theme)
    (w : {w : Outline_answer.window | Outline_answer.window_right (grid s) (region s) w})
    (y : {y : Change_kernel.years | maps_of s w y}) (z : Zone.row) (i : {i : int | 0 <= i && i < w.height})
    (a : {v : Zone.row | Outline_map.item y.a i === Some v}) (b : {v : Zone.row | Outline_map.item y.b i === Some v})
    (c : {v : Zone.row | Outline_map.item y.c i === Some v}) (d : {v : Zone.row | Outline_map.item y.d i === Some v})
    (e : {v : Zone.row | Outline_map.item y.e i === Some v}) (f : {v : Zone.row | Outline_map.item y.f i === Some v})
    (n : {n : int | 0 <= n && n <= w.width && row_is z (code_at s t) (w.row + i) w.col n}) :
    {u : unit | Change_kernel.row_holds t a b c d e f z n} =
  Change_kernel.row_holds_def t a b c d e f z n; row_is_def z (code_at s t) (w.row + i) w.col n;
  if n = 0 then () else begin
    let j = n - 1 in let g = grid s in let o = region s in let p = { r = w.row + i; c = w.col + j } in
    row_right s t w y z i a b c d e f j; maps_of_def s w y;
    at_place g o s.a w y.a i j; at_place g o s.b w y.b i j; at_place g o s.c w y.c i j;
    at_place g o s.d w y.d i j; at_place g o s.e w y.e i j; at_place g o s.f w y.f i j;
    code_of_def g o s.a p; code_of_def g o s.b p; code_of_def g o s.c p; code_of_def g o s.d p; code_of_def g o s.e p;
      code_of_def g o s.f p;
    let inside = belongs g o p.r p.c in
    Zone.meaning_def inside (value_of s.a p); Zone.meaning_def inside (value_of s.b p); Zone.meaning_def inside (value_of s.c p);
    Zone.meaning_def inside (value_of s.d p); Zone.meaning_def inside (value_of s.e p); Zone.meaning_def inside (value_of s.f p);
    Change_laws.code_meaning t inside (value_of s.a p) (value_of s.b p) (value_of s.c p) (value_of s.d p) (value_of s.e p)
      (value_of s.f p);
    code_at_def s t p;
    Change_kernel.agree_def (Zone.pixel a j) (Zone.pixel b j) (Zone.pixel c j) (Zone.pixel d j) (Zone.pixel e j) (Zone.pixel f j)
  end
[@@decreases let n : int = n in n]

let rec (rows_right @ total) (s : source) (t : Change_spec.theme)
    (w : {w : Outline_answer.window | Outline_answer.window_right (grid s) (region s) w})
    (y : {y : Change_kernel.years | maps_of s w y})
    (z : {z : Zone.rows | Iarray.length z = w.height && rows_are z (code_at s t) w.row w.col w.width w.height})
      (n : {n : int | 0 <= n && n <= w.height}) :
    {u : unit | Change_kernel.lines_hold t y z n} =
  Change_kernel.lines_hold_def t y z n;
  if n = 0 then () else begin
    let i = n - 1 in let g = grid s in let o = region s in
    rows_right s t w y z i; maps_of_def s w y; Outline_answer.window_right_def g o w;
    map_of_def g o s.a w y.a; map_of_def g o s.b w y.b; map_of_def g o s.c w y.c;
    map_of_def g o s.d w y.d; map_of_def g o s.e w y.e; map_of_def g o s.f w y.f;
    let row (q : file) (m : {m : Zone.rows | map_of g o q w m}) :
        {u : unit | match Outline_map.item m i with Some a -> Iarray.length a = w.width | None -> false} =
      map_of_def g o q w m; Outline_map.row_is g o (raster_of q) m w.row w.col w.width 0 i in
    row s.a y.a; row s.b y.b; row s.c y.c; row s.d y.d; row s.e y.e; row s.f y.f;
    Outline_map.item_def y.a i; Outline_map.item_def y.b i; Outline_map.item_def y.c i;
    Outline_map.item_def y.d i; Outline_map.item_def y.e i; Outline_map.item_def y.f i; Outline_map.item_def z i;
    rows_place z (code_at s t) w.row w.col w.width w.height i; Change_kernel.line_holds_def t y z i;
    row_right s t w y (Iarray.Refined.get z i) i (Iarray.Refined.get y.a i) (Iarray.Refined.get y.b i) (Iarray.Refined.get y.c i)
      (Iarray.Refined.get y.d i) (Iarray.Refined.get y.e i) (Iarray.Refined.get y.f i) w.width
  end
[@@decreases let n : int = n in n]

let (code_outside @ total) (s : source) (t : Change_spec.theme)
    (w : {w : Outline_answer.window | Outline_answer.window_right (grid s) (region s) w}) (r : int)
    (c : {c : int | out w.row w.height w.col w.width r c}) : {u : unit | (code_at s t) { r; c } = 15} =
  let p = { r; c } in
  beyond (grid s) (region s) w r c; code_at_def s t p;
  Change_spec.code_def t false (value_of s.a p) (value_of s.b p) (value_of s.c p) (value_of s.d p) (value_of s.e p)
    (value_of s.f p)

let theme (s : source) (ground : (int -> int) @ total) (t : Change_spec.theme)
    (g : {g : grid | g === grid s}) (o : {o : region | o === region s})
    (w : {w : Outline_answer.window | Outline_answer.window_right g o w}) (y : {y : Change_kernel.years | maps_of s w y})
    (cells : {a : Zone.areas | Iarray.length a = w.height && cells_are a ground w.row w.height}) :
    {x : Change_table.table | table_right s ground t x} =
  ghost_ (Outline_answer.window_right_def g o w);
  let at = code_at s t in
  let (value @ total) (p : place) : {v : Zone.code | v = at p} = code s t g o w y p in
  let z : {z : Zone.rows | Iarray.length z = w.height && rows_are z at w.row w.col w.width w.height} =
    rows at value w.row w.col w.width w.height in
  ghost_ (rows_right s t w y z w.height; Change_kernel.holds_def t y z; maps_of_def s w y;
          map_of_def g o s.a w y.a; map_of_def g o s.b w y.b; map_of_def g o s.c w y.c;
          map_of_def g o s.d w y.d; map_of_def g o s.e w y.e; map_of_def g o s.f w y.f);
  let x = Change_table.table t y z cells in
  ghost_ (
    let outside (r : int) (c : {c : int | out w.row w.height w.col w.width r c}) : {u : unit | at { r; c } = 15} =
      code_outside s t w r c in
    let area (k : {k : int | k <> 15}) : {u : unit | Zone.area z cells k w.height = area_of s ground t k
        && Laws.below z cells 15 w.height = area_of s ground t 15} =
      area_of_def s ground t k; area_of_def s ground t 15; plane at ground z cells k w.row w.col w.width w.height outside in
    area 1; area 2; area 3; area 4; area 5; area 6; area 7; area 8; area 9; area 10; area 14;
    Change_table.tells_def t z cells x; Change_table.complete_def t z cells x; Change_table.changes t z cells w.height;
      all_changes_def t x; table_right_def s ground t x);
  x

(* {1 All of it} *)

(* What is wrong with the input, before any pixel is looked at. *)
let checked (s : source) :
    {a : refusal option | match a with
      | None -> accepted s | Some x -> right s (Refused x) && (match x with Ground _ | Outline _ -> false | _ -> true)} =
  ghost_ (accepted_def s; right_def s (Refused Numbers); right_def s (Refused Years); right_def s (Refused Grids);
    right_def s (Refused Bytes));
  if not (numbers s) then Some Numbers else if not (periods s) then Some Years else if not (one_grid s) then Some Grids
  else if not (whole_files s) then Some Bytes else None

(* The figures of accepted input, with any area for each row. [cells] has those of the rows of the smallest window. *)
let figures (s : {s : source | accepted s}) (ground : (int -> int) @ total)
    (w : {w : Outline_answer.window | Outline_answer.window_right (grid s) (region s) w})
    (cells : {a : Zone.areas | Iarray.length a = w.height && cells_are a ground w.row w.height}) :
    {x : figures | figures_right s ground x} =
  let g = grid s in let o = region s in
  ghost_ (accepted_def s; whole_files_def s);
  let y : Change_kernel.years = { a = map g o s.a w; b = map g o s.b w; c = map g o s.c w; d = map g o s.d w;
    e = map g o s.e w; f = map g o s.f w } in
  ghost_ (maps_of_def s w y);
  let x = { urban = theme s ground 0 g o w y cells; farmland = theme s ground 1 g o w y cells;
    trees_lost = theme s ground 2 g o w y cells; trees_gained = theme s ground 3 g o w y cells;
    crops = theme s ground 4 g o w y cells; shrub = theme s ground 5 g o w y cells } in
  ghost_ (figures_right_def s ground x); x

(* No pixel of the watershed is in a row with 1, when the rows of the window have 0. *)
let (covers @ total) (s : source) (w : {w : Outline_answer.window | Outline_answer.window_right (grid s) (region s) w})
    (lack : (int -> int) @ total)
    (has : ((r : {r : int | w.row <= r && r < w.row + w.height}) -> {u : unit | lack r = 0}) @ total) :
    {u : unit | everywhere (code_at s 0) lack 15 = 0} =
  let at = code_at s 0 in
  let (outside @ total) (r : int) (c : {c : int | out w.row w.height w.col w.width r c}) : {u : unit | at { r; c } = 15} =
    code_outside s 0 w r c in
  window_lacks_none at lack w.row w.height w.col w.width has outside

let change (s : source) : {a : answer | right s a} =
  let refuse (r : {r : refusal | right s (Refused r)}) : {a : answer | right s a} = Refused r in
  match checked s with
  | Some r -> refuse r
  | None ->
    let g = grid s in let o = region s in
    let found = Outline_kernel.outline g o in
    match found with
    | Outline w ->
      ghost_ (Outline_answer.right_def g o found; Outline_answer.window_right_def g o w; right_def s (Refused (Ground w)));
      if not (has_ground s.ground w.row w.height) then refuse (Ground w)
      else begin
        let at = ground_at s.ground in
        let x = figures s at w (part_of_ground s.ground w.row w.height) in
        ghost_ (
          let y = lacks s.ground in
          let (has @ total) (i : {i : int | w.row <= i && i < w.row + w.height}) : {u : unit | y i = 0} =
            row_has_ground s.ground w.row w.height (i - w.row) in
          covers s w y has; grounded_def s; all_have_ground_def (code_at s 0) s.ground; right_def s (Figures x));
        Figures x
      end
    | _ -> ghost_ (right_def s (Refused (Outline found))); refuse (Outline found)
