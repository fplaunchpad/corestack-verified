(* Small and large made-up grids and maps with a known answer. Each check prints a line when it is wrong. *)
open Grid_spec
open Regrid

let bad = ref 0 and done_ = ref 0
let check name ok = incr done_; if not ok then begin incr bad; Printf.printf "WRONG %s\n" name end

let axis o s size : axis = { origin = Bigint.of_int o; step = Bigint.of_int s; size }
let ints a = Iarray.to_list a
let under e s t = ints (sources e s t)
let cuts e s t = ints (Most.cuts e s t)
let map h w (f : int -> int -> int) : Zone.rows = Input.rows h (fun r -> Input.row w (fun i -> f r i <> 15) (fun i -> f r i))
let inside h w : Zone.rows = map h w (fun _ _ -> 1)
let cells (z : Zone.rows) h w = List.init h (fun r -> List.init w (fun i -> value z r i))
let list l : int iarray = Iarray.of_list l
let thirteen = list [1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 11; 12; 13]
let empty (o : Regrid.outcome) = Iarray.length o.map = 0 && Iarray.length o.row_of = 0 && Iarray.length o.col_of = 0
let huge = Bigint.mul (Bigint.of_int max_int) (Bigint.of_int max_int)

let () =
  (* Lines: the examples of rule.md, in halves where they need them. *)
  check "a third, with both ends beyond" (under First (axis 0 3 4) (axis (-1) 1 14) = [-1; 0; 0; 0; 1; 1; 1; 2; 2; 2; 3; 3; 3; -1]);
  check "on lines, first" (under First (axis 0 2 3) (axis (-1) 2 4) = [0; 1; 2; -1]);
  check "on lines, last" (under Last (axis 0 2 3) (axis (-1) 2 4) = [-1; 0; 1; 2]);
  check "coarser" (under First (axis 0 2 2) (axis 0 3 2) = [0; -1]);
  check "cuts on a line, first" (cuts First (axis 0 2 5) (axis 0 5 2) = [0; 2; 5]);
  check "cuts on a line, last" (cuts Last (axis 0 2 5) (axis 0 5 2) = [0; 3; 5]);
  check "all before the source" (under First (axis 100 1 5) (axis 0 1 3) = [-1; -1; -1] && cuts First (axis 100 1 5) (axis 0 1 3) = [0; 0; 0; 0]);
  check "all after the source" (under Last (axis 0 1 5) (axis 100 1 2) = [-1; -1] && cuts Last (axis 0 1 5) (axis 100 1 2) = [5; 5; 5]);
  check "no source pixels" (under First (axis 0 1 0) (axis 0 1 2) = [-1; -1]);
  check "no target pixels" (under First (axis 0 1 2) (axis 0 1 0) = [] && cuts First (axis 0 2 1) (axis 1 1 0) = [0]);
  (* The largest sizes: the last pixels of 10^12, and places far beyond an int. *)
  let n = 1_000_000_000_000 in
  let far : axis = { origin = huge; step = huge; size = n } in
  let end_of o size : axis = Grid_laws.Window.window far (n - o) size in
  check "the last of 10^12" (under First far (end_of 2 3) = [n - 2; n - 1; -1]);
  check "cuts at the end of 10^12" (cuts First far (end_of 2 3) = [n - 2; n - 1; n; n]);
  let tiny : axis = { origin = Bigint.neg huge; step = Bigint.one; size = n } in
  check "a source far below" (under First tiny { origin = Bigint.zero; step = Bigint.one; size = 1 } = [-1]);
  check "all of 10^12 in one pixel" (cuts First tiny { origin = Bigint.neg huge; step = huge; size = 1 } = [0; n]);

  (* Maps *)
  let s : grid = { rows = axis 0 3 2; cols = axis 0 3 2 } and t : grid = { rows = axis (-1) 1 8; cols = axis 0 1 6 } in
  let from : Zone.rows = map 2 2 (fun r i -> 1 + 2 * r + i) in
  let shown : Zone.rows = map 8 6 (fun r i -> if r = 1 && i = 0 then 15 else 14) in
  let o = regrid First { from; source = s; target = t; outline = shown } in
  let a = [1; 1; 1; 2; 2; 2] and b = [3; 3; 3; 4; 4; 4] and none = [14; 14; 14; 14; 14; 14] in
  check "a map" (o.status = 0 && cells o.map 8 6 = [none; [15; 1; 1; 2; 2; 2]; a; a; b; b; b; none]);
  let few : Zone.rows = map 2 2 (fun r i -> if r = 0 then 14 else if i = 0 then 15 else 13) in
  let o = regrid First { from = few; source = s; target = s; outline = inside 2 2 } in
  check "no data and outside in the source" (cells o.map 2 2 = [[14; 14]; [14; 13]]);
  let no name (m : input) = let o = regrid First m in check name (o.status = 1 && empty o) in
  let outline = shown in
  no "a source with too few rows" { from; source = { s with rows = axis 0 3 3 }; target = t; outline };
  no "a source with too few columns" { from; source = { s with cols = axis 0 3 3 }; target = t; outline };
  no "an outline of another size" { from; source = s; target = { t with rows = axis 0 1 7 }; outline };
  no "a step of 0" { from; source = { s with rows = axis 0 0 2 }; target = t; outline };
  no "a step below 0" { from; source = s; target = { t with cols = axis 0 (-1) 6 }; outline };
  let good : input = { from; source = s; target = t; outline } in
  let o = regrid First good in
  let l = sources First s.rows t.rows in
  check "wrong columns given" ((moved_from First good l (list [0; 0; 0; 1; 1; 0]) o.map).status = 2);
  check "a wrong map given" ((moved_from First good l (sources First s.cols t.cols) shown).status = 2);
  let long : grid = { rows = axis 0 1 40_000; cols = axis 0 1 1 } and wide : grid = { rows = axis 0 1 1; cols = axis 0 1 40_000 } in
  let kind r i = 1 + (r + i) mod 13 in
  let o = regrid First { from = map 40_000 1 kind; source = long; target = long; outline = inside 40_000 1 } in
  check "40,000 rows" (o.status = 0 && value o.map 39_999 0 = kind 39_999 0);
  let o = regrid First { from = map 1 40_000 kind; source = wide; target = wide; outline = inside 1 40_000 } in
  check "40,000 columns" (o.status = 0 && value o.map 0 39_999 = kind 0 39_999);

  (* The most frequent *)
  let one : grid = { rows = axis 0 1 1; cols = axis 0 7 1 } and seven : grid = { rows = axis 0 1 1; cols = axis 0 1 7 } in
  let codes = [|3; 3; 5; 5; 14; 14; 14|] in
  let line : Zone.rows = map 1 7 (fun _ i -> codes.(i)) in
  let most order = let o = Most.most First { from = line; source = seven; target = one; outline = inside 1 1 } (list order) in
    if o.status = 0 then value o.map 0 0 else - o.status in
  check "the first in the list" (most (ints thirteen) = 3);
  check "another order" (most [5; 3] = 5);
  check "no data counts" (most [5; 3; 14] = 14);
  check "no code of the list" (most [7] = 14 && most [] = 14);
  check "lists with 0 or 15" (most [0; 3] = -1 && most [3; 15] = -1);
  let o = Most.most First { from = line; source = seven; target = one; outline = map 1 1 (fun _ _ -> 15) } thirteen in
  check "outside" (value o.map 0 0 = 15);

  (* Rain with the wrong edge, in thousandths of a degree: cells of 100 said to begin 37 later. *)
  let cells = axis 0 100 3 and said = axis 37 100 3 and pixels = axis 0 10 30 in
  let right = under First cells pixels and wrong = under First said pixels in
  check "40 percent of the rows get another cell" (List.length (List.filter Fun.id (List.map2 ( <> ) right wrong)) = 12);

  (* The code in the map, with ties and with 14 in the list. *)
  check "14 wins a tie when it comes first" (let two : Zone.rows = map 1 7 (fun _ i -> [|3; 3; 14; 14; 15; 15; 15|].(i)) in
    let most order = value (Most.most First { from = two; source = seven; target = one; outline = inside 1 1 } (list order)).map 0 0 in
    most [14; 3] = 14 && most [3; 14] = 3 && most [5; 3] = 3);

  check "columns cut with last" (let on : grid = { rows = axis 0 1 1; cols = axis 0 2 7 } and to_ : grid = { rows = axis 0 1 1; cols = axis 0 5 2 } in
    let o = Most.most Last { from = line; source = on; target = to_; outline = inside 1 2 } thirteen in o.status = 0 && ints o.col_cuts = [0; 3; 5]);

  (* Other values, inside, above, below and beside a sheet whose rows differ in length. *)
  let z : sheet = Iarray.of_list [list [70_000; -5]; list [7]] in
  check "cells of a sheet" (List.map (fun (r, i) -> cell (-1) z r i) [0, 0; 0, 1; 1, 0; 1, 1; 0, 2; 0, -1; -1, 0; 2, 0] = [70_000; -5; 7; -1; -1; -1; -1; -1]);

  check "a sheet on other pixels" (match sure_sources First (axis 0 2 2) (axis (-1) 1 3), sure_sources First (axis 0 2 2) (axis 0 1 3) with
    | rows, cols -> ints rows = [-1; 0; 0] && ints cols = [0; 0; 1] | exception Failure _ -> false);

  (* Labels of terrain, straight from a map of landforms. *)
  let table l : Terrain_spec.points = Iarray.of_list (List.map Iarray.of_list l) in
  let centres : Terrain_spec.centres = { of_terrain = table [[0; 10_000; 0; 0; 0]; [10_000; 0; 0; 0; 0]];
    of_plains = table [[10_000; 0; 0; 0; 0; 0; 0]; [0; 10_000; 0; 0; 0; 0; 0]];
    of_slopes = table [[10_000; 0; 0]; [0; 0; 10_000]]; with_plains = list [0]; with_slopes = list [1] } in
  let rule : Terrain_spec.rule = { tie = Lowest; own = false; empty = true; least = 0 } in
  let f : grid = { rows = axis 0 1 6; cols = axis 0 1 6 } in
  let crops : Zone.rows = map 6 6 (fun _ _ -> 10) in
  let forms : Zone.rows = map 2 2 (fun r i -> if r = 1 && i = 1 then 6 else 5) in
  let ground : Zone.areas = Input.areas 6 (fun _ -> 1_000_000) and own_ground : Zone.areas = Input.areas 2 (fun _ -> 9_000_000) in
  let site : Terrain_from.site = { landforms = forms; source = s; top = 0; left = 0; own_outline = inside 2 2; own_ground; cover = f; a = crops; b = crops; c = crops; ground } in
  let o = Terrain_from.labels First rule centres site 36_000_000 in
  check "labels from a map of landforms" (o.labels.status = 0 && o.labels.terrain.label = 0 && o.labels.plains.label = 1
    && ints o.labels.terrain.parts = [9_000_000; 27_000_000; 0; 0; 0] && o.labels.terrain.total = o.labels.plains.total
    && List.nth (ints o.labels.plains.parts) 1 = 27_000_000);
  let o = Terrain_from.labels First rule centres { site with cover = { f with rows = axis 0 1 7 } } 36_000_000 in
  check "no labels without a map" (o.labels.status = 1 && o.moved_cover.status = 1);
  let blank (f : Terrain_labels.figures) = f.label = -1 && f.whole = -1 && f.total = -1 && List.for_all (( = ) (-1)) (ints f.parts @ ints f.shares) in
  let refused name (l : Terrain_from.site) =
    let o = Terrain_from.labels First rule centres l 36_000_000 in
    check name (o.labels.status = 1 && blank o.labels.terrain && blank o.labels.plains && blank o.labels.slopes
      && Iarray.length o.labels.plains_zone = 0 && Iarray.length o.labels.slopes_zone = 0) in
  refused "a map that cannot be moved" { site with cover = { f with rows = axis 0 1 7 } };
  refused "an outline of the own window with rows of another length" { site with own_outline = Input.rows 2 (fun r -> Input.row (2 - r) (fun _ -> true) (fun _ -> 1)) };
  (* A source of 4 by 4 with plains in the north and slopes in the south, and windows of 2 by 2 on it. *)
  let wide : grid = { rows = axis 0 3 4; cols = axis 0 3 4 } in
  let four : Zone.rows = map 4 4 (fun r _ -> if r < 2 then 5 else 6) in
  let at top left y x size_y size_x : Terrain_from.site = { site with landforms = four; source = wide; top; left;
    cover = { rows = axis y 1 size_y; cols = axis x 1 size_x }; a = map size_y size_x (fun _ _ -> 10); b = map size_y size_x (fun _ _ -> 10); c = map size_y size_x (fun _ _ -> 10);
    ground = Input.areas size_y (fun _ -> 1_000_000) } in
  let given name l = check name ((Terrain_from.labels First rule centres l 36_000_000).labels.status = 0) in
  given "windows of one place" (at 2 2 6 6 6 6);
  refused "windows of two places" (at 0 0 6 6 6 6);
  refused "a window that is two pixels to the east" (at 0 0 0 6 6 6);
  given "a window that is one pixel off" (at 0 0 3 3 6 6);
  refused "a window that is a little more off" (at 0 0 4 3 6 6);
  given "a window that is larger by a pixel at each end" (at 1 1 0 0 12 12);
  refused "a window that ends too late" (at 0 0 0 0 10 6);
  refused "a window that begins before the source" (at (-1) 0 0 0 6 6);
  refused "a window that ends after the source" (at 3 0 9 0 6 6);
  Printf.printf "%d checks, %d wrong\n" !done_ !bad; exit (min 1 !bad)
