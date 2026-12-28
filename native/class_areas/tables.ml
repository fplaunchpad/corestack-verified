(* The tables of section 4, each built from its arguments. Definition only. *)
open Area_spec

(* An entry of the catalogue with its arguments. A last year is one from 2017 to 2036. *)
type choice =
  | Streams                              (* 31 *)
  | Ever_cropped of int                  (* 117: the last year *)
  | Intensity of int * int list          (* 118: the last year, and the years wanted *)
  | Forest_gain                          (* 201 *)
  | Forest_edge                          (* 208 *)
  | Trees_in_shrubs                      (* 211 *)
  | Density | Height | Tree_change       (* 214 *)
  | Soil                                 (* 241 *)
  | Classes of range list                (* 337 *)
  | Ever_classes of int * range list     (* 338: the number of years *)

let[@def] single (v : int) = { lo = v; hi = v }
let[@def] all (tests : test list) = { word = 1; tests }
let[@def] any (tests : test list) = { word = 2; tests }
let[@def] on (map : int) (ranges : range list) : test = { map; ranges }

let[@def] figure (what : selection) (below : selection option) = { terms = [{ weight = 1; what }]; below }

(* The share is of the whole watershed: every pixel. *)
let[@def] of_all : selection option = Some (all [])

(* The same ranges on each of the maps [j] to [n - 1]. *)
let[@def] rec each_year (ranges : range list) (j : int) (n : int) : test list = if j < n then on j ranges :: each_year ranges (j + 1) n else []
[@@decreases let j : int = j in let n : int = n in if j < n then Bigint.sub (Bigint.of_int n) (Bigint.of_int j) else 0Z]

let[@def] rec no_fill (n : int) : int list = if 0 < n then -1_000_000 :: no_fill (n - 1) else []
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] crops = [{ lo = 8; hi = 11 }]
let[@def] ever (n : int) = any (each_year crops 0 n)

(* Map [j] is the land cover of the year 2017 + [j]. *)
let[@def] year (y : int) (ranges : range list) = all [on (y - 2017) ranges]

let[@def] rec crop_classes (wanted : int list) (later : figure list) : figure list =
  match wanted with
  | [] -> later
  | y :: rest ->
    figure (year y [single 8]) None :: figure (year y [single 9]) None :: figure (year y [single 10]) None :: figure (year y [single 11]) None
    :: figure (year y [single 8; single 9]) None :: crop_classes rest later

let[@def] intensity (n : int) (y : int) = {
  terms = [{ weight = 1; what = year y [single 8; single 9] }; { weight = 2; what = year y [single 10] }; { weight = 3; what = year y [single 11] }];
  below = Some (ever n) }

let[@def] rec intensities (n : int) (wanted : int list) : figure list = match wanted with [] -> [] | y :: rest -> intensity n y :: intensities n rest

let[@def] order (k : int) = figure (all [on 0 [single k]]) of_all

let[@def] eligible_tests (gain : test list) = on 0 [single 0] :: on 1 [{ lo = 1; hi = 32_767 }] :: on 2 [{ lo = -32_768; hi = 32_767 }] :: gain
let[@def] eligible = all (eligible_tests [])

let[@def] fringe = all [on 3 [single 1]]
let[@def] lost = [single 6; single 7]
let[@def] degraded = [single (-1)]

let[@def] shrub_trees = all [on 0 [single 1]]
let[@def] loss = all [on 0 [single 1]; on 1 [single 0]]
let[@def] became (ranges : range list) = figure (all [on 0 [single 1]; on 1 [single 0]; on 3 ranges]) (Some loss)

let[@def] class_of (ranges : range list) = figure (all [on 0 ranges]) None

let[@def] choice_ok (c : choice) =
  match c with
  | Ever_cropped last | Intensity (last, _) -> 2017 <= last && last <= 2036
  | Ever_classes (n, _) -> 1 <= n && n <= 20
  | _ -> true

let[@def] fill_of (c : choice) : int list =
  match c with
  | Streams -> [0]
  | Ever_cropped last | Intensity (last, _) -> no_fill (last - 2016)
  | Forest_gain -> [-1_000_000; 0; -1_000_000]
  | Forest_edge -> [-1_000_000; -1_000_000; 0; 0]
  | Trees_in_shrubs -> [0; 0; 0; 0]
  | Density | Height | Tree_change -> [-9_999]
  | Soil | Classes _ -> [-1_000_000]
  | Ever_classes (n, _) -> no_fill n

let[@def] figures_of (c : choice) : figure list =
  match c with
  | Streams -> [order 1; order 2; order 3; order 4; order 5; order 6; order 7; order 8; order 9; order 10; order 11]
  | Ever_cropped last -> [figure (ever (last - 2016)) None]
  | Intensity (last, wanted) -> figure (ever (last - 2016)) None :: crop_classes wanted (intensities (last - 2016) wanted)
  | Forest_gain -> [figure eligible None; figure (all (eligible_tests [on 2 [single 1]])) (Some eligible)]
  | Forest_edge -> [
    figure fringe of_all;
    figure (all [on 0 lost; on 2 [single 1]]) None;
    figure (all [on 1 degraded; on 2 [single 1]]) None;
    figure (all [on 0 lost; on 2 [single 1]; on 3 [single 1]]) (Some fringe);
    figure (all [on 1 degraded; on 2 [single 1]; on 3 [single 1]]) (Some fringe)]
  | Trees_in_shrubs -> [
    figure (all [on 2 [single 12]]) None;
    figure (all [on 2 [single 12]; on 0 [single 0]]) None;
    figure (all [on 0 [single 1; single 2]]) None;
    figure shrub_trees None;
    figure loss (Some shrub_trees);
    became [single 7]; became [single 1]; became [single 2]; became [single 3]; became [single 4];
    became [single 5; { lo = 8; hi = 11 }]; became [single 12]; became [single 6]; became [single 0; single 13]]
  | Density -> [class_of [single 0]; class_of [single 1]; class_of [single 2]]
  | Height -> [class_of [single 0]; class_of [single 1]; class_of [single 2]; class_of [single 3]]
  | Tree_change -> [
    class_of [single (-2)]; class_of [single (-1)]; class_of [single 0]; class_of [single 1]; class_of [single 2]; class_of [single 3; single 4]; class_of [single 5]]
  | Soil -> [class_of [{ lo = 8; hi = 11 }]; class_of [single 6; single 12; single 13]]
  | Classes ranges -> [figure (all [on 0 ranges]) of_all]
  | Ever_classes (n, ranges) -> [figure (any (each_year ranges 0 n)) None]
