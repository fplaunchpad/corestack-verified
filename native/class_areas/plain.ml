(* The figures of each entry in plain words, on the classes as they are in the maps, a missing one as
   -1,000,000. Nothing here uses the tests, selections and sums of [area_spec.ml]. *)
open Borrow_iarray
open Area_spec

(* {1 What a pixel shows} *)

(* The class on map [m], as it is given. *)
let[@def] seen (x : input @ immutable total) (m : int) (r : int) (c : int) =
  match Vox_iarray.at x.maps m with
  | None -> -1_000_000
  | Some g -> (match Vox_iarray.at g r with None -> -1_000_000 | Some row -> (match Vox_iarray.at row c with None -> 0 | Some v -> v))

let[@def] shed_of (x : input @ immutable total) (r : int) (c : int) =
  match Vox_iarray.at x.ids r with None -> -1_000_000 | Some row -> (match Vox_iarray.at row c with None -> 0 | Some v -> v)

let[@def] ground (x : input @ immutable total) (r : int) = match Vox_iarray.at x.ground r with None -> 0 | Some v -> v

let[@def] gap (v : int) = v = -1_000_000
let[@def] is_crop (v : int) = v = 8 || v = 9 || v = 10 || v = 11

(* No range misses the class on both sides. *)
let[@def] rec missed (v : int) (l : range list) = match l with [] -> true | a :: later -> (v < a.lo || a.hi < v) && missed v later

(* The land cover that is looked for in several years. *)
type cover = A_crop | One_of of range list
let[@def] is_cover (w : cover) (v : int) = match w with A_crop -> is_crop v | One_of l -> not (gap v) && not (missed v l)

let[@def] rec in_some_year (x : input @ immutable total) (w : cover) (j : int) (n : int) (r : int) (c : int) =
  if j < n then is_cover w (seen x j r c) || in_some_year x w (j + 1) n r c else false
[@@decreases let j : int = j in let n : int = n in if j < n then Bigint.sub (Bigint.of_int n) (Bigint.of_int j) else 0Z]

let[@def] rec some_year_missing (x : input @ immutable total) (j : int) (n : int) (r : int) (c : int) =
  if j < n then gap (seen x j r c) || some_year_missing x (j + 1) n r c else false
[@@decreases let j : int = j in let n : int = n in if j < n then Bigint.sub (Bigint.of_int n) (Bigint.of_int j) else 0Z]

(* {2 A selection by counting its tests} *)

let[@def] rec instead (fill : int list) (m : int) = match fill with [] -> -1_000_000 | v :: later -> if 0 < m then instead later (m - 1) else if m = 0 then v else -1_000_000

(* 1 for a class that is asked for, 0 for another, -1 for none. *)
let[@def] reply (x : input @ immutable total) (t : test) (r : int) (c : int) =
  let v = if gap (seen x t.map r c) then instead x.fill t.map else seen x t.map r c in
  if gap v then -1 else if missed v t.ranges then 0 else 1

let[@def] rec tally (x : input @ immutable total) (wanted : int) (l : test list) (r : int) (c : int) : Bigint.t =
  match l with [] -> 0Z | t :: later -> if reply x t r c = wanted then Bigint.add 1Z (tally x wanted later r c) else tally x wanted later r c

let[@def] rec how_many (l : test list) : Bigint.t = match l with [] -> 0Z | _ :: later -> Bigint.add 1Z (how_many later)

let[@def] taken (x : input @ immutable total) (s : selection) (r : int) (c : int) =
  if s.word = 1 then tally x 1 s.tests r c = how_many s.tests else Bigint.( < ) 0Z (tally x 1 s.tests r c)

(* A test without a class could turn it either way. *)
let[@def] undecided (x : input @ immutable total) (s : selection) (r : int) (c : int) =
  Bigint.( < ) 0Z (tally x (-1) s.tests r c) && tally x (if s.word = 1 then 0 else 1) s.tests r c = 0Z

let[@def] rec some_undecided (x : input @ immutable total) (l : term list) (r : int) (c : int) =
  match l with [] -> false | t :: later -> some_undecided x later r c || undecided x t.what r c

(* {1 Kinds of land} *)

type land_kind =
  | Everything | Nothing
  | Ever of cover * int                    (* in at least one of the first n years *)
  | Ever_unknown of cover * int            (* in none of those known, and one is missing *)
  | Class of int * int                     (* map, class *)
  | Two_classes of int * int * int         (* map, one class or the other *)
  | Not_known of int                       (* missing on this map *)
  | Year_or_ever_unknown of int * int      (* map of a year, number of years *)
  | Listed of range list                   (* map 0 *)
  | Eligible | Gained | Eligible_unknown
  | Lost | Lost_unknown | Degraded | Degraded_unknown
  | Lost_in_fringe | Lost_in_fringe_unknown | Degraded_in_fringe | Degraded_in_fringe_unknown
  | Shrub_alone | Tree_lost
  | Became of int | Became_crop | Became_other
  | Tree_or_shrub
  (* for any table *)
  | Picked of selection | Picked_twice of selection * selection | Undecided of figure

let[@def] tree_lost (x : input @ immutable total) (r : int) (c : int) = seen x 0 r c = 1 && (seen x 1 r c = 0 || gap (seen x 1 r c))

let[@def] holds (x : input @ immutable total) (p : land_kind) (r : int) (c : int) =
  match p with
  | Everything -> true
  | Nothing -> false
  | Ever (w, n) -> in_some_year x w 0 n r c
  | Ever_unknown (w, n) -> not (in_some_year x w 0 n r c) && some_year_missing x 0 n r c
  | Class (m, v) -> seen x m r c = v
  | Two_classes (m, v, w) -> seen x m r c = v || seen x m r c = w
  | Not_known m -> gap (seen x m r c)
  | Year_or_ever_unknown (m, n) -> gap (seen x m r c) || (not (in_some_year x A_crop 0 n r c) && some_year_missing x 0 n r c)
  | Listed l -> not (gap (seen x 0 r c)) && not (missed (seen x 0 r c) l)
  (* no forest at the start, within the jurisdiction, and the gain is known *)
  | Eligible -> seen x 0 r c = 0 && 1 <= seen x 1 r c && not (gap (seen x 2 r c))
  | Gained -> seen x 0 r c = 0 && 1 <= seen x 1 r c && seen x 2 r c = 1
  | Eligible_unknown -> (seen x 0 r c = 0 || gap (seen x 0 r c)) && 1 <= seen x 1 r c && (gap (seen x 0 r c) || gap (seen x 2 r c))
  (* trees in most years are map 2, the fringe is map 3 *)
  | Lost -> (seen x 0 r c = 6 || seen x 0 r c = 7) && seen x 2 r c = 1
  | Lost_unknown -> gap (seen x 0 r c) && seen x 2 r c = 1
  | Degraded -> seen x 1 r c = -1 && seen x 2 r c = 1
  | Degraded_unknown -> gap (seen x 1 r c) && seen x 2 r c = 1
  | Lost_in_fringe -> (seen x 0 r c = 6 || seen x 0 r c = 7) && seen x 2 r c = 1 && seen x 3 r c = 1
  | Lost_in_fringe_unknown -> gap (seen x 0 r c) && seen x 2 r c = 1 && seen x 3 r c = 1
  | Degraded_in_fringe -> seen x 1 r c = -1 && seen x 2 r c = 1 && seen x 3 r c = 1
  | Degraded_in_fringe_unknown -> gap (seen x 1 r c) && seen x 2 r c = 1 && seen x 3 r c = 1
  (* the context is 0 where it is missing, and so is the land cover *)
  | Shrub_alone -> seen x 2 r c = 12 && (seen x 0 r c = 0 || gap (seen x 0 r c))
  | Tree_lost -> tree_lost x r c
  | Became v -> tree_lost x r c && seen x 3 r c = v
  | Became_crop -> tree_lost x r c && (seen x 3 r c = 5 || is_crop (seen x 3 r c))
  | Became_other -> tree_lost x r c && (seen x 3 r c = 0 || gap (seen x 3 r c) || seen x 3 r c = 13)
  | Tree_or_shrub -> seen x 0 r c = 6 || seen x 0 r c = 12 || seen x 0 r c = 13
  | Picked s -> taken x s r c
  | Picked_twice (s, b) -> taken x s r c && taken x b r c
  | Undecided f -> some_undecided x f.terms r c || (match f.below with None -> false | Some b -> undecided x b r c)

(* {1 Their size}  In each row the number of pixels times the area of one. *)

let[@def] rec pixels (x : input @ immutable total) (k : int) (p : land_kind) (r : int) (n : int) : Bigint.t =
  if n <= 0 then 0Z else if shed_of x r (n - 1) = k && holds x p r (n - 1) then Bigint.add 1Z (pixels x k p r (n - 1)) else pixels x k p r (n - 1)
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] rec size_to (x : input @ immutable total) (k : int) (p : land_kind) (r : int) : Bigint.t =
  if r <= 0 then 0Z else Bigint.add (Bigint.mul (Bigint.of_int (ground x (r - 1))) (pixels x k p (r - 1) x.cols)) (size_to x k p (r - 1))
[@@decreases let r : int = r in if 0 < r then r else 0]

let[@def] size (x : input @ immutable total) (k : int) (p : land_kind) : Bigint.t = size_to x k p x.rows

(* One crop for the classes 8 and 9, two for 10, three for 11. *)
let[@def] crops_of (v : int) = if v = 8 || v = 9 then 1 else if v = 10 then 2 else if v = 11 then 3 else 0

let[@def] rec crops_in (x : input @ immutable total) (k : int) (m : int) (r : int) (n : int) : Bigint.t =
  if n <= 0 then 0Z else Bigint.add (crops_in x k m r (n - 1)) (if shed_of x r (n - 1) = k then Bigint.of_int (crops_of (seen x m r (n - 1))) else 0Z)
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] rec crop_area_to (x : input @ immutable total) (k : int) (m : int) (r : int) : Bigint.t =
  if r <= 0 then 0Z else Bigint.add (Bigint.mul (Bigint.of_int (ground x (r - 1))) (crops_in x k m (r - 1) x.cols)) (crop_area_to x k m (r - 1))
[@@decreases let r : int = r in if 0 < r then r else 0]

let[@def] crop_area (x : input @ immutable total) (k : int) (m : int) : Bigint.t = crop_area_to x k m x.rows

(* {1 The results of one figure} *)

(* Of all whole numbers [q] millionths of [whole] is the nearest to [part], and the larger of two that are equally near. *)
let[@def] nearest (part : Bigint.t) (whole : Bigint.t) (q : int) =
  let off = Bigint.sub (Bigint.mul (Bigint.of_int q) whole) (Bigint.mul 1_000_000Z part) in
  Bigint.( < ) (Bigint.neg whole) (Bigint.mul 2Z off) && Bigint.( <= ) (Bigint.mul 2Z off) whole

(* An area with what is not known, and of what it is a share. Or the crops of the year on a map, each
   counted with its area, as a share of the land with a crop in at least one of [n] years. *)
type line = Area of land_kind * land_kind * land_kind option | Crops_grown of int * int

let[@def] at (a : int iarray) (k : int) = match Vox_iarray.at a (k - 1) with Some v -> v | None -> 0

let[@def] tells (x : input @ immutable total) (k : int) (l : line) (o : column) =
  if size x k Everything = 0Z then gap (at o.area k) && gap (at o.opened k) && gap (at o.under k) && gap (at o.share k)
  else match l with
    | Area (land_, unknown, part_of) ->
      Bigint.of_int (at o.area k) = size x k land_ && Bigint.of_int (at o.opened k) = size x k unknown
      && (match part_of with
          | None -> gap (at o.under k) && gap (at o.share k)
          | Some whole ->
            Bigint.of_int (at o.under k) = size x k whole
            && (if size x k whole = 0Z then gap (at o.share k) else nearest (size x k land_) (size x k whole) (at o.share k) && 0 <= at o.share k && at o.share k <= 1_000_000))
    | Crops_grown (m, n) ->
      let whole = Ever (A_crop, n) in
      Bigint.of_int (at o.area k) = crop_area x k m && Bigint.of_int (at o.opened k) = size x k (Year_or_ever_unknown (m, n)) && Bigint.of_int (at o.under k) = size x k whole
      && (if size x k whole = 0Z then gap (at o.share k) else nearest (crop_area x k m) (size x k whole) (at o.share k) && 0 <= at o.share k && at o.share k <= 3_000_000)

let[@def] rec tell_all (x : input @ immutable total) (k : int) (l : line list) (o : column list) =
  match l, o with [], [] -> true | a :: l, b :: o -> tells x k a b && tell_all x k l o | _ -> false

(* {2 A figure of any table} *)

(* The area of each term as often as its weight says. *)
let[@def] rec owed (x : input @ immutable total) (k : int) (l : term list) (below : selection option) : Bigint.t =
  match l with
  | [] -> 0Z
  | t :: later -> Bigint.add (owed x k later below) (Bigint.mul (size x k (match below with None -> Picked t.what | Some b -> Picked_twice (t.what, b))) (Bigint.of_int t.weight))

let[@def] rule_tells (x : input @ immutable total) (k : int) (f : figure) (o : column) =
  if size x k Everything = 0Z then gap (at o.area k) && gap (at o.opened k) && gap (at o.under k) && gap (at o.share k)
  else
    Bigint.of_int (at o.area k) = owed x k f.terms None && Bigint.of_int (at o.opened k) = size x k (Undecided f)
    && (match f.below with
        | None -> gap (at o.under k) && gap (at o.share k)
        | Some b ->
          Bigint.of_int (at o.under k) = size x k (Picked b)
          && (if size x k (Picked b) = 0Z then gap (at o.share k) else nearest (owed x k f.terms f.below) (size x k (Picked b)) (at o.share k)))

let[@def] rec rule_tells_all (x : input @ immutable total) (k : int) (l : figure list) (o : column list) =
  match l, o with [], [] -> true | f :: l, b :: o -> rule_tells x k f b && rule_tells_all x k l o | _ -> false

let[@def] whole_tells (x : input @ immutable total) (k : int) (whole : int iarray) =
  if size x k Everything = 0Z then gap (at whole k) else Bigint.of_int (at whole k) = size x k Everything

(* {1 The entries}  What each figure of a table is, in the order of the table. *)

let[@def] rec crop_lines (wanted : int list) (later : line list) : line list =
  match wanted with
  | [] -> later
  | y :: rest ->
    let m = y - 2017 in
    Area (Class (m, 8), Not_known m, None) :: Area (Class (m, 9), Not_known m, None) :: Area (Class (m, 10), Not_known m, None) :: Area (Class (m, 11), Not_known m, None)
    :: Area (Two_classes (m, 8, 9), Not_known m, None) :: crop_lines rest later

let[@def] rec crops_grown (n : int) (wanted : int list) : line list = match wanted with [] -> [] | y :: rest -> Crops_grown (y - 2017, n) :: crops_grown n rest

let[@def] lines (c : Tables.choice) : line list =
  match c with
  | Streams ->
    let stream k = Area (Class (0, k), Nothing, Some Everything) in
    [stream 1; stream 2; stream 3; stream 4; stream 5; stream 6; stream 7; stream 8; stream 9; stream 10; stream 11]
  | Ever_cropped last -> [Area (Ever (A_crop, last - 2016), Ever_unknown (A_crop, last - 2016), None)]
  | Intensity (last, wanted) -> Area (Ever (A_crop, last - 2016), Ever_unknown (A_crop, last - 2016), None) :: crop_lines wanted (crops_grown (last - 2016) wanted)
  | Forest_gain -> [Area (Eligible, Eligible_unknown, None); Area (Gained, Eligible_unknown, Some Eligible)]
  | Forest_edge -> [
    Area (Class (3, 1), Nothing, Some Everything); Area (Lost, Lost_unknown, None); Area (Degraded, Degraded_unknown, None);
    Area (Lost_in_fringe, Lost_in_fringe_unknown, Some (Class (3, 1))); Area (Degraded_in_fringe, Degraded_in_fringe_unknown, Some (Class (3, 1)))]
  | Trees_in_shrubs -> [
    Area (Class (2, 12), Nothing, None); Area (Shrub_alone, Nothing, None); Area (Two_classes (0, 1, 2), Nothing, None); Area (Class (0, 1), Nothing, None);
    Area (Tree_lost, Nothing, Some (Class (0, 1)));
    (* barren, built, three kinds of water, crops, shrubs, trees, and the rest *)
    Area (Became 7, Nothing, Some Tree_lost); Area (Became 1, Nothing, Some Tree_lost); Area (Became 2, Nothing, Some Tree_lost); Area (Became 3, Nothing, Some Tree_lost);
    Area (Became 4, Nothing, Some Tree_lost); Area (Became_crop, Nothing, Some Tree_lost); Area (Became 12, Nothing, Some Tree_lost); Area (Became 6, Nothing, Some Tree_lost);
    Area (Became_other, Nothing, Some Tree_lost)]
  | Density -> [Area (Class (0, 0), Nothing, None); Area (Class (0, 1), Nothing, None); Area (Class (0, 2), Nothing, None)]
  | Height -> [Area (Class (0, 0), Nothing, None); Area (Class (0, 1), Nothing, None); Area (Class (0, 2), Nothing, None); Area (Class (0, 3), Nothing, None)]
  | Tree_change -> [
    Area (Class (0, -2), Nothing, None); Area (Class (0, -1), Nothing, None); Area (Class (0, 0), Nothing, None); Area (Class (0, 1), Nothing, None); Area (Class (0, 2), Nothing, None);
    Area (Two_classes (0, 3, 4), Nothing, None); Area (Class (0, 5), Nothing, None)]
  | Soil -> [Area (Ever (A_crop, 1), Not_known 0, None); Area (Tree_or_shrub, Not_known 0, None)]
  | Classes ranges -> [Area (Listed ranges, Not_known 0, Some Everything)]
  | Ever_classes (n, ranges) -> [Area (Ever (One_of ranges, n), Ever_unknown (One_of ranges, n), None)]
