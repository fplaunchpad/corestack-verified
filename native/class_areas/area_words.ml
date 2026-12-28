(* From the sums of the definition to the sizes of [plain.ml]. *)
open Values
open Borrow_iarray
open Area_spec
open Area_facts
open Area_kernel
open Plain

type real = {q : what | match q with Number -> false | _ -> true}

(* {1 One pixel} *)

let (seen_is @ total) (x : input) (m : int) (r : int) (c : int) : {u : unit | not (match Vox_iarray.at x.maps m with Some g -> (match Vox_iarray.at g r with Some row -> 0 <= c && c < Iarray.length row | None -> false) | None -> false) || seen x m r c = (match Vox_iarray.at x.maps m with Some g -> cell g r c | None -> 0)} =
  seen_def x m r c;
  match Vox_iarray.at x.maps m with
  | None -> ()
  | Some g -> cell_def g r c; (match Vox_iarray.at g r with None -> () | Some row -> item_def row c; if 0 <= c && c < Iarray.length row then Vox_iarray.at_get row c else ())

let (shed_is @ total) (x : table_input) (r : {r : int | 0 <= r && r < x.rows}) (c : {c : int | 0 <= c && c < x.cols}) : {u : unit | shed_of x r c = cell x.ids r c} =
  ids_at x r c; shed_of_def x r c;
  match Vox_iarray.at x.ids r with None -> () | Some row -> item_def row c; Vox_iarray.at_get row c

let (ground_is @ total) (x : table_input) (r : {r : int | 0 <= r && r < x.rows}) : {u : unit | ground x r = item x.ground r && 1 <= ground x r} =
  pixels_ok_def x; ground_at x r; ground_def x r; item_def x.ground r; Vox_iarray.at_get x.ground r

(* The class after step 1, from the one that is given. A class that is given is in its range. *)
let (class_is @ total) (x : table_input) (m : {m : int | 0 <= m && m < Iarray.length x.maps}) (r : {r : int | 0 <= r && r < x.rows}) (c : {c : int | 0 <= c && c < x.cols}) :
    {u : unit | known_class x m r c = (if gap (seen x m r c) then place x.fill m else seen x m r c) && (gap (seen x m r c) || (-32_768 <= seen x m r c && seen x m r c <= 32_767))} =
  map_at x m r; seen_is x m r c; known_class_def x m r c; gap_def (seen x m r c);
  pixels_ok_def x; Fill.every_at ((grid_ok x.rows) x.cols) x.maps m 0 (Iarray.length x.maps); Vox_iarray.at_get x.maps m;
  let g = Iarray.Refined.get x.maps m in
  grid_ok_def x.rows x.cols m g; Fill.every_at (map_row_ok x.cols) g r 0 x.rows; Vox_iarray.at_get g r;
  let row = Iarray.Refined.get g r in
  map_row_ok_def x.cols r row; Fill.every_at map_ok row c 0 x.cols; map_ok_def c (Iarray.Refined.get row c); class_ok_def (Iarray.Refined.get row c); item_def row c; cell_def g r c

(* {1 Sizes} *)

let rec (pixels_are @ total) (x : table_input) (q : real) (p : land_kind) (k : int) (r : {r : int | 0 <= r && r < x.rows}) (n : {n : int | 0 <= n && n <= x.cols})
    (fact : ((c : {c : int | 0 <= c && c < x.cols}) -> {u : unit | counts x q r c = holds x p r c}) @ total) :
    {u : unit | in_row x q k r n = Bigint.mul (Bigint.of_int (ground x r)) (pixels x k p r n) && Bigint.( <= ) 0Z (pixels x k p r n)} =
  in_row_def x q k r n; pixels_def x k p r n; ground_is x r;
  if n = 0 then () else begin fact (n - 1); shed_is x r (n - 1); amount_def x q k r (n - 1); pixels_are x q p k r (n - 1) (fun c -> fact c) end
[@@decreases let n : int = n in n]

let rec (size_to_is @ total) (x : table_input) (q : real) (p : land_kind) (k : int) (r : {r : int | 0 <= r && r <= x.rows})
    (fact : ((r : {r : int | 0 <= r && r < x.rows}) -> (c : {c : int | 0 <= c && c < x.cols}) -> {u : unit | counts x q r c = holds x p r c}) @ total) :
    {u : unit | in_rows x q k r = size_to x k p r} =
  in_rows_def x q k r; size_to_def x k p r;
  if r = 0 then () else begin pixels_ok_def x; pixels_are x q p k (r - 1) x.cols (fun c -> fact (r - 1) c); size_to_is x q p k (r - 1) (fun r c -> fact r c) end
[@@decreases let r : int = r in r]

let (size_is @ total) (x : table_input) (q : real) (p : land_kind) (k : int)
    (fact : ((r : {r : int | 0 <= r && r < x.rows}) -> (c : {c : int | 0 <= c && c < x.cols}) -> {u : unit | counts x q r c = holds x p r c}) @ total) :
    {u : unit | total x q k = size x k p} =
  pixels_ok_def x; total_def x q k; size_def x k p; size_to_is x q p k x.rows (fun r c -> fact r c)

let (nobody @ total) (x : table_input) (k : int) : {u : unit | (total x Number k = 0Z) = (size x k Everything = 0Z)} =
  empty x k; size_is x Whole Everything k (fun r c -> counts_def x Whole r c; holds_def x Everything r c)

let (nearest_is @ total) (part : Bigint.t) (whole : Bigint.t) (q : {q : int | Exact.rounded (Bigint.mul 1_000_000Z part) whole (Bigint.of_int q)}) : {u : unit | nearest part whole q} =
  Exact.rounded_def (Bigint.mul 1_000_000Z part) whole (Bigint.of_int q); nearest_def part whole q

(* A part of at most [most] times the whole has a share of at most [most] times a million. *)
let (nearest_range @ total) (part : {p : Bigint.t | Bigint.( <= ) 0Z p}) (whole : {w : Bigint.t | Bigint.( < ) 0Z w}) (most : {m : int | (m = 1 || m = 3) && Bigint.( <= ) part (Bigint.mul (Bigint.of_int m) whole)})
    (q : {q : int | nearest part whole q}) : {u : unit | 0 <= q && q <= 1_000_000 * most} =
  nearest_def part whole q;
  let b = ghost_ (Bigint.of_int q) in
  if q < 0 then (() : {u : unit | Bigint.( <= ) (Bigint.mul b whole) (Bigint.neg whole)})
  else if q > 1_000_000 * most then (() : {u : unit | Bigint.( <= ) (Bigint.mul (Bigint.add (Bigint.mul 1_000_000Z (Bigint.of_int most)) 1Z) whole) (Bigint.mul b whole)})
  else ()

(* {1 A figure of one term} *)

(* What has to be known of each pixel for the line [Area (p, u, b)]. *)
let[@def] fits (x : input @ immutable total) (s : selection) (below : selection option) (p : land_kind) (unknown : land_kind) (part_of : land_kind option) (r : int) (c : int) =
  same (status x s r c) Yes = holds x p r c
  && (match below, part_of with
      | None, None -> same (status x s r c) Open = holds x unknown r c
      | Some b, Some w ->
        (same (status x s r c) Open || same (status x b r c) Open) = holds x unknown r c
        && same (status x b r c) Yes = holds x w r c && (not (holds x p r c) || holds x w r c)
      | _ -> false)

let (figure_tells @ total) (x : table_input) (s : selection) (below : selection option) (p : land_kind) (unknown : land_kind) (part_of : land_kind option)
    (o : {o : column | is_column x (Tables.figure s below) o}) (k : {k : int | 1 <= k && k <= x.sheds})
    (fact : ((r : {r : int | 0 <= r && r < x.rows}) -> (c : {c : int | 0 <= c && c < x.cols}) -> {u : unit | fits x s below p unknown part_of r c}) @ total) :
    {u : unit | tells x k (Area (p, unknown, part_of)) o} =
  let f = Tables.figure s below in
  let t = { weight = 1; what = s } in
  Tables.figure_def s below;
  let rec (at_shed @ total) (n : {n : int | k <= n && n <= x.sheds && all_figures x f o n}) : {u : unit | is_figure x f o k} =
    all_figures_def x f o n; if n = k then () else at_shed (n - 1)
  [@@decreases let n : int = n in n] in
  is_column_def x f o; pixels_ok_def x; at_shed x.sheds; is_figure_def x f o k; tells_def x k (Area (p, unknown, part_of)) o; nobody x k;
  at_def o.area k; at_def o.opened k; at_def o.under k; at_def o.share k;
  item_def o.area (k - 1); item_def o.opened (k - 1); item_def o.under (k - 1); item_def o.share (k - 1);
  Vox_iarray.at_get o.area (k - 1); Vox_iarray.at_get o.opened (k - 1); Vox_iarray.at_get o.under (k - 1); Vox_iarray.at_get o.share (k - 1);
  gap_def (at o.area k); gap_def (at o.opened k); gap_def (at o.under k); gap_def (at o.share k);
  weighted_def x [t] None k; weighted_def x [] None k; within_def t None; weighted_def x [t] below k; weighted_def x [] below k; within_def t below;
  size_is x (Taken s) p k (fun r c -> fact r c; fits_def x s below p unknown part_of r c; counts_def x (Taken s) r c);
  size_is x (Unknown f) unknown k (fun r c -> fact r c; fits_def x s below p unknown part_of r c; counts_def x (Unknown f) r c; some_open_def x [t] r c; some_open_def x [] r c);
  match below, part_of with
  | Some b, Some w ->
    size_is x (Both (s, b)) p k (fun r c -> fact r c; fits_def x s below p unknown part_of r c; counts_def x (Both (s, b)) r c);
    size_is x (Taken b) w k (fun r c -> fact r c; fits_def x s below p unknown part_of r c; counts_def x (Taken b) r c);
    Area_sheet.less x (Both (s, b)) (Taken b) k (fun r c -> counts_def x (Both (s, b)) r c; counts_def x (Taken b) r c);
    total_range x (Both (s, b)) k; total_range x (Taken b) k;
    if total x Number k = 0Z || total x (Taken b) k = 0Z then () else begin
      let q = at o.share k in
      nearest_is (size x k p) (size x k w) q; nearest_range (size x k p) (size x k w) 1 q
    end
  | None, None -> ()
  | _ -> fact 0 0; fits_def x s below p unknown part_of 0 0

(* {1 Tests and selections written out} *)

(* The class after step 1. *)
let[@def] filled (x : input @ immutable total) (m : int) (r : int) (c : int) = if gap (seen x m r c) then place x.fill m else seen x m r c

let[@def transparent] is_in (v : int) (a : range) = a.lo <= v && v <= a.hi

let[@def transparent] verdict (v : int) (yes : bool) = if v = -1_000_000 then Open else if yes then Yes else No

let (test1 @ total) (x : table_input) (m : {m : int | 0 <= m && m < Iarray.length x.maps}) (a : range) (r : {r : int | 0 <= r && r < x.rows}) (c : {c : int | 0 <= c && c < x.cols}) :
    {u : unit | test_status x (Tables.on m [a]) r c === verdict (filled x m r c) (is_in (filled x m r c) a)} =
  Tables.on_def m [a]; test_status_def x (Tables.on m [a]) r c; class_is x m r c; filled_def x m r c;
  let v = filled x m r c in in_a_range_def v [a]; in_a_range_def v []

let (test2 @ total) (x : table_input) (m : {m : int | 0 <= m && m < Iarray.length x.maps}) (a : range) (b : range) (r : {r : int | 0 <= r && r < x.rows}) (c : {c : int | 0 <= c && c < x.cols}) :
    {u : unit | test_status x (Tables.on m [a; b]) r c === verdict (filled x m r c) (is_in (filled x m r c) a || is_in (filled x m r c) b)} =
  Tables.on_def m [a; b]; test_status_def x (Tables.on m [a; b]) r c; class_is x m r c; filled_def x m r c;
  let v = filled x m r c in in_a_range_def v [a; b]; in_a_range_def v [b]; in_a_range_def v []

let (test3 @ total) (x : table_input) (m : {m : int | 0 <= m && m < Iarray.length x.maps}) (a : range) (b : range) (d : range) (r : {r : int | 0 <= r && r < x.rows}) (c : {c : int | 0 <= c && c < x.cols}) :
    {u : unit | test_status x (Tables.on m [a; b; d]) r c === verdict (filled x m r c) (is_in (filled x m r c) a || is_in (filled x m r c) b || is_in (filled x m r c) d)} =
  Tables.on_def m [a; b; d]; test_status_def x (Tables.on m [a; b; d]) r c; class_is x m r c; filled_def x m r c;
  let v = filled x m r c in in_a_range_def v [a; b; d]; in_a_range_def v [b; d]; in_a_range_def v [d]; in_a_range_def v []

(* [all] of up to four tests with these answers. *)
let[@def] both (a : status) (b : status) = match a, b with No, _ | _, No -> No | Yes, Yes -> Yes | _ -> Open

let (all0 @ total) (x : input) (r : int) (c : int) : {u : unit | status x (Tables.all []) r c === Yes} =
  Tables.all_def []; status_def x (Tables.all []) r c; some_test_def x No [] r c; every_test_def x Yes [] r c

let (all_next @ total) (x : input) (t : test) (l : test list) (r : int) (c : int) : {u : unit | status x (Tables.all (t :: l)) r c === both (test_status x t r c) (status x (Tables.all l) r c)} =
  let rec (never @ total) (l : test list) : {u : unit | not (some_test x No l r c && every_test x Yes l r c)} =
    some_test_def x No l r c; every_test_def x Yes l r c; match l with [] -> () | t :: l -> same_def (test_status x t r c) No; same_def (test_status x t r c) Yes; never l in
  let a = test_status x t r c in
  Tables.all_def l; Tables.all_def (t :: l); status_def x (Tables.all l) r c; status_def x (Tables.all (t :: l)) r c; some_test_def x No (t :: l) r c; every_test_def x Yes (t :: l) r c;
  same_def a No; same_def a Yes; both_def a (status x (Tables.all l) r c); never l

let (all1 @ total) (x : input) (t : test) (r : int) (c : int) : {u : unit | status x (Tables.all [t]) r c === test_status x t r c} =
  all0 x r c; all_next x t [] r c; both_def (test_status x t r c) Yes

let (all2 @ total) (x : input) (t : test) (u : test) (r : int) (c : int) : {v : unit | status x (Tables.all [t; u]) r c === both (test_status x t r c) (test_status x u r c)} =
  all1 x u r c; all_next x t [u] r c

let (all3 @ total) (x : input) (t : test) (u : test) (v : test) (r : int) (c : int) : {w : unit | status x (Tables.all [t; u; v]) r c === both (test_status x t r c) (both (test_status x u r c) (test_status x v r c))} =
  all2 x u v r c; all_next x t [u; v] r c

(* {1 Any of several years} *)

let rec (missed_is @ total) (v : int) (l : range list) : {u : unit | missed v l = not (in_a_range v l)} =
  missed_def v l; in_a_range_def v l; match l with [] -> () | _ :: later -> missed_is v later

(* [n] maps without a fill. *)
let rec (no_fill_at @ total) (n : {n : int | 0 <= n}) (m : int) : {u : unit | place (Tables.no_fill n) m = -1_000_000} =
  Tables.no_fill_def n; place_def (Tables.no_fill n) m; if n = 0 || m = 0 then () else no_fill_at (n - 1) (m - 1)
[@@decreases let n : int = n in n]

let rec (years_are @ total) (x : table_input) (w : cover) (ranges : range list) (j : {j : int | 0 <= j}) (n : {n : int | n = Iarray.length x.maps && n <= 1_000 && x.fill === Tables.no_fill n})
    (r : {r : int | 0 <= r && r < x.rows}) (c : {c : int | 0 <= c && c < x.cols})
    (cover_is : ((v : int) -> {u : unit | gap v || is_cover w v = in_a_range v ranges}) @ total) :
    {u : unit | some_test x Yes (Tables.each_year ranges j n) r c = in_some_year x w j n r c
      && every_test x No (Tables.each_year ranges j n) r c = (not (in_some_year x w j n r c) && not (some_year_missing x j n r c))} =
  let l = Tables.each_year ranges j n in
  Tables.each_year_def ranges j n; in_some_year_def x w j n r c; some_year_missing_def x j n r c; some_test_def x Yes l r c; every_test_def x No l r c;
  if j < n then begin
    let t = Tables.on j ranges in let v = seen x j r c in
    Tables.on_def j ranges; class_is x j r c; no_fill_at n j; test_status_def x t r c; cover_is v; gap_def v; is_cover_def w v; is_crop_def v;
    same_def (test_status x t r c) Yes; same_def (test_status x t r c) No;
    years_are x w ranges (j + 1) n r c (fun v -> cover_is v)
  end else ()
[@@decreases let j : int = j in let n : int = n in if j < n then n - j else 0]

let (crops_cover @ total) (v : int) : {u : unit | gap v || is_cover A_crop v = in_a_range v Tables.crops} =
  is_cover_def A_crop v; is_crop_def v; Tables.crops_def (); in_a_range_def v Tables.crops; in_a_range_def v []

let (ranges_cover @ total) (l : range list) (v : int) : {u : unit | gap v || is_cover (One_of l) v = in_a_range v l} =
  is_cover_def (One_of l) v; missed_is v l

(* A selection of any year: yes for the land [Ever], open for [Ever_unknown]. *)
let (any_year @ total) (x : table_input) (w : cover) (ranges : range list) (n : {n : int | n = Iarray.length x.maps && n <= 1_000 && x.fill === Tables.no_fill n})
    (r : {r : int | 0 <= r && r < x.rows}) (c : {c : int | 0 <= c && c < x.cols})
    (cover_is : ((v : int) -> {u : unit | gap v || is_cover w v = in_a_range v ranges}) @ total) :
    {u : unit | same (status x (Tables.any (Tables.each_year ranges 0 n)) r c) Yes = holds x (Ever (w, n)) r c
      && same (status x (Tables.any (Tables.each_year ranges 0 n)) r c) Open = holds x (Ever_unknown (w, n)) r c} =
  let l = Tables.each_year ranges 0 n in let s = Tables.any l in
  years_are x w ranges 0 n r c (fun v -> cover_is v); Tables.any_def l; status_def x s r c; same_def (status x s r c) Yes; same_def (status x s r c) Open;
  holds_def x (Ever (w, n)) r c; holds_def x (Ever_unknown (w, n)) r c
