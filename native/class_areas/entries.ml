(* The figures of every entry are what [plain.ml] says in plain words. *)
open Values
open Borrow_iarray
open Area_spec
open Area_facts
open Area_kernel
open Plain
open Area_words
open Tables

(* {1 The crops of a year} *)

let rec (crops_row @ total) (x : table_input) (p : real) (q : real) (s : real) (k : int) (m : int) (r : {r : int | 0 <= r && r < x.rows}) (n : {n : int | 0 <= n && n <= x.cols})
    (fact : ((c : {c : int | 0 <= c && c < x.cols}) ->
      {u : unit | (if counts x p r c then 1 else 0) + (if counts x q r c then 2 else 0) + (if counts x s r c then 3 else 0) = crops_of (seen x m r c)}) @ total) :
    {u : unit | Bigint.add (in_row x p k r n) (Bigint.add (Bigint.mul 2Z (in_row x q k r n)) (Bigint.mul 3Z (in_row x s k r n))) = Bigint.mul (Bigint.of_int (ground x r)) (crops_in x k m r n)} =
  in_row_def x p k r n; in_row_def x q k r n; in_row_def x s k r n; crops_in_def x k m r n; ground_is x r;
  if n = 0 then () else begin
    fact (n - 1); shed_is x r (n - 1); amount_def x p k r (n - 1); amount_def x q k r (n - 1); amount_def x s k r (n - 1); crops_of_def (seen x m r (n - 1));
    crops_row x p q s k m r (n - 1) (fun c -> fact c)
  end
[@@decreases let n : int = n in n]

let rec (crops_rows @ total) (x : table_input) (p : real) (q : real) (s : real) (k : int) (m : int) (r : {r : int | 0 <= r && r <= x.rows})
    (fact : ((r : {r : int | 0 <= r && r < x.rows}) -> (c : {c : int | 0 <= c && c < x.cols}) ->
      {u : unit | (if counts x p r c then 1 else 0) + (if counts x q r c then 2 else 0) + (if counts x s r c then 3 else 0) = crops_of (seen x m r c)}) @ total) :
    {u : unit | Bigint.add (in_rows x p k r) (Bigint.add (Bigint.mul 2Z (in_rows x q k r)) (Bigint.mul 3Z (in_rows x s k r))) = crop_area_to x k m r} =
  in_rows_def x p k r; in_rows_def x q k r; in_rows_def x s k r; crop_area_to_def x k m r;
  if r = 0 then () else begin
    pixels_ok_def x; crops_row x p q s k m (r - 1) x.cols (fun c -> fact (r - 1) c); crops_rows x p q s k m (r - 1) (fun r c -> fact r c)
  end
[@@decreases let r : int = r in r]

(* {1 The entries with several years} *)

type years_input = {x : input | pixels_ok x && x.fill === no_fill (Iarray.length x.maps)}

let (year_tells @ total) (x : years_input) (y : {y : int | 2017 <= y && y - 2017 < Iarray.length x.maps}) (v : {v : int | 8 <= v && v <= 11})
    (o : {o : column | is_column x (figure (year y [single v]) None) o}) (k : {k : int | 1 <= k && k <= x.sheds}) : {u : unit | tells x k (Area (Class (y - 2017, v), Not_known (y - 2017), None)) o} =
  let m = y - 2017 in let s = year y [single v] in
  pixels_ok_def x;
  figure_tells x s None (Class (m, v)) (Not_known m) None o k (fun r c ->
    year_def y [single v]; single_def v; all1 x (on m [single v]) r c; test1 x m (single v) r c; filled_def x m r c; class_is x m r c; no_fill_at (Iarray.length x.maps) m; gap_def (seen x m r c);
    same_def (status x s r c) Yes; same_def (status x s r c) Open; holds_def x (Class (m, v)) r c; holds_def x (Not_known m) r c; fits_def x s None (Class (m, v)) (Not_known m) None r c)

let (one_crop_tells @ total) (x : years_input) (y : {y : int | 2017 <= y && y - 2017 < Iarray.length x.maps})
    (o : {o : column | is_column x (figure (year y [single 8; single 9]) None) o}) (k : {k : int | 1 <= k && k <= x.sheds}) : {u : unit | tells x k (Area (Two_classes (y - 2017, 8, 9), Not_known (y - 2017), None)) o} =
  let m = y - 2017 in let s = year y [single 8; single 9] in let p = Two_classes (m, 8, 9) in
  pixels_ok_def x;
  figure_tells x s None p (Not_known m) None o k (fun r c ->
    year_def y [single 8; single 9]; single_def 8; single_def 9; all1 x (on m [single 8; single 9]) r c; test2 x m (single 8) (single 9) r c; filled_def x m r c; class_is x m r c; no_fill_at (Iarray.length x.maps) m;
    gap_def (seen x m r c); same_def (status x s r c) Yes; same_def (status x s r c) Open; holds_def x p r c; holds_def x (Not_known m) r c; fits_def x s None p (Not_known m) None r c)

let (ever_tells @ total) (x : years_input) (w : cover) (ranges : range list) (n : {n : int | n = Iarray.length x.maps})
    (o : {o : column | is_column x (figure (any (each_year ranges 0 n)) None) o}) (k : {k : int | 1 <= k && k <= x.sheds})
    (cover_is : ((v : int) -> {u : unit | gap v || is_cover w v = in_a_range v ranges}) @ total) : {u : unit | tells x k (Area (Ever (w, n), Ever_unknown (w, n), None)) o} =
  let s = any (each_year ranges 0 n) in
  pixels_ok_def x;
  figure_tells x s None (Ever (w, n)) (Ever_unknown (w, n)) None o k (fun r c ->
    any_year x w ranges n r c (fun v -> cover_is v); fits_def x s None (Ever (w, n)) (Ever_unknown (w, n)) None r c)

(* What the three terms of an intensity say of a pixel. *)
let (grown_at @ total) (x : years_input) (y : {y : int | 2017 <= y && y - 2017 < Iarray.length x.maps}) (r : {r : int | 0 <= r && r < x.rows}) (c : {c : int | 0 <= c && c < x.cols}) :
    {u : unit | let m = y - 2017 in let v = seen x m r c in let b = ever (Iarray.length x.maps) in let whole = Ever (A_crop, Iarray.length x.maps) in
      same (status x (year y [single 8; single 9]) r c) Yes = (v = 8 || v = 9) && same (status x (year y [single 10]) r c) Yes = (v = 10) && same (status x (year y [single 11]) r c) Yes = (v = 11)
      && same (status x (year y [single 8; single 9]) r c) Open = gap v && same (status x (year y [single 10]) r c) Open = gap v && same (status x (year y [single 11]) r c) Open = gap v
      && same (status x b r c) Yes = holds x whole r c && same (status x b r c) Open = holds x (Ever_unknown (A_crop, Iarray.length x.maps)) r c
      && (not (v = 8 || v = 9 || v = 10 || v = 11) || same (status x b r c) Yes)} =
  let m = y - 2017 in let n = Iarray.length x.maps in let v = seen x m r c in
  let one (s : selection) : {u : unit | same (status x s r c) Yes = (match status x s r c with Yes -> true | _ -> false) && same (status x s r c) Open = (match status x s r c with Open -> true | _ -> false)} =
    same_def (status x s r c) Yes; same_def (status x s r c) Open in
  let rec (some @ total) (j : {j : int | 0 <= j && j <= m}) : {u : unit | not (is_crop v) || in_some_year x A_crop j n r c} =
    in_some_year_def x A_crop j n r c; is_cover_def A_crop (seen x j r c); if j = m then () else some (j + 1)
  [@@decreases let j : int = j in m - j] in
  pixels_ok_def x; ever_def n; any_year x A_crop crops n r c (fun v -> crops_cover v); some 0; is_crop_def v; holds_def x (Ever (A_crop, n)) r c;
  year_def y [single 8; single 9]; year_def y [single 10]; year_def y [single 11]; single_def 8; single_def 9; single_def 10; single_def 11;
  all1 x (on m [single 8; single 9]) r c; test2 x m (single 8) (single 9) r c; all1 x (on m [single 10]) r c; test1 x m (single 10) r c; all1 x (on m [single 11]) r c; test1 x m (single 11) r c;
  filled_def x m r c; class_is x m r c; no_fill_at n m; gap_def v; one (year y [single 8; single 9]); one (year y [single 10]); one (year y [single 11])

(* The sum of one, two or three crops times the area, of the land that was ever cropped. *)
let (intensity_tells @ total) (x : years_input) (n : {n : int | n = Iarray.length x.maps}) (y : {y : int | 2017 <= y && y - 2017 < Iarray.length x.maps})
    (o : {o : column | is_column x (intensity n y) o}) (k : {k : int | 1 <= k && k <= x.sheds}) : {u : unit | tells x k (Crops_grown (y - 2017, n)) o} =
  let f = intensity n y in let b = ever n in let whole = Ever (A_crop, n) in let m = y - 2017 in
  let s1 = year y [single 8; single 9] in let s2 = year y [single 10] in let s3 = year y [single 11] in
  let t1 = { weight = 1; what = s1 } in let t2 = { weight = 2; what = s2 } in let t3 = { weight = 3; what = s3 } in
  let unknown = Year_or_ever_unknown (m, n) in
  intensity_def n y; pixels_ok_def x;
  let rec (at_shed @ total) (i : {i : int | k <= i && i <= x.sheds && all_figures x f o i}) : {u : unit | is_figure x f o k} =
    all_figures_def x f o i; if i = k then () else at_shed (i - 1)
  [@@decreases let i : int = i in i] in
  is_column_def x f o; at_shed x.sheds; is_figure_def x f o k; tells_def x k (Crops_grown (m, n)) o; nobody x k;
  at_def o.area k; at_def o.opened k; at_def o.under k; at_def o.share k;
  item_def o.area (k - 1); item_def o.opened (k - 1); item_def o.under (k - 1); item_def o.share (k - 1);
  Vox_iarray.at_get o.area (k - 1); Vox_iarray.at_get o.opened (k - 1); Vox_iarray.at_get o.under (k - 1); Vox_iarray.at_get o.share (k - 1);
  gap_def (at o.area k); gap_def (at o.opened k); gap_def (at o.under k); gap_def (at o.share k);
  let (open_terms @ total) (below : selection option) : {u : unit | weighted x [t1; t2; t3] below k
      = Bigint.add (total x (within t1 below) k) (Bigint.add (Bigint.mul 2Z (total x (within t2 below) k)) (Bigint.mul 3Z (total x (within t3 below) k)))} =
    weighted_def x [t1; t2; t3] below k; weighted_def x [t2; t3] below k; weighted_def x [t3] below k; weighted_def x [] below k in
  open_terms None; open_terms (Some b);
  within_def t1 None; within_def t2 None; within_def t3 None; within_def t1 (Some b); within_def t2 (Some b); within_def t3 (Some b);
  crop_area_def x k m;
  total_def x (Taken s1) k; total_def x (Taken s2) k; total_def x (Taken s3) k; total_def x (Both (s1, b)) k; total_def x (Both (s2, b)) k; total_def x (Both (s3, b)) k;
  crops_rows x (Taken s1) (Taken s2) (Taken s3) k m x.rows (fun r c ->
    grown_at x y r c; counts_def x (Taken s1) r c; counts_def x (Taken s2) r c; counts_def x (Taken s3) r c; crops_of_def (seen x m r c));
  crops_rows x (Both (s1, b)) (Both (s2, b)) (Both (s3, b)) k m x.rows (fun r c ->
    grown_at x y r c; counts_def x (Both (s1, b)) r c; counts_def x (Both (s2, b)) r c; counts_def x (Both (s3, b)) r c; crops_of_def (seen x m r c));
  size_is x (Unknown f) unknown k (fun r c ->
    grown_at x y r c; counts_def x (Unknown f) r c; some_open_def x [t1; t2; t3] r c; some_open_def x [t2; t3] r c; some_open_def x [t3] r c; some_open_def x [] r c;
    holds_def x unknown r c; holds_def x (Ever_unknown (A_crop, n)) r c);
  size_is x (Taken b) whole k (fun r c -> grown_at x y r c; counts_def x (Taken b) r c);
  (* no pixel has more than three crops *)
  let rec (row_most @ total) (r : {r : int | 0 <= r && r < x.rows}) (c : {c : int | 0 <= c && c <= x.cols}) :
      {u : unit | Bigint.( <= ) 0Z (crops_in x k m r c) && Bigint.( <= ) (crops_in x k m r c) (Bigint.mul 3Z (pixels x k whole r c))} =
    crops_in_def x k m r c; pixels_def x k whole r c;
    if c = 0 then () else begin row_most r (c - 1); grown_at x y r (c - 1); crops_of_def (seen x m r (c - 1)) end
  [@@decreases let c : int = c in c] in
  let rec (most @ total) (r : {r : int | 0 <= r && r <= x.rows}) : {u : unit | Bigint.( <= ) 0Z (crop_area_to x k m r) && Bigint.( <= ) (crop_area_to x k m r) (Bigint.mul 3Z (size_to x k whole r))} =
    crop_area_to_def x k m r; size_to_def x k whole r;
    if r = 0 then () else begin most (r - 1); row_most (r - 1) x.cols; ground_is x (r - 1) end
  [@@decreases let r : int = r in r] in
  most x.rows; size_def x k whole; total_range x (Taken b) k;
  if total x Number k = 0Z || total x (Taken b) k = 0Z then () else begin
    let q = at o.share k in
    nearest_is (crop_area x k m) (size x k whole) q; nearest_range (crop_area x k m) (size x k whole) 3 q
  end

(* {1 One pixel in the entries with fixed tables} *)

(* What map [m] shows, and its class after step 1. *)
let (known @ total) (x : table_input) (m : {m : int | 0 <= m && m < Iarray.length x.maps}) (r : {r : int | 0 <= r && r < x.rows}) (c : {c : int | 0 <= c && c < x.cols}) :
    {u : unit | filled x m r c = (if seen x m r c = -1_000_000 then place x.fill m else seen x m r c) && gap (seen x m r c) = (seen x m r c = -1_000_000)
      && (seen x m r c = -1_000_000 || (-32_768 <= seen x m r c && seen x m r c <= 32_767))} =
  filled_def x m r c; class_is x m r c; gap_def (seen x m r c)

let (answers @ total) (x : input) (s : selection) (r : int) (c : int) :
    {u : unit | same (status x s r c) Yes = (match status x s r c with Yes -> true | _ -> false) && same (status x s r c) Open = (match status x s r c with Open -> true | _ -> false)} =
  same_def (status x s r c) Yes; same_def (status x s r c) Open

let (places @ total) (a : int) (b : int) (c : int) (d : int) :
    {u : unit | place [a; b; c; d] 0 = a && place [a; b; c; d] 1 = b && place [a; b; c; d] 2 = c && place [a; b; c; d] 3 = d && place [a; b; c] 0 = a && place [a; b; c] 1 = b && place [a; b; c] 2 = c && place [a] 0 = a} =
  place_def [a; b; c; d] 0; place_def [a; b; c; d] 1; place_def [a; b; c; d] 2; place_def [a; b; c; d] 3; place_def [b; c; d] 0; place_def [b; c; d] 1; place_def [b; c; d] 2; place_def [c; d] 0; place_def [c; d] 1; place_def [d] 0;
  place_def [a; b; c] 0; place_def [a; b; c] 1; place_def [a; b; c] 2; place_def [b; c] 0; place_def [b; c] 1; place_def [c] 0; place_def [a] 0

(* One map with one class, and with two. [blank] is the fill. *)
let (one_class @ total) (x : {x : table_input | Iarray.length x.maps = 1}) (blank : {b : int | x.fill === [b]}) (v : {v : int | v <> blank && v <> -1_000_000}) (below : {b : selection option | b === None || b === of_all})
    (r : {r : int | 0 <= r && r < x.rows}) (c : {c : int | 0 <= c && c < x.cols}) :
    {u : unit | fits x (all [on 0 [single v]]) below (Class (0, v)) (if blank = -1_000_000 then Not_known 0 else Nothing) (match below with None -> None | Some _ -> Some Everything) r c} =
  let s = all [on 0 [single v]] in let p = Class (0, v) in let q = if blank = -1_000_000 then Not_known 0 else Nothing in let w = match below with None -> None | Some _ -> Some Everything in
  known x 0 r c; places blank 0 0 0; single_def v; all1 x (on 0 [single v]) r c; test1 x 0 (single v) r c; answers x s r c; of_all_def (); all0 x r c; answers x (all []) r c;
  holds_def x p r c; holds_def x q r c; holds_def x Everything r c; fits_def x s below p q w r c

let (two_classes @ total) (x : {x : table_input | Iarray.length x.maps = 1}) (blank : {b : int | x.fill === [b]}) (v : {v : int | v <> blank && v <> -1_000_000}) (w : {w : int | w <> blank && w <> -1_000_000 && blank <> -1_000_000})
    (r : {r : int | 0 <= r && r < x.rows}) (c : {c : int | 0 <= c && c < x.cols}) : {u : unit | fits x (all [on 0 [single v; single w]]) None (Two_classes (0, v, w)) Nothing None r c} =
  let s = all [on 0 [single v; single w]] in let p = Two_classes (0, v, w) in
  known x 0 r c; places blank 0 0 0; single_def v; single_def w; all1 x (on 0 [single v; single w]) r c; test2 x 0 (single v) (single w) r c; answers x s r c;
  holds_def x p r c; holds_def x Nothing r c; fits_def x s None p Nothing None r c

let[@def] entry_ok (x : input @ immutable total) (c : choice) : bool @ ghost = ghost_ (pixels_ok x && x.fill === fill_of c && fill_ok (Iarray.length x.maps) x.fill && choice_ok c)

let (class_tells @ total) (x : {x : table_input | Iarray.length x.maps = 1}) (blank : {b : int | x.fill === [b] && b <> -1_000_000}) (v : {v : int | v <> blank && v <> -1_000_000})
    (o : {o : column | is_column x (class_of [single v]) o}) (k : {k : int | 1 <= k && k <= x.sheds}) : {u : unit | tells x k (Area (Class (0, v), Nothing, None)) o} =
  class_of_def [single v]; figure_tells x (all [on 0 [single v]]) None (Class (0, v)) Nothing None o k (fun r c -> one_class x blank v None r c)

let (order_tells @ total) (x : {x : table_input | Iarray.length x.maps = 1 && x.fill === [0]}) (v : {v : int | 1 <= v}) (o : {o : column | is_column x (order v) o}) (k : {k : int | 1 <= k && k <= x.sheds}) :
    {u : unit | tells x k (Area (Class (0, v), Nothing, Some Everything)) o} =
  order_def v; of_all_def (); figure_tells x (all [on 0 [single v]]) of_all (Class (0, v)) Nothing (Some Everything) o k (fun r c -> one_class x 0 v of_all r c)

(* {2 201} *)

type gain_input = {x : input | pixels_ok x && Iarray.length x.maps = 3 && x.fill === [-1_000_000; 0; -1_000_000]}

let (gain_at @ total) (x : gain_input) (r : {r : int | 0 <= r && r < x.rows}) (c : {c : int | 0 <= c && c < x.cols}) :
    {u : unit | fits x eligible None Eligible Eligible_unknown None r c && fits x (all (eligible_tests [on 2 [single 1]])) (Some eligible) Gained Eligible_unknown (Some Eligible) r c} =
  let land_ = { lo = 1; hi = 32_767 } in let any_class = { lo = -32_768; hi = 32_767 } in
  let a = on 0 [single 0] in let b = on 1 [land_] in let d = on 2 [any_class] in let e = on 2 [single 1] in
  let s = all (eligible_tests [e]) in
  eligible_def (); eligible_tests_def []; eligible_tests_def [e]; single_def 0; single_def 1; places (-1_000_000) 0 (-1_000_000) 0;
  known x 0 r c; known x 1 r c; known x 2 r c;
  test1 x 0 (single 0) r c; test1 x 1 land_ r c; test1 x 2 any_class r c; test1 x 2 (single 1) r c;
  all3 x a b d r c; all3 x b d e r c; all_next x a [b; d; e] r c;
  let ta = test_status x a r c in let tb = test_status x b r c in let td = test_status x d r c in let te = test_status x e r c in
  both_def tb td; both_def ta (both tb td); both_def td te; both_def tb (both td te); both_def ta (both tb (both td te));
  answers x eligible r c; answers x s r c; holds_def x Eligible r c; holds_def x Eligible_unknown r c; holds_def x Gained r c;
  fits_def x eligible None Eligible Eligible_unknown None r c; fits_def x s (Some eligible) Gained Eligible_unknown (Some Eligible) r c

(* {2 208} *)

type edge_input = {x : input | pixels_ok x && Iarray.length x.maps = 4 && x.fill === [-1_000_000; -1_000_000; 0; 0]}

let (edge_at @ total) (x : edge_input) (r : {r : int | 0 <= r && r < x.rows}) (c : {c : int | 0 <= c && c < x.cols}) :
    {u : unit | fits x fringe of_all (Class (3, 1)) Nothing (Some Everything) r c
      && fits x (all [on 0 Tables.lost; on 2 [single 1]]) None Lost Lost_unknown None r c && fits x (all [on 1 degraded; on 2 [single 1]]) None Degraded Degraded_unknown None r c
      && fits x (all [on 0 Tables.lost; on 2 [single 1]; on 3 [single 1]]) (Some fringe) Lost_in_fringe Lost_in_fringe_unknown (Some (Class (3, 1))) r c
      && fits x (all [on 1 degraded; on 2 [single 1]; on 3 [single 1]]) (Some fringe) Degraded_in_fringe Degraded_in_fringe_unknown (Some (Class (3, 1))) r c} =
  let l = on 0 Tables.lost in let g = on 1 degraded in let t = on 2 [single 1] in let e = on 3 [single 1] in
  lost_def (); degraded_def (); fringe_def (); of_all_def (); single_def 6; single_def 7; single_def (-1); single_def 1; places (-1_000_000) (-1_000_000) 0 0;
  known x 0 r c; known x 1 r c; known x 2 r c; known x 3 r c;
  test2 x 0 (single 6) (single 7) r c; test1 x 1 (single (-1)) r c; test1 x 2 (single 1) r c; test1 x 3 (single 1) r c;
  let tl = test_status x l r c in let tg = test_status x g r c in let tt = test_status x t r c in let te = test_status x e r c in
  all0 x r c; all1 x e r c; all2 x l t r c; all2 x g t r c; all3 x l t e r c; all3 x g t e r c;
  both_def tl tt; both_def tg tt; both_def tt te; both_def tl (both tt te); both_def tg (both tt te);
  answers x (all []) r c; answers x fringe r c; answers x (all [l; t]) r c; answers x (all [g; t]) r c; answers x (all [l; t; e]) r c; answers x (all [g; t; e]) r c;
  holds_def x (Class (3, 1)) r c; holds_def x Nothing r c; holds_def x Everything r c; holds_def x Lost r c; holds_def x Lost_unknown r c; holds_def x Degraded r c; holds_def x Degraded_unknown r c;
  holds_def x Lost_in_fringe r c; holds_def x Lost_in_fringe_unknown r c; holds_def x Degraded_in_fringe r c; holds_def x Degraded_in_fringe_unknown r c;
  fits_def x fringe of_all (Class (3, 1)) Nothing (Some Everything) r c; fits_def x (all [l; t]) None Lost Lost_unknown None r c; fits_def x (all [g; t]) None Degraded Degraded_unknown None r c;
  fits_def x (all [l; t; e]) (Some fringe) Lost_in_fringe Lost_in_fringe_unknown (Some (Class (3, 1))) r c;
  fits_def x (all [g; t; e]) (Some fringe) Degraded_in_fringe Degraded_in_fringe_unknown (Some (Class (3, 1))) r c

(* {2 211} *)

type shrub_input = {x : input | pixels_ok x && Iarray.length x.maps = 4 && x.fill === [0; 0; 0; 0]}

let (shrub_at @ total) (x : shrub_input) (r : {r : int | 0 <= r && r < x.rows}) (c : {c : int | 0 <= c && c < x.cols}) :
    {u : unit | fits x (all [on 2 [single 12]]) None (Class (2, 12)) Nothing None r c && fits x (all [on 2 [single 12]; on 0 [single 0]]) None Shrub_alone Nothing None r c
      && fits x (all [on 0 [single 1; single 2]]) None (Two_classes (0, 1, 2)) Nothing None r c && fits x shrub_trees None (Class (0, 1)) Nothing None r c
      && fits x loss (Some shrub_trees) Tree_lost Nothing (Some (Class (0, 1))) r c} =
  let s = on 2 [single 12] in let z = on 0 [single 0] in let w = on 0 [single 1; single 2] in let t = on 0 [single 1] in let e = on 1 [single 0] in
  shrub_trees_def (); loss_def (); single_def 0; single_def 1; single_def 2; single_def 12; places 0 0 0 0; known x 0 r c; known x 1 r c; known x 2 r c;
  test1 x 2 (single 12) r c; test1 x 0 (single 0) r c; test2 x 0 (single 1) (single 2) r c; test1 x 0 (single 1) r c; test1 x 1 (single 0) r c;
  all1 x s r c; all2 x s z r c; all1 x w r c; all1 x t r c; all2 x t e r c;
  both_def (test_status x s r c) (test_status x z r c); both_def (test_status x t r c) (test_status x e r c);
  answers x (all [s]) r c; answers x (all [s; z]) r c; answers x (all [w]) r c; answers x shrub_trees r c; answers x loss r c;
  holds_def x (Class (2, 12)) r c; holds_def x Shrub_alone r c; holds_def x (Two_classes (0, 1, 2)) r c; holds_def x (Class (0, 1)) r c; holds_def x Tree_lost r c; holds_def x Nothing r c; tree_lost_def x r c;
  fits_def x (all [s]) None (Class (2, 12)) Nothing None r c; fits_def x (all [s; z]) None Shrub_alone Nothing None r c; fits_def x (all [w]) None (Two_classes (0, 1, 2)) Nothing None r c;
  fits_def x shrub_trees None (Class (0, 1)) Nothing None r c; fits_def x loss (Some shrub_trees) Tree_lost Nothing (Some (Class (0, 1))) r c

(* What the lost trees became, for any ranges whose test says [p]. *)
let (became_at @ total) (x : shrub_input) (ranges : range list) (p : land_kind) (r : {r : int | 0 <= r && r < x.rows}) (c : {c : int | 0 <= c && c < x.cols})
    (now : {u : unit | test_status x (on 3 ranges) r c === (if holds x p r c || not (tree_lost x r c) && (match test_status x (on 3 ranges) r c with Yes -> true | _ -> false) then Yes else No) && (not (holds x p r c) || tree_lost x r c)}) :
    {u : unit | fits x (all [on 0 [single 1]; on 1 [single 0]; on 3 ranges]) (Some loss) p Nothing (Some Tree_lost) r c} =
  let t = on 0 [single 1] in let e = on 1 [single 0] in let n = on 3 ranges in let s = all [t; e; n] in
  let _ : {u : unit | test_status x (on 3 ranges) r c === (if holds x p r c || not (tree_lost x r c) && (match test_status x (on 3 ranges) r c with Yes -> true | _ -> false) then Yes else No) && (not (holds x p r c) || tree_lost x r c)} = now in
  loss_def (); single_def 0; single_def 1; places 0 0 0 0; known x 0 r c; known x 1 r c; test1 x 0 (single 1) r c; test1 x 1 (single 0) r c;
  all2 x t e r c; all3 x t e n r c;
  let tt = test_status x t r c in let te = test_status x e r c in let tn = test_status x n r c in
  both_def tt te; both_def te tn; both_def tt (both te tn); answers x loss r c; answers x s r c;
  holds_def x Tree_lost r c; holds_def x Nothing r c; tree_lost_def x r c; fits_def x s (Some loss) p Nothing (Some Tree_lost) r c

let (became_tells @ total) (x : shrub_input) (v : {v : int | 1 <= v && v <= 13}) (o : {o : column | is_column x (became [single v]) o}) (k : {k : int | 1 <= k && k <= x.sheds}) :
    {u : unit | tells x k (Area (Became v, Nothing, Some Tree_lost)) o} =
  became_def [single v];
  figure_tells x (all [on 0 [single 1]; on 1 [single 0]; on 3 [single v]]) (Some loss) (Became v) Nothing (Some Tree_lost) o k (fun r c ->
    single_def v; places 0 0 0 0; known x 3 r c; test1 x 3 (single v) r c; holds_def x (Became v) r c; became_at x [single v] (Became v) r c ())

let (became_crop_tells @ total) (x : shrub_input) (o : {o : column | is_column x (became [single 5; { lo = 8; hi = 11 }]) o}) (k : {k : int | 1 <= k && k <= x.sheds}) :
    {u : unit | tells x k (Area (Became_crop, Nothing, Some Tree_lost)) o} =
  let crop = { lo = 8; hi = 11 } in let l = [single 5; crop] in
  became_def l;
  figure_tells x (all [on 0 [single 1]; on 1 [single 0]; on 3 l]) (Some loss) Became_crop Nothing (Some Tree_lost) o k (fun r c ->
    single_def 5; places 0 0 0 0; known x 3 r c; test2 x 3 (single 5) crop r c; holds_def x Became_crop r c; is_crop_def (seen x 3 r c); became_at x l Became_crop r c ())

let (became_other_tells @ total) (x : shrub_input) (o : {o : column | is_column x (became [single 0; single 13]) o}) (k : {k : int | 1 <= k && k <= x.sheds}) :
    {u : unit | tells x k (Area (Became_other, Nothing, Some Tree_lost)) o} =
  let l = [single 0; single 13] in
  became_def l;
  figure_tells x (all [on 0 [single 1]; on 1 [single 0]; on 3 l]) (Some loss) Became_other Nothing (Some Tree_lost) o k (fun r c ->
    single_def 0; single_def 13; places 0 0 0 0; known x 3 r c; test2 x 3 (single 0) (single 13) r c; holds_def x Became_other r c; became_at x l Became_other r c ())

(* {2 241 and 337} *)

type plain_map = {x : input | pixels_ok x && Iarray.length x.maps = 1 && x.fill === [-1_000_000]}

let (soil_at @ total) (x : plain_map) (r : {r : int | 0 <= r && r < x.rows}) (c : {c : int | 0 <= c && c < x.cols}) :
    {u : unit | fits x (all [on 0 [{ lo = 8; hi = 11 }]]) None (Ever (A_crop, 1)) (Not_known 0) None r c && fits x (all [on 0 [single 6; single 12; single 13]]) None Tree_or_shrub (Not_known 0) None r c} =
  let crop = { lo = 8; hi = 11 } in let s = all [on 0 [crop]] in let t = all [on 0 [single 6; single 12; single 13]] in
  known x 0 r c; places (-1_000_000) 0 0 0; single_def 6; single_def 12; single_def 13; test1 x 0 crop r c; test3 x 0 (single 6) (single 12) (single 13) r c;
  all1 x (on 0 [crop]) r c; all1 x (on 0 [single 6; single 12; single 13]) r c; answers x s r c; answers x t r c;
  holds_def x (Ever (A_crop, 1)) r c; in_some_year_def x A_crop 0 1 r c; in_some_year_def x A_crop 1 1 r c; is_cover_def A_crop (seen x 0 r c); is_crop_def (seen x 0 r c);
  holds_def x (Not_known 0) r c; holds_def x Tree_or_shrub r c; fits_def x s None (Ever (A_crop, 1)) (Not_known 0) None r c; fits_def x t None Tree_or_shrub (Not_known 0) None r c

let (listed_at @ total) (x : plain_map) (ranges : range list) (r : {r : int | 0 <= r && r < x.rows}) (c : {c : int | 0 <= c && c < x.cols}) :
    {u : unit | fits x (all [on 0 ranges]) of_all (Listed ranges) (Not_known 0) (Some Everything) r c} =
  let t = on 0 ranges in let s = all [t] in let v = seen x 0 r c in
  known x 0 r c; class_is x 0 r c; places (-1_000_000) 0 0 0; on_def 0 ranges; test_status_def x t r c; missed_is v ranges; all1 x t r c; answers x s r c; of_all_def (); all0 x r c; answers x (all []) r c;
  holds_def x (Listed ranges) r c; holds_def x (Not_known 0) r c; holds_def x Everything r c; fits_def x s of_all (Listed ranges) (Not_known 0) (Some Everything) r c

(* {1 All figures of an entry} *)

let rec (some_maps @ total) (n : int) (m : int) (l : {l : int list | fill_ok m l && l === no_fill n}) : {u : unit | m = (if 0 < n then n else 0)} =
  fill_ok_def m l; no_fill_def n; match l with [] -> () | _ :: later -> some_maps (n - 1) (m - 1) later

let (map_count @ total) (x : input) (c : {c : choice | entry_ok x c}) :
    {u : unit | Iarray.length x.maps = (match c with
      | Forest_gain -> 3 | Forest_edge | Trees_in_shrubs -> 4 | Ever_cropped last | Intensity (last, _) -> last - 2016 | Ever_classes (n, _) -> n | _ -> 1)} =
  let m = Iarray.length x.maps in
  entry_ok_def x c; fill_of_def c; choice_ok_def c;
  let rec (counted @ total) (l : int list) (m : {m : int | fill_ok m l}) : {u : unit | match l with [] -> m = 0 | [_] -> m = 1 | [_; _; _] -> m = 3 | [_; _; _; _] -> m = 4 | _ -> true} =
    fill_ok_def m l; match l with [] -> () | _ :: t -> fill_ok_def (m - 1) t; (match t with [] -> () | _ :: t -> fill_ok_def (m - 2) t; (match t with [] -> () | _ :: t -> fill_ok_def (m - 3) t; (match t with [] -> () | _ :: t -> fill_ok_def (m - 4) t))) in
  match c with
  | Ever_cropped last | Intensity (last, _) -> some_maps (last - 2016) m x.fill
  | Ever_classes (n, _) -> some_maps n m x.fill
  | _ -> counted x.fill m

let (split @ total) (x : input) (k : int) (f : figure) (l : figure list) (o : {o : column list | are_columns x (f :: l) o}) (a : line) (rest : line list) :
    {u : unit | match o with b :: later -> is_column x f b && are_columns x l later && tell_all x k (a :: rest) o = (tells x k a b && tell_all x k rest later) | [] -> false} =
  are_columns_def x (f :: l) o; tell_all_def x k (a :: rest) o

let (finish @ total) (x : input) (k : int) (o : {o : column list | are_columns x [] o}) : {u : unit | tell_all x k [] o} = are_columns_def x [] o; tell_all_def x k [] o

(* A table that is accepted has a map for every wanted year. *)
let (year_is @ total) (n : {n : int | 0 <= n && n <= 20}) (y : int) (ranges : range list) (below : selection option) (f : {f : figure | f === figure (year y ranges) below && figure_ok n f}) :
    {u : unit | 2017 <= y && y - 2017 < n} =
  let t = on (y - 2017) ranges in
  figure_def (year y ranges) below; figure_ok_def n f; terms_ok_def n 20 f.terms; year_def y ranges; all_def [t]; on_def (y - 2017) ranges; selection_ok_def n (year y ranges); tests_ok_def n 20 [t]

let (wanted_is @ total) (n : {n : int | 0 <= n && n <= 20}) (y : {y : int | figure_ok n (intensity n y)}) : {u : unit | 2017 <= y && y - 2017 < n} =
  let ranges = [single 8; single 9] in let t = on (y - 2017) ranges in let f = intensity n y in
  intensity_def n y; figure_ok_def n f; terms_ok_def n 20 f.terms; year_def y ranges; all_def [t]; on_def (y - 2017) ranges; selection_ok_def n (year y ranges); tests_ok_def n 20 [t]

let rec (grown_tell @ total) (x : years_input) (n : {n : int | n = Iarray.length x.maps}) (wanted : int list) (most : int)
    (o : {o : column list | are_columns x (intensities n wanted) o && figures_ok n most (intensities n wanted)}) (k : {k : int | 1 <= k && k <= x.sheds}) :
    {u : unit | tell_all x k (crops_grown n wanted) o} =
  intensities_def n wanted; crops_grown_def n wanted;
  match wanted with
  | [] -> finish x k o
  | y :: rest ->
    let l = intensities n rest in
    figures_ok_def n most (intensity n y :: l); pixels_ok_def x; wanted_is n y; split x k (intensity n y) l o (Crops_grown (y - 2017, n)) (crops_grown n rest);
    match o with [] -> () | a :: later -> intensity_tells x n y a k; grown_tell x n rest (most - 1) later k

let rec (classes_tell @ total) (x : years_input) (n : {n : int | n = Iarray.length x.maps}) (all_wanted : int list) (wanted : int list) (most : int)
    (o : {o : column list | are_columns x (crop_classes wanted (intensities n all_wanted)) o && figures_ok n most (crop_classes wanted (intensities n all_wanted))}) (k : {k : int | 1 <= k && k <= x.sheds}) :
    {u : unit | tell_all x k (crop_lines wanted (crops_grown n all_wanted)) o} =
  let after = intensities n all_wanted in let last = crops_grown n all_wanted in
  crop_classes_def wanted after; crop_lines_def wanted last;
  match wanted with
  | [] -> grown_tell x n all_wanted most o k
  | y :: rest ->
    let m = y - 2017 in
    let l5 = crop_classes rest after in let g5 = crop_lines rest last in
    let f1 = figure (year y [single 8]) None in let f2 = figure (year y [single 9]) None in let f3 = figure (year y [single 10]) None in let f4 = figure (year y [single 11]) None in
    let f5 = figure (year y [single 8; single 9]) None in
    let a1 = Area (Class (m, 8), Not_known m, None) in let a2 = Area (Class (m, 9), Not_known m, None) in let a3 = Area (Class (m, 10), Not_known m, None) in let a4 = Area (Class (m, 11), Not_known m, None) in
    let a5 = Area (Two_classes (m, 8, 9), Not_known m, None) in
    let l4 = f5 :: l5 in let l3 = f4 :: l4 in let l2 = f3 :: l3 in let l1 = f2 :: l2 in
    let g4 = a5 :: g5 in let g3 = a4 :: g4 in let g2 = a3 :: g3 in let g1 = a2 :: g2 in
    figures_ok_def n most (f1 :: l1); figures_ok_def n (most - 1) l1; figures_ok_def n (most - 2) l2; figures_ok_def n (most - 3) l3; figures_ok_def n (most - 4) l4;
    pixels_ok_def x; year_is n y [single 8] None f1;
    split x k f1 l1 o a1 g1;
    match o with [] -> () | b1 :: o1 -> year_tells x y 8 b1 k; split x k f2 l2 o1 a2 g2;
    match o1 with [] -> () | b2 :: o2 -> year_tells x y 9 b2 k; split x k f3 l3 o2 a3 g3;
    match o2 with [] -> () | b3 :: o3 -> year_tells x y 10 b3 k; split x k f4 l4 o3 a4 g4;
    match o3 with [] -> () | b4 :: o4 -> year_tells x y 11 b4 k; split x k f5 l5 o4 a5 g5;
    match o4 with [] -> () | b5 :: o5 -> one_crop_tells x y b5 k; classes_tell x n all_wanted rest (most - 5) o5 k

let[@def] rec order_from (v : int) : figure list = if v < 12 then order v :: order_from (v + 1) else []
[@@decreases let v : int = v in if v < 12 then Bigint.sub 12Z (Bigint.of_int v) else 0Z]
let[@def] rec streams_from (v : int) : line list = if v < 12 then Area (Class (0, v), Nothing, Some Everything) :: streams_from (v + 1) else []
[@@decreases let v : int = v in if v < 12 then Bigint.sub 12Z (Bigint.of_int v) else 0Z]
let[@def] rec codes_from (v : int) (last : int) : figure list = if v < last then class_of [single v] :: codes_from (v + 1) last else []
[@@decreases let v : int = v in let l : int = last in if v < l then Bigint.sub (Bigint.of_int l) (Bigint.of_int v) else 0Z]
let[@def] rec areas_from (v : int) (last : int) : line list = if v < last then Area (Class (0, v), Nothing, None) :: areas_from (v + 1) last else []
[@@decreases let v : int = v in let l : int = last in if v < l then Bigint.sub (Bigint.of_int l) (Bigint.of_int v) else 0Z]

let rec (orders_tell @ total) (x : {x : table_input | Iarray.length x.maps = 1 && x.fill === [0]}) (v : {v : int | 1 <= v && v <= 12}) (k : {k : int | 1 <= k && k <= x.sheds})
    (o : {o : column list | are_columns x (order_from v) o}) : {u : unit | tell_all x k (streams_from v) o} =
  order_from_def v; streams_from_def v;
  if v = 12 then finish x k o
  else begin
    split x k (order v) (order_from (v + 1)) o (Area (Class (0, v), Nothing, Some Everything)) (streams_from (v + 1));
    match o with [] -> () | b :: later -> order_tells x v b k; orders_tell x (v + 1) k later
  end
[@@decreases let v : int = v in 12 - v]

let rec (codes_tell @ total) (x : {x : table_input | Iarray.length x.maps = 1 && x.fill === [-9_999]}) (v : {v : int | -2 <= v && v <= 4}) (last : {l : int | v <= l && l <= 4}) (k : {k : int | 1 <= k && k <= x.sheds})
    (o : {o : column list | are_columns x (codes_from v last) o}) : {u : unit | tell_all x k (areas_from v last) o} =
  codes_from_def v last; areas_from_def v last;
  if v = last then finish x k o
  else begin
    split x k (class_of [single v]) (codes_from (v + 1) last) o (Area (Class (0, v), Nothing, None)) (areas_from (v + 1) last);
    match o with [] -> () | b :: later -> class_tells x (-9_999) v b k; codes_tell x (v + 1) last k later
  end
[@@decreases let v : int = v in let l : int = last in l - v]

(* For every entry with its arguments, every input with its table, and every watershed: the figures that the
   program gives are what [Plain.lines] says, one after another. *)
let (entry_tells @ total) (x : input) (c : {c : choice | entry_ok x c && x.figures === figures_of c && figures_ok (Iarray.length x.maps) 200 x.figures})
    (o : {o : column list | are_columns x x.figures o}) (k : {k : int | 1 <= k && k <= x.sheds}) : {u : unit | tell_all x k (lines c) o} =
  map_count x c; entry_ok_def x c; figures_of_def c; lines_def c; fill_of_def c; choice_ok_def c;
  match c with
  | Streams ->
    order_from_def 1; order_from_def 2; order_from_def 3; order_from_def 4; order_from_def 5; order_from_def 6; order_from_def 7; order_from_def 8; order_from_def 9; order_from_def 10; order_from_def 11; order_from_def 12;
    streams_from_def 1; streams_from_def 2; streams_from_def 3; streams_from_def 4; streams_from_def 5; streams_from_def 6; streams_from_def 7; streams_from_def 8; streams_from_def 9; streams_from_def 10; streams_from_def 11; streams_from_def 12;
    orders_tell x 1 k o
  | Ever_cropped last ->
    let n = last - 2016 in
    let f0 = figure (ever n) None in let a0 = Area (Ever (A_crop, n), Ever_unknown (A_crop, n), None) in
    let l1 : figure list = [] in let g1 : line list = [] in
    split x k f0 l1 o a0 g1; (match o with [] -> () | b :: o0 -> ever_def n; ever_tells x A_crop crops n b k (fun v -> crops_cover v);
    finish x k o0)
  | Intensity (last, wanted) ->
    let n = last - 2016 in
    let f = figure (ever n) None in let a = Area (Ever (A_crop, n), Ever_unknown (A_crop, n), None) in let l = crop_classes wanted (intensities n wanted) in let g = crop_lines wanted (crops_grown n wanted) in
    figures_ok_def n 200 (f :: l); split x k f l o a g;
    (match o with [] -> () | b :: later -> ever_def n; ever_tells x A_crop crops n b k (fun v -> crops_cover v); classes_tell x n wanted wanted 199 later k)
  | Forest_gain ->
    let f0 = figure eligible None in let a0 = Area (Eligible, Eligible_unknown, None) in
    let f1 = figure (all (eligible_tests [on 2 [single 1]])) (Some eligible) in let a1 = Area (Gained, Eligible_unknown, (Some Eligible)) in
    let l2 : figure list = [] in let g2 : line list = [] in
    let l1 = f1 :: l2 in let g1 = a1 :: g2 in
    split x k f0 l1 o a0 g1; (match o with [] -> () | b :: o0 -> figure_tells x eligible None Eligible Eligible_unknown None b k (fun r c -> gain_at x r c);
    split x k f1 l2 o0 a1 g2; (match o0 with [] -> () | b :: o1 -> figure_tells x (all (eligible_tests [on 2 [single 1]])) (Some eligible) Gained Eligible_unknown (Some Eligible) b k (fun r c -> gain_at x r c);
    finish x k o1))
  | Forest_edge ->
    let f0 = figure fringe of_all in let a0 = Area ((Class (3, 1)), Nothing, (Some Everything)) in
    let f1 = figure (all [on 0 Tables.lost; on 2 [single 1]]) None in let a1 = Area (Lost, Lost_unknown, None) in
    let f2 = figure (all [on 1 degraded; on 2 [single 1]]) None in let a2 = Area (Degraded, Degraded_unknown, None) in
    let f3 = figure (all [on 0 Tables.lost; on 2 [single 1]; on 3 [single 1]]) (Some fringe) in let a3 = Area (Lost_in_fringe, Lost_in_fringe_unknown, (Some (Class (3, 1)))) in
    let f4 = figure (all [on 1 degraded; on 2 [single 1]; on 3 [single 1]]) (Some fringe) in let a4 = Area (Degraded_in_fringe, Degraded_in_fringe_unknown, (Some (Class (3, 1)))) in
    let l5 : figure list = [] in let g5 : line list = [] in
    let l4 = f4 :: l5 in let g4 = a4 :: g5 in
    let l3 = f3 :: l4 in let g3 = a3 :: g4 in
    let l2 = f2 :: l3 in let g2 = a2 :: g3 in
    let l1 = f1 :: l2 in let g1 = a1 :: g2 in
    split x k f0 l1 o a0 g1; (match o with [] -> () | b :: o0 -> figure_tells x fringe of_all (Class (3, 1)) Nothing (Some Everything) b k (fun r c -> edge_at x r c);
    split x k f1 l2 o0 a1 g2; (match o0 with [] -> () | b :: o1 -> figure_tells x (all [on 0 Tables.lost; on 2 [single 1]]) None Lost Lost_unknown None b k (fun r c -> edge_at x r c);
    split x k f2 l3 o1 a2 g3; (match o1 with [] -> () | b :: o2 -> figure_tells x (all [on 1 degraded; on 2 [single 1]]) None Degraded Degraded_unknown None b k (fun r c -> edge_at x r c);
    split x k f3 l4 o2 a3 g4; (match o2 with [] -> () | b :: o3 -> figure_tells x (all [on 0 Tables.lost; on 2 [single 1]; on 3 [single 1]]) (Some fringe) Lost_in_fringe Lost_in_fringe_unknown (Some (Class (3, 1))) b k (fun r c -> edge_at x r c);
    split x k f4 l5 o3 a4 g5; (match o3 with [] -> () | b :: o4 -> figure_tells x (all [on 1 degraded; on 2 [single 1]; on 3 [single 1]]) (Some fringe) Degraded_in_fringe Degraded_in_fringe_unknown (Some (Class (3, 1))) b k (fun r c -> edge_at x r c);
    finish x k o4)))))
  | Trees_in_shrubs ->
    let f0 = figure (all [on 2 [single 12]]) None in let a0 = Area ((Class (2, 12)), Nothing, None) in
    let f1 = figure (all [on 2 [single 12]; on 0 [single 0]]) None in let a1 = Area (Shrub_alone, Nothing, None) in
    let f2 = figure (all [on 0 [single 1; single 2]]) None in let a2 = Area ((Two_classes (0, 1, 2)), Nothing, None) in
    let f3 = figure shrub_trees None in let a3 = Area ((Class (0, 1)), Nothing, None) in
    let f4 = figure loss (Some shrub_trees) in let a4 = Area (Tree_lost, Nothing, (Some (Class (0, 1)))) in
    let f5 = became [single 7] in let a5 = Area (Became 7, Nothing, Some Tree_lost) in
    let f6 = became [single 1] in let a6 = Area (Became 1, Nothing, Some Tree_lost) in
    let f7 = became [single 2] in let a7 = Area (Became 2, Nothing, Some Tree_lost) in
    let f8 = became [single 3] in let a8 = Area (Became 3, Nothing, Some Tree_lost) in
    let f9 = became [single 4] in let a9 = Area (Became 4, Nothing, Some Tree_lost) in
    let f10 = became [single 5; { lo = 8; hi = 11 }] in let a10 = Area (Became_crop, Nothing, Some Tree_lost) in
    let f11 = became [single 12] in let a11 = Area (Became 12, Nothing, Some Tree_lost) in
    let f12 = became [single 6] in let a12 = Area (Became 6, Nothing, Some Tree_lost) in
    let f13 = became [single 0; single 13] in let a13 = Area (Became_other, Nothing, Some Tree_lost) in
    let l14 : figure list = [] in let g14 : line list = [] in
    let l13 = f13 :: l14 in let g13 = a13 :: g14 in
    let l12 = f12 :: l13 in let g12 = a12 :: g13 in
    let l11 = f11 :: l12 in let g11 = a11 :: g12 in
    let l10 = f10 :: l11 in let g10 = a10 :: g11 in
    let l9 = f9 :: l10 in let g9 = a9 :: g10 in
    let l8 = f8 :: l9 in let g8 = a8 :: g9 in
    let l7 = f7 :: l8 in let g7 = a7 :: g8 in
    let l6 = f6 :: l7 in let g6 = a6 :: g7 in
    let l5 = f5 :: l6 in let g5 = a5 :: g6 in
    let l4 = f4 :: l5 in let g4 = a4 :: g5 in
    let l3 = f3 :: l4 in let g3 = a3 :: g4 in
    let l2 = f2 :: l3 in let g2 = a2 :: g3 in
    let l1 = f1 :: l2 in let g1 = a1 :: g2 in
    split x k f0 l1 o a0 g1; (match o with [] -> () | b :: o0 -> figure_tells x (all [on 2 [single 12]]) None (Class (2, 12)) Nothing None b k (fun r c -> shrub_at x r c);
    split x k f1 l2 o0 a1 g2; (match o0 with [] -> () | b :: o1 -> figure_tells x (all [on 2 [single 12]; on 0 [single 0]]) None Shrub_alone Nothing None b k (fun r c -> shrub_at x r c);
    split x k f2 l3 o1 a2 g3; (match o1 with [] -> () | b :: o2 -> figure_tells x (all [on 0 [single 1; single 2]]) None (Two_classes (0, 1, 2)) Nothing None b k (fun r c -> shrub_at x r c);
    split x k f3 l4 o2 a3 g4; (match o2 with [] -> () | b :: o3 -> figure_tells x shrub_trees None (Class (0, 1)) Nothing None b k (fun r c -> shrub_at x r c);
    split x k f4 l5 o3 a4 g5; (match o3 with [] -> () | b :: o4 -> figure_tells x loss (Some shrub_trees) Tree_lost Nothing (Some (Class (0, 1))) b k (fun r c -> shrub_at x r c);
    split x k f5 l6 o4 a5 g6; (match o4 with [] -> () | b :: o5 -> became_tells x 7 b k;
    split x k f6 l7 o5 a6 g7; (match o5 with [] -> () | b :: o6 -> became_tells x 1 b k;
    split x k f7 l8 o6 a7 g8; (match o6 with [] -> () | b :: o7 -> became_tells x 2 b k;
    split x k f8 l9 o7 a8 g9; (match o7 with [] -> () | b :: o8 -> became_tells x 3 b k;
    split x k f9 l10 o8 a9 g10; (match o8 with [] -> () | b :: o9 -> became_tells x 4 b k;
    split x k f10 l11 o9 a10 g11; (match o9 with [] -> () | b :: o10 -> became_crop_tells x b k;
    split x k f11 l12 o10 a11 g12; (match o10 with [] -> () | b :: o11 -> became_tells x 12 b k;
    split x k f12 l13 o11 a12 g13; (match o11 with [] -> () | b :: o12 -> became_tells x 6 b k;
    split x k f13 l14 o12 a13 g14; (match o12 with [] -> () | b :: o13 -> became_other_tells x b k;
    finish x k o13))))))))))))))
  | Density ->
    codes_from_def 0 3; codes_from_def 1 3; codes_from_def 2 3; codes_from_def 3 3; areas_from_def 0 3; areas_from_def 1 3; areas_from_def 2 3; areas_from_def 3 3;
    codes_tell x 0 3 k o
  | Height ->
    codes_from_def 0 4; codes_from_def 1 4; codes_from_def 2 4; codes_from_def 3 4; codes_from_def 4 4; areas_from_def 0 4; areas_from_def 1 4; areas_from_def 2 4; areas_from_def 3 4; areas_from_def 4 4;
    codes_tell x 0 4 k o
  | Tree_change ->
    let f0 = class_of [single (-2)] in let a0 = Area (Class (0, -2), Nothing, None) in
    let f1 = class_of [single (-1)] in let a1 = Area (Class (0, -1), Nothing, None) in
    let f2 = class_of [single 0] in let a2 = Area (Class (0, 0), Nothing, None) in
    let f3 = class_of [single 1] in let a3 = Area (Class (0, 1), Nothing, None) in
    let f4 = class_of [single 2] in let a4 = Area (Class (0, 2), Nothing, None) in
    let f5 = class_of [single 3; single 4] in let a5 = Area (Two_classes (0, 3, 4), Nothing, None) in
    let f6 = class_of [single 5] in let a6 = Area (Class (0, 5), Nothing, None) in
    let l7 : figure list = [] in let g7 : line list = [] in
    let l6 = f6 :: l7 in let g6 = a6 :: g7 in
    let l5 = f5 :: l6 in let g5 = a5 :: g6 in
    let l4 = f4 :: l5 in let g4 = a4 :: g5 in
    let l3 = f3 :: l4 in let g3 = a3 :: g4 in
    let l2 = f2 :: l3 in let g2 = a2 :: g3 in
    let l1 = f1 :: l2 in let g1 = a1 :: g2 in
    split x k f0 l1 o a0 g1; (match o with [] -> () | b :: o0 -> class_tells x (-9_999) (-2) b k;
    split x k f1 l2 o0 a1 g2; (match o0 with [] -> () | b :: o1 -> class_tells x (-9_999) (-1) b k;
    split x k f2 l3 o1 a2 g3; (match o1 with [] -> () | b :: o2 -> class_tells x (-9_999) 0 b k;
    split x k f3 l4 o2 a3 g4; (match o2 with [] -> () | b :: o3 -> class_tells x (-9_999) 1 b k;
    split x k f4 l5 o3 a4 g5; (match o3 with [] -> () | b :: o4 -> class_tells x (-9_999) 2 b k;
    split x k f5 l6 o4 a5 g6; (match o4 with [] -> () | b :: o5 -> class_of_def [single 3; single 4]; figure_tells x (all [on 0 [single 3; single 4]]) None (Two_classes (0, 3, 4)) Nothing None b k (fun r c -> two_classes x (-9_999) 3 4 r c);
    split x k f6 l7 o5 a6 g7; (match o5 with [] -> () | b :: o6 -> class_tells x (-9_999) 5 b k;
    finish x k o6)))))))
  | Soil ->
    let f0 = class_of [{ lo = 8; hi = 11 }] in let a0 = Area (Ever (A_crop, 1), Not_known 0, None) in
    let f1 = class_of [single 6; single 12; single 13] in let a1 = Area (Tree_or_shrub, Not_known 0, None) in
    let l2 : figure list = [] in let g2 : line list = [] in
    let l1 = f1 :: l2 in let g1 = a1 :: g2 in
    split x k f0 l1 o a0 g1; (match o with [] -> () | b :: o0 -> class_of_def [{ lo = 8; hi = 11 }]; figure_tells x (all [on 0 [{ lo = 8; hi = 11 }]]) None (Ever (A_crop, 1)) (Not_known 0) None b k (fun r c -> soil_at x r c);
    split x k f1 l2 o0 a1 g2; (match o0 with [] -> () | b :: o1 -> class_of_def [single 6; single 12; single 13]; figure_tells x (all [on 0 [single 6; single 12; single 13]]) None Tree_or_shrub (Not_known 0) None b k (fun r c -> soil_at x r c);
    finish x k o1))
  | Classes ranges ->
    let f0 = figure (all [on 0 ranges]) of_all in let a0 = Area (Listed ranges, Not_known 0, Some Everything) in
    let l1 : figure list = [] in let g1 : line list = [] in
    split x k f0 l1 o a0 g1; (match o with [] -> () | b :: o0 -> figure_tells x (all [on 0 ranges]) of_all (Listed ranges) (Not_known 0) (Some Everything) b k (fun r c -> listed_at x ranges r c);
    finish x k o0)
  | Ever_classes (n, ranges) ->
    let f0 = figure (any (each_year ranges 0 n)) None in let a0 = Area (Ever (One_of ranges, n), Ever_unknown (One_of ranges, n), None) in
    let l1 : figure list = [] in let g1 : line list = [] in
    split x k f0 l1 o a0 g1; (match o with [] -> () | b :: o0 -> ever_tells x (One_of ranges) ranges n b k (fun v -> ranges_cover ranges v);
    finish x k o0)
