(* Bounds of the sums, and how they grow from pixel to pixel. *)
open Values
open Borrow_iarray
open Area_spec

type index = {n : int | 0 <= n}
type place = {n : int | 0 <= n && n < 1_000_000_000}

(* What an accepted input has, one place at a time. *)
let (ground_at @ total) (x : {x : input | pixels_ok x}) (r : {r : int | 0 <= r && r < x.rows}) : {u : unit | 1 <= item x.ground r && item x.ground r <= 100_000_000_000} =
  pixels_ok_def x; Fill.every_at ground_ok x.ground r 0 x.rows; ground_ok_def r (Iarray.Refined.get x.ground r); item_def x.ground r

let (ids_at @ total) (x : {x : input | pixels_ok x}) (r : {r : int | 0 <= r && r < x.rows}) (c : {c : int | 0 <= c && c < x.cols}) :
    {u : unit | 0 <= cell x.ids r c && cell x.ids r c <= x.sheds
      && (match Vox_iarray.at x.ids r with Some row -> Iarray.length row = x.cols && item row c = cell x.ids r c | None -> false)} =
  pixels_ok_def x; Fill.every_at ((ids_row_ok x.sheds) x.cols) x.ids r 0 x.rows; Vox_iarray.at_get x.ids r;
  let row = Iarray.Refined.get x.ids r in
  ids_row_ok_def x.sheds x.cols r row; Fill.every_at (id_ok x.sheds) row c 0 x.cols; id_ok_def x.sheds c (Iarray.Refined.get row c); item_def row c; cell_def x.ids r c

let (map_at @ total) (x : {x : input | pixels_ok x}) (m : {m : int | 0 <= m && m < Iarray.length x.maps}) (r : {r : int | 0 <= r && r < x.rows}) :
    {u : unit | match Vox_iarray.at x.maps m with Some g -> (match Vox_iarray.at g r with Some row -> Iarray.length row = x.cols | None -> false) | None -> false} =
  pixels_ok_def x; Fill.every_at ((grid_ok x.rows) x.cols) x.maps m 0 (Iarray.length x.maps); Vox_iarray.at_get x.maps m;
  let g = Iarray.Refined.get x.maps m in
  grid_ok_def x.rows x.cols m g; Fill.every_at (map_row_ok x.cols) g r 0 x.rows; Vox_iarray.at_get g r;
  map_row_ok_def x.cols r (Iarray.Refined.get g r)

(* {1 The sum up to a pixel}  All rows before [r], and the first [n] pixels of [r]. *)

let[@def] so_far (x : input @ immutable total) (q : what) (k : int) (r : int) (n : int) : Bigint.t = Bigint.add (in_rows x q k r) (in_row x q k r n)

let (next_pixel @ total) (x : input) (q : what) (k : int) (r : int) (n : index) :
    {u : unit | so_far x q k r (n + 1) = Bigint.add (so_far x q k r n) (amount x q k r n) || n = 4_611_686_018_427_387_903} =
  so_far_def x q k r (n + 1); so_far_def x q k r n; in_row_def x q k r (n + 1)

let (next_row @ total) (x : input) (q : what) (k : int) (r : {r : int | 0 <= r && r < 1_000_000_000}) : {u : unit | so_far x q k (r + 1) 0 = so_far x q k r x.cols} =
  so_far_def x q k (r + 1) 0; so_far_def x q k r x.cols; in_row_def x q k (r + 1) 0; in_rows_def x q k (r + 1)

let (begins @ total) (x : input) (q : what) (k : int) : {u : unit | so_far x q k 0 0 = 0Z} =
  so_far_def x q k 0 0; in_row_def x q k 0 0; in_rows_def x q k 0

let (ends @ total) (x : input) (q : what) (k : int) : {u : unit | so_far x q k x.rows 0 = total x q k} =
  so_far_def x q k x.rows 0; in_row_def x q k x.rows 0; total_def x q k

module Bound = struct
  open Bigint
  let[@def] upto (cols : int) (rows : t) (n : int) (a : int) = of_int cols * rows + of_int n * of_int a

  let (more @ total) (cols : int) (rows : t) (n : int) (a : index) (m : {m : int | Stdlib.( <= ) n m}) :
      {u : unit | upto cols rows n a + (of_int m - of_int n) * of_int a = upto cols rows m a && upto cols rows n a <= upto cols rows m a} =
    upto_def cols rows n a; upto_def cols rows m a

  let (row @ total) (cols : int) (rows : t) (a : int) : {u : unit | upto cols rows cols a = upto cols (rows + of_int a) 0 0} =
    upto_def cols rows cols a; upto_def cols (rows + of_int a) 0 0

  let (one @ total) (cols : int) (rows : t) (n : place) (a : int) :
      {u : unit | upto cols rows (Stdlib.( + ) n 1) a = upto cols rows n a + of_int a} =
    upto_def cols rows n a; upto_def cols rows (Stdlib.( + ) n 1) a

  let (less @ total) (cols : index) (rows : t) (all : {all : t | rows <= all}) : {u : unit | upto cols rows 0 0 <= of_int cols * all} =
    upto_def cols rows 0 0
end

let (amount_range @ total) (x : {x : input | pixels_ok x}) (q : what) (k : int) (r : {r : int | 0 <= r && r < x.rows}) (c : int) :
    {u : unit | Bigint.( <= ) 0Z (amount x q k r c) && Bigint.( <= ) (amount x q k r c) (Bigint.of_int (item x.ground r))} =
  amount_def x q k r c; ground_at x r

let rec (row_range @ total) (x : {x : input | pixels_ok x}) (q : what) (k : int) (r : {r : int | 0 <= r && r < x.rows}) (n : {n : int | 0 <= n && n <= x.cols}) (s : Bigint.t) :
    {u : unit | Bigint.( <= ) 0Z (in_row x q k r n)
      && Bigint.( <= ) (Bigint.add (Bound.upto x.cols s 0 0) (in_row x q k r n)) (Bound.upto x.cols s n (item x.ground r))} =
  in_row_def x q k r n; pixels_ok_def x;
  if n = 0 then begin Bound.upto_def x.cols s 0 0; Bound.upto_def x.cols s 0 (item x.ground r) end
  else begin row_range x q k r (n - 1) s; amount_range x q k r (n - 1); Bound.one x.cols s (n - 1) (item x.ground r) end
[@@decreases let n : int = n in n]

let rec (rows_range @ total) (x : {x : input | pixels_ok x}) (q : what) (k : int) (r : {r : int | 0 <= r && r <= x.rows}) :
    {u : unit | Bigint.( <= ) 0Z (in_rows x q k r) && Bigint.( <= ) (in_rows x q k r) (Bound.upto x.cols (sum x.ground r) 0 0)} =
  in_rows_def x q k r; sum_def x.ground r; pixels_ok_def x;
  if r = 0 then Bound.upto_def x.cols 0Z 0 0
  else begin
    rows_range x q k (r - 1); row_range x q k (r - 1) x.cols (sum x.ground (r - 1)); Bound.row x.cols (sum x.ground (r - 1)) (item x.ground (r - 1))
  end
[@@decreases let r : int = r in r]

let rec (sum_grows @ total) (x : {x : input | pixels_ok x}) (r : {r : int | 0 <= r && r <= x.rows}) (n : {n : int | r <= n && n <= x.rows}) :
    {u : unit | Bigint.( <= ) (sum x.ground r) (sum x.ground n)} =
  if r = n then () else begin sum_def x.ground n; ground_at x (n - 1); sum_grows x r (n - 1) end
[@@decreases let r : int = r in let n : int = n in n - r]

(* No sum of areas is above 10^16. *)
let (so_far_range @ total) (x : {x : input | pixels_ok x}) (q : what) (k : int) (r : {r : int | 0 <= r && r <= x.rows}) (n : {n : int | 0 <= n && n <= x.cols && (n = 0 || r < x.rows)}) :
    {u : unit | Bigint.( <= ) 0Z (so_far x q k r n) && Bigint.( <= ) (so_far x q k r n) 10_000_000_000_000_000Z} =
  so_far_def x q k r n; rows_range x q k r; pixels_ok_def x; product_def x.cols (sum x.ground x.rows);
  if r = x.rows then begin in_row_def x q k r n; Bound.less x.cols (sum x.ground r) (sum x.ground x.rows) end
  else begin
    let s = sum x.ground r in let a = item x.ground r in
    ground_at x r; row_range x q k r n s; Bound.more x.cols s n a x.cols; Bound.row x.cols s a;
    sum_def x.ground (r + 1); sum_grows x (r + 1) x.rows; Bound.less x.cols (sum x.ground (r + 1)) (sum x.ground x.rows)
  end

let (total_range @ total) (x : {x : input | pixels_ok x}) (q : what) (k : int) :
    {u : unit | Bigint.( <= ) 0Z (total x q k) && Bigint.( <= ) (total x q k) 10_000_000_000_000_000Z} =
  ends x q k; pixels_ok_def x; so_far_range x q k x.rows 0

(* {1 Weighted sums} *)

let[@def] rec weighted_far (x : input @ immutable total) (l : term list) (below : selection option) (k : int) (r : int) (n : int) : Bigint.t =
  match l with
  | [] -> 0Z
  | t :: later -> Bigint.add (Bigint.mul (Bigint.of_int t.weight) (so_far x (within t below) k r n)) (weighted_far x later below k r n)

(* What pixel [c] of row [r] adds. *)
let[@def] rec gain (x : input @ immutable total) (l : term list) (below : selection option) (r : int) (c : int) : Bigint.t =
  match l with
  | [] -> 0Z
  | t :: later -> Bigint.add (if counts x (within t below) r c then Bigint.mul (Bigint.of_int t.weight) (Bigint.of_int (item x.ground r)) else 0Z) (gain x later below r c)

let rec (weighted_next @ total) (x : input) (l : term list) (below : selection option) (k : int) (r : int) (n : {n : int | 0 <= n && n < 1_000_000_000}) :
    {u : unit | weighted_far x l below k r (n + 1) = Bigint.add (weighted_far x l below k r n) (if cell x.ids r n = k then gain x l below r n else 0Z)} =
  weighted_far_def x l below k r (n + 1); weighted_far_def x l below k r n; gain_def x l below r n;
  match l with
  | [] -> ()
  | t :: later ->
    let q = within t below in
    weighted_next x later below k r n; next_pixel x q k r n; amount_def x q k r n; within_def t below

let rec (weighted_row @ total) (x : input) (l : term list) (below : selection option) (k : int) (r : {r : int | 0 <= r && r < 1_000_000_000}) :
    {u : unit | weighted_far x l below k (r + 1) 0 = weighted_far x l below k r x.cols} =
  weighted_far_def x l below k (r + 1) 0; weighted_far_def x l below k r x.cols;
  match l with [] -> () | t :: later -> next_row x (within t below) k r; weighted_row x later below k r

let rec (weighted_begins @ total) (x : input) (l : term list) (below : selection option) (k : int) : {u : unit | weighted_far x l below k 0 0 = 0Z} =
  weighted_far_def x l below k 0 0;
  match l with [] -> () | t :: later -> begins x (within t below) k; weighted_begins x later below k

let rec (weighted_ends @ total) (x : input) (l : term list) (below : selection option) (k : int) : {u : unit | weighted_far x l below k x.rows 0 = weighted x l below k} =
  weighted_far_def x l below k x.rows 0; weighted_def x l below k;
  match l with [] -> () | t :: later -> ends x (within t below) k; weighted_ends x later below k

(* 20 terms with a weight of 10 on 10^16 cm2 are 2 x 10^18. *)
let rec (weighted_range @ total) (x : {x : input | pixels_ok x}) (maps : int) (most : {m : int | 0 <= m && m <= 20}) (l : {l : term list | terms_ok maps most l}) (below : selection option) (k : int)
    (r : {r : int | 0 <= r && r <= x.rows}) (n : {n : int | 0 <= n && n <= x.cols && (n = 0 || r < x.rows)}) :
    {u : unit | Bigint.( <= ) 0Z (weighted_far x l below k r n) && Bigint.( <= ) (weighted_far x l below k r n) (Bigint.mul 100_000_000_000_000_000Z (Bigint.of_int most))} =
  weighted_far_def x l below k r n; terms_ok_def maps most l;
  match l with
  | [] -> ()
  | t :: later -> so_far_range x (within t below) k r n; weighted_range x maps (most - 1) later below k r n

let rec (gain_range @ total) (x : {x : input | pixels_ok x}) (maps : int) (most : {m : int | 0 <= m && m <= 20}) (l : {l : term list | terms_ok maps most l}) (below : selection option)
    (r : {r : int | 0 <= r && r < x.rows}) (c : int) :
    {u : unit | Bigint.( <= ) 0Z (gain x l below r c) && Bigint.( <= ) (gain x l below r c) (Bigint.mul 1_000_000_000_000Z (Bigint.of_int most))} =
  gain_def x l below r c; terms_ok_def maps most l;
  match l with [] -> () | _ :: later -> ground_at x r; gain_range x maps (most - 1) later below r c

(* Only the pixels where [below] is yes add to the share. *)
let rec (gain_below @ total) (x : input) (l : term list) (b : selection) (r : int) (c : int) :
    {u : unit | gain x l (Some b) r c = (if same (status x b r c) Yes then gain x l None r c else 0Z)} =
  gain_def x l (Some b) r c; gain_def x l None r c;
  match l with
  | [] -> ()
  | t :: later ->
    within_def t (Some b); within_def t None; counts_def x (Both (t.what, b)) r c; counts_def x (Taken t.what) r c; gain_below x later b r c

(* {1 The four sums of a figure} *)

let[@def] quantity (x : input @ immutable total) (f : figure) (j : int) (k : int) (r : int) (n : int) : Bigint.t =
  if j = 0 then weighted_far x f.terms None k r n
  else if j = 1 then so_far x (Unknown f) k r n
  else match f.below with
    | None -> 0Z
    | Some b -> if j = 2 then so_far x (Taken b) k r n else weighted_far x f.terms f.below k r n

let[@def] adds (x : input @ immutable total) (f : figure) (j : int) (r : int) (c : int) : Bigint.t =
  if j = 0 then gain x f.terms None r c
  else if j = 1 then (if counts x (Unknown f) r c then Bigint.of_int (item x.ground r) else 0Z)
  else match f.below with
    | None -> 0Z
    | Some b -> if same (status x b r c) Yes then (if j = 2 then Bigint.of_int (item x.ground r) else gain x f.terms None r c) else 0Z

let (quantity_next @ total) (x : input) (f : figure) (j : int) (k : int) (r : int) (n : {n : int | 0 <= n && n < 1_000_000_000}) :
    {u : unit | quantity x f j k r (n + 1) = Bigint.add (quantity x f j k r n) (if cell x.ids r n = k then adds x f j r n else 0Z)} =
  quantity_def x f j k r (n + 1); quantity_def x f j k r n; adds_def x f j r n;
  if j = 0 then weighted_next x f.terms None k r n
  else if j = 1 then begin next_pixel x (Unknown f) k r n; amount_def x (Unknown f) k r n end
  else match f.below with
    | None -> ()
    | Some b ->
      if j = 2 then begin next_pixel x (Taken b) k r n; amount_def x (Taken b) k r n; counts_def x (Taken b) r n end
      else begin weighted_next x f.terms f.below k r n; gain_below x f.terms b r n end

let (quantity_row @ total) (x : input) (f : figure) (j : int) (k : int) (r : {r : int | 0 <= r && r < 1_000_000_000}) :
    {u : unit | quantity x f j k (r + 1) 0 = quantity x f j k r x.cols} =
  quantity_def x f j k (r + 1) 0; quantity_def x f j k r x.cols;
  weighted_row x f.terms None k r; next_row x (Unknown f) k r; weighted_row x f.terms f.below k r;
  match f.below with None -> () | Some b -> next_row x (Taken b) k r

let (quantity_begins @ total) (x : input) (f : figure) (j : int) (k : int) : {u : unit | quantity x f j k 0 0 = 0Z} =
  quantity_def x f j k 0 0; weighted_begins x f.terms None k; begins x (Unknown f) k; weighted_begins x f.terms f.below k;
  match f.below with None -> () | Some b -> begins x (Taken b) k

let (quantity_range @ total) (x : {x : input | pixels_ok x}) (maps : int) (f : {f : figure | figure_ok maps f}) (j : int) (k : int)
    (r : {r : int | 0 <= r && r <= x.rows}) (n : {n : int | 0 <= n && n <= x.cols && (n = 0 || r < x.rows)}) :
    {u : unit | Bigint.( <= ) 0Z (quantity x f j k r n) && Bigint.( <= ) (quantity x f j k r n) 2_000_000_000_000_000_000Z} =
  quantity_def x f j k r n; figure_ok_def maps f; weighted_range x maps 20 f.terms None k r n; weighted_range x maps 20 f.terms f.below k r n;
  so_far_range x (Unknown f) k r n;
  match f.below with None -> () | Some b -> so_far_range x (Taken b) k r n

let (adds_range @ total) (x : {x : input | pixels_ok x}) (maps : int) (f : {f : figure | figure_ok maps f}) (j : int) (r : {r : int | 0 <= r && r < x.rows}) (c : int) :
    {u : unit | Bigint.( <= ) 0Z (adds x f j r c) && Bigint.( <= ) (adds x f j r c) 20_000_000_000_000Z} =
  adds_def x f j r c; figure_ok_def maps f; gain_range x maps 20 f.terms None r c; ground_at x r

(* {1 A watershed without pixels} *)

(* The number of pixels is 0 exactly when their area is. *)
let rec (row_empty @ total) (x : {x : input | pixels_ok x}) (k : int) (r : {r : int | 0 <= r && r < x.rows}) (n : {n : int | 0 <= n && n <= x.cols}) :
    {u : unit | (in_row x Number k r n = 0Z) = (in_row x Whole k r n = 0Z)} =
  in_row_def x Number k r n; in_row_def x Whole k r n;
  if n = 0 then () else begin
    row_empty x k r (n - 1); amount_def x Number k r (n - 1); amount_def x Whole k r (n - 1); counts_def x Number r (n - 1); counts_def x Whole r (n - 1); ground_at x r;
    row_range x Number k r (n - 1) 0Z; row_range x Whole k r (n - 1) 0Z
  end
[@@decreases let n : int = n in n]

let rec (rows_empty @ total) (x : {x : input | pixels_ok x}) (k : int) (r : {r : int | 0 <= r && r <= x.rows}) :
    {u : unit | (in_rows x Number k r = 0Z) = (in_rows x Whole k r = 0Z)} =
  in_rows_def x Number k r; in_rows_def x Whole k r;
  if r = 0 then () else begin
    pixels_ok_def x; rows_empty x k (r - 1); row_empty x k (r - 1) x.cols; rows_range x Number k (r - 1); rows_range x Whole k (r - 1);
    row_range x Number k (r - 1) x.cols 0Z; row_range x Whole k (r - 1) x.cols 0Z
  end
[@@decreases let r : int = r in r]

let (empty @ total) (x : {x : input | pixels_ok x}) (k : int) : {u : unit | (total x Number k = 0Z) = (total x Whole k = 0Z)} =
  pixels_ok_def x; rows_empty x k x.rows; total_def x Number k; total_def x Whole k
