(* The results from the sums, and the whole calculation. *)
open Values
open Borrow_iarray
open Area_spec
open Area_facts
open Area_kernel

(* {1 One set of pixels within another} *)

let rec (row_less @ total) (x : table_input) (p : what) (q : {q : what | (match p with Number -> false | _ -> true) && (match q with Number -> false | _ -> true)}) (k : int) (r : {r : int | 0 <= r && r < x.rows}) (n : {n : int | 0 <= n && n <= x.cols})
    (fact : ((c : {c : int | 0 <= c && c < x.cols}) -> {u : unit | not (counts x p r c) || counts x q r c}) @ total) :
    {u : unit | Bigint.( <= ) (in_row x p k r n) (in_row x q k r n)} =
  in_row_def x p k r n; in_row_def x q k r n;
  if n = 0 then () else begin
    ground_at x r; amount_def x p k r (n - 1); amount_def x q k r (n - 1); fact (n - 1); row_less x p q k r (n - 1) (fun c -> fact c)
  end
[@@decreases let n : int = n in n]

let rec (rows_less @ total) (x : table_input) (p : what) (q : {q : what | (match p with Number -> false | _ -> true) && (match q with Number -> false | _ -> true)}) (k : int) (n : {n : int | 0 <= n && n <= x.rows})
    (fact : ((r : {r : int | 0 <= r && r < x.rows}) -> (c : {c : int | 0 <= c && c < x.cols}) -> {u : unit | not (counts x p r c) || counts x q r c}) @ total) :
    {u : unit | Bigint.( <= ) (in_rows x p k n) (in_rows x q k n)} =
  in_rows_def x p k n; in_rows_def x q k n;
  if n = 0 then () else begin
    pixels_ok_def x; row_less x p q k (n - 1) x.cols (fun c -> fact (n - 1) c); rows_less x p q k (n - 1) (fun r c -> fact r c)
  end
[@@decreases let n : int = n in n]

(* When every pixel that counts for [p] counts for [q], the area of [p] is not larger. *)
let (less @ total) (x : table_input) (p : what) (q : {q : what | (match p with Number -> false | _ -> true) && (match q with Number -> false | _ -> true)}) (k : int)
    (fact : ((r : {r : int | 0 <= r && r < x.rows}) -> (c : {c : int | 0 <= c && c < x.cols}) -> {u : unit | not (counts x p r c) || counts x q r c}) @ total) :
    {u : unit | Bigint.( <= ) (total x p k) (total x q k)} =
  pixels_ok_def x; total_def x p k; total_def x q k; rows_less x p q k x.rows (fun r c -> fact r c)

(* A share is at most the sum of the weights, and so at most 200. *)
let rec (share_top @ total) (x : table_input) (maps : int) (most : {m : int | 0 <= m && m <= 20}) (l : {l : term list | terms_ok maps most l}) (b : selection) (k : int) :
    {u : unit | Bigint.( <= ) 0Z (weighted x l (Some b) k) && Bigint.( <= ) (weighted x l (Some b) k) (Bigint.mul (Bigint.mul 10Z (Bigint.of_int most)) (total x (Taken b) k))} =
  weighted_def x l (Some b) k; terms_ok_def maps most l; total_range x (Taken b) k;
  match l with
  | [] -> ()
  | t :: later ->
    within_def t (Some b); total_range x (Both (t.what, b)) k; share_top x maps (most - 1) later b k;
    less x (Both (t.what, b)) (Taken b) k (fun r c -> counts_def x (Both (t.what, b)) r c; counts_def x (Taken b) r c)

(* {1 The share} *)

let (share @ total) (s : {s : int | 0 <= s}) (u : {u : int | 0 < u && u <= 10_000_000_000_000_000 && Bigint.( <= ) (Bigint.of_int s) (Bigint.mul 200Z (Bigint.of_int u))}) :
    {q : int | Exact.rounded (Bigint.mul 1_000_000Z (Bigint.of_int s)) (Bigint.of_int u) (Bigint.of_int q) && 0 <= q} =
  if s <= 4_000_000_000_000 then begin
    let q = Shares.share_of Rounding.Nearest Shares.Per_million s u (-1_000_000) in
    ghost_ (Shares.is_share_def Rounding.Nearest Shares.Per_million s u (-1_000_000) q; Shares.scaled_def Shares.Per_million s;
      Rounding.rounds_def Rounding.Nearest (Shares.scaled Shares.Per_million s) u q; Rounding.Exact.nearest_def (Shares.scaled Shares.Per_million s) u q;
      Exact.rounded_def (Bigint.mul 1_000_000Z (Bigint.of_int s)) (Bigint.of_int u) (Bigint.of_int q));
    q
  end else begin
    let a = Bigint.mul 1_000_000Z (Bigint.of_int s) in
    let b = Bigint.of_int u in
    let q = Bigint.div (Bigint.add (Bigint.mul 2Z a) b) (Bigint.mul 2Z b) in
    ghost_ (Exact.rounded_def a b q);
    match Bigint.to_int_opt q with Some q -> q | None -> 0
  end

(* {1 Columns} *)

let[@def] all_land : figure = { terms = [{ weight = 1; what = { word = 1; tests = [] } }]; below = None }

let (all_land_is @ total) (x : table_input) (k : int) : {u : unit | weighted x all_land.terms None k = total x Whole k && figure_ok (Iarray.length x.maps) all_land} =
  let s = { word = 1; tests = [] } in let t = { weight = 1; what = s } in let n = Iarray.length x.maps in
  all_land_def (); weighted_def x [t] None k; weighted_def x [] None k; within_def t None;
  let (yes @ total) (r : int) (c : int) : {u : unit | counts x (Taken s) r c && counts x Whole r c} =
    counts_def x (Taken s) r c; counts_def x Whole r c; status_def x s r c; some_test_def x No [] r c; every_test_def x Yes [] r c; same_def Yes Yes in
  less x (Taken s) Whole k (fun r c -> yes r c); less x Whole (Taken s) k (fun r c -> yes r c);
  figure_ok_def n all_land; terms_ok_def n 20 [t]; terms_ok_def n 19 []; selection_ok_def n s; tests_ok_def n 20 []

(* What the sums say of the watershed [k]. *)
let (sums_say @ total) (x : table_input) (f : {f : figure | figure_ok (Iarray.length x.maps) f})
    (a : {a : int iarray | Iarray.length a = 4 * x.sheds && Fill.every ((((slot x) f) x.rows) 0) a 0 (4 * x.sheds)}) (k : {k : int | 1 <= k && k <= x.sheds}) :
    {u : unit | Bigint.of_int (item a (k - 1)) = weighted x f.terms None k
      && Bigint.of_int (item a (x.sheds + (k - 1))) = total x (Unknown f) k
      && (match f.below with
          | None -> item a (2 * x.sheds + (k - 1)) = 0 && item a (3 * x.sheds + (k - 1)) = 0
          | Some b -> Bigint.of_int (item a (2 * x.sheds + (k - 1))) = total x (Taken b) k && Bigint.of_int (item a (3 * x.sheds + (k - 1))) = weighted x f.terms f.below k)} =
  pixels_ok_def x;
  let w = x.sheds in let i = k - 1 in
  let (at @ total) (j : {j : int | 0 <= j && j <= 3}) (i : {i : int | i = (if j = 0 then 0 else if j = 1 then w else if j = 2 then 2 * w else 3 * w) + (k - 1)}) :
      {u : unit | Bigint.of_int (item a i) = quantity x f j k x.rows 0} =
    slot_at x f x.rows 0 a i; kind_def w i; shed_def w i in
  at 0 i; at 1 (w + i); at 2 (2 * w + i); at 3 (3 * w + i);
  quantity_def x f 0 k x.rows 0; quantity_def x f 1 k x.rows 0; quantity_def x f 2 k x.rows 0; quantity_def x f 3 k x.rows 0;
  weighted_ends x f.terms None k; ends x (Unknown f) k; weighted_ends x f.terms f.below k;
  match f.below with None -> () | Some b -> ends x (Taken b) k

(* The four numbers of a watershed, one column at a time. *)
let[@def] area_ok : input @ immutable total -> (figure -> (int -> int -> bool) @ total stateless) @ total stateless = fun x f i v ->
  if total x Number (i + 1) = 0Z then missing v else Bigint.of_int v = weighted x f.terms None (i + 1)

let[@def] opened_ok : input @ immutable total -> (figure -> (int -> int -> bool) @ total stateless) @ total stateless = fun x f i v ->
  if total x Number (i + 1) = 0Z then missing v else Bigint.of_int v = total x (Unknown f) (i + 1)

let[@def] under_ok : input @ immutable total -> (figure -> (int -> int -> bool) @ total stateless) @ total stateless = fun x f i v ->
  if total x Number (i + 1) = 0Z then missing v else match f.below with None -> missing v | Some b -> Bigint.of_int v = total x (Taken b) (i + 1)

let[@def] share_ok : input @ immutable total -> (figure -> (int -> int -> bool) @ total stateless) @ total stateless = fun x f i v ->
  if total x Number (i + 1) = 0Z then missing v else match f.below with
    | None -> missing v
    | Some b ->
      if total x (Taken b) (i + 1) = 0Z then missing v
      else Exact.rounded (Bigint.mul 1_000_000Z (weighted x f.terms f.below (i + 1))) (total x (Taken b) (i + 1)) (Bigint.of_int v)

let rec (column_from @ total) (x : table_input) (f : figure) (o : {o : column | Iarray.length o.area = x.sheds && Iarray.length o.opened = x.sheds && Iarray.length o.under = x.sheds && Iarray.length o.share = x.sheds
      && Fill.every ((area_ok x) f) o.area 0 x.sheds && Fill.every ((opened_ok x) f) o.opened 0 x.sheds && Fill.every ((under_ok x) f) o.under 0 x.sheds && Fill.every ((share_ok x) f) o.share 0 x.sheds})
    (n : {n : int | 0 <= n && n <= x.sheds}) : {u : unit | all_figures x f o n} =
  all_figures_def x f o n;
  if n = 0 then () else begin
    let i = n - 1 in
    Fill.every_at ((area_ok x) f) o.area i 0 x.sheds; Fill.every_at ((opened_ok x) f) o.opened i 0 x.sheds; Fill.every_at ((under_ok x) f) o.under i 0 x.sheds; Fill.every_at ((share_ok x) f) o.share i 0 x.sheds;
    area_ok_def x f i (Iarray.Refined.get o.area i); opened_ok_def x f i (Iarray.Refined.get o.opened i); under_ok_def x f i (Iarray.Refined.get o.under i); share_ok_def x f i (Iarray.Refined.get o.share i);
    item_def o.area i; item_def o.opened i; item_def o.under i; item_def o.share i;
    is_figure_def x f o n; column_from x f o (n - 1)
  end
[@@decreases let n : int = n in n]

(* [room] gives an array for the sums. [present] is missing for a watershed without pixels. *)
let (column @ total) (x : table_input) (f : {f : figure | figure_ok (Iarray.length x.maps) f}) (room : {t : int iarray | Iarray.length t = 4 * x.sheds})
    (present : {a : int iarray | Iarray.length a = x.sheds}) (present_is : ((k : {k : int | 1 <= k && k <= x.sheds}) -> {u : unit | (item present (k - 1) = -1_000_000) = (total x Number k = 0Z)}) @ total) :
    {o : column | is_column x f o} =
  let w = x.sheds in
  ghost_ (pixels_ok_def x);
  let a = sums x f room in
  let area = Fill.tabulate ((area_ok x) f) w (fun i ->
    let v = if get present i = -1_000_000 then -1_000_000 else get a i in
    ghost_ (present_is (i + 1); sums_say x f a (i + 1); area_ok_def x f i v); v) present in
  let opened = Fill.tabulate ((opened_ok x) f) w (fun i ->
    let v = if get present i = -1_000_000 then -1_000_000 else get a (w + i) in
    ghost_ (present_is (i + 1); sums_say x f a (i + 1); opened_ok_def x f i v); v) present in
  let below = (match f.below with None -> false | Some _ -> true) in
  let under = Fill.tabulate ((under_ok x) f) w (fun i ->
    let v = if get present i = -1_000_000 || not below then -1_000_000 else get a (2 * w + i) in
    ghost_ (present_is (i + 1); sums_say x f a (i + 1); under_ok_def x f i v); v) present in
  let share = Fill.tabulate ((share_ok x) f) w (fun i ->
    ghost_ (present_is (i + 1); sums_say x f a (i + 1); figure_ok_def (Iarray.length x.maps) f;
      match f.below with None -> () | Some b -> total_range x (Taken b) (i + 1); share_top x (Iarray.length x.maps) 20 f.terms b (i + 1));
    let u = get a (2 * w + i) in
    let v = if get present i = -1_000_000 || not below || u = 0 then -1_000_000 else share (get a (3 * w + i)) u in
    ghost_ (share_ok_def x f i v); v) present in
  let o = { area; opened; under; share } in
  ghost_ (column_from x f o w; is_column_def x f o);
  o

let rec (columns @ total) (x : table_input) (most : int) (l : {l : figure list | figures_ok (Iarray.length x.maps) most l}) (room : {t : int iarray | Iarray.length t = 4 * x.sheds})
    (present : {a : int iarray | Iarray.length a = x.sheds}) (present_is : ((k : {k : int | 1 <= k && k <= x.sheds}) -> {u : unit | (item present (k - 1) = -1_000_000) = (total x Number k = 0Z)}) @ total) :
    {o : column list | are_columns x l o} =
  ghost_ (figures_ok_def (Iarray.length x.maps) most l);
  match l with
  | [] -> ghost_ (are_columns_def x l []); []
  | f :: later ->
    let a = column x f room present (fun k -> present_is k) in
    let o = columns x (most - 1) later room present (fun k -> present_is k) in
    ghost_ (are_columns_def x l (a :: o));
    a :: o

let[@def] whole_ok : input @ immutable total -> (int -> int -> bool) @ total stateless = fun x i v ->
  if total x Number (i + 1) = 0Z then missing v else Bigint.of_int v = total x Whole (i + 1)

let rec (whole_from @ total) (x : table_input) (a : {a : int iarray | Iarray.length a = x.sheds && Fill.every (whole_ok x) a 0 x.sheds}) (n : {n : int | 0 <= n && n <= x.sheds}) : {u : unit | all_wholes x a n} =
  all_wholes_def x a n;
  if n = 0 then () else begin
    let i = n - 1 in
    Fill.every_at (whole_ok x) a i 0 x.sheds; whole_ok_def x i (Iarray.Refined.get a i); item_def a i; is_whole_def x a n; whole_from x a (n - 1)
  end
[@@decreases let n : int = n in n]

(* The whole calculation. [room] gives an array for the sums of a figure. *)
let (answer @ total) (x : input) (room : {t : int iarray | x.sheds < 1 || 1_000_000 < x.sheds || Iarray.length t = 4 * x.sheds}) : {o : sheet option | is_answer x o} =
  if Area_check.check x then begin
    ghost_ (accepted_def x; pixels_ok_def x; table_ok_def x; all_land_is x 1);
    let w = x.sheds in
    let f = all_land in
    let a = sums x f room in
    let present = Vox_iarray.sub a 0 w in
    let whole = Fill.tabulate (whole_ok x) w (fun i ->
      let v = get a i in
      let v = if v = 0 then -1_000_000 else v in
      ghost_ (sums_say x f a (i + 1); all_land_is x (i + 1); empty x (i + 1); whole_ok_def x i v); v) present in
    let columns = columns x 200 x.figures room whole (fun k -> total_range x Whole k;
      Fill.every_at (whole_ok x) whole (k - 1) 0 w; whole_ok_def x (k - 1) (Iarray.Refined.get whole (k - 1)); item_def whole (k - 1)) in
    let s = { whole; columns } in
    ghost_ (whole_from x whole w; is_sheet_def x s; is_answer_def x (Some s));
    Some s
  end else begin
    ghost_ (is_answer_def x None); None
  end
