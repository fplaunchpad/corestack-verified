(* Laws for any table: what is not known, the order of the pixels, pixels of no watershed, one answer. *)
open Values
open Borrow_iarray
open Area_spec
open Area_facts
open Area_kernel

(* {1 Two inputs on the same land} *)

let[@def] alike (x : input @ immutable total) (y : input @ immutable total) : bool @ ghost = ghost_ (
  x.sheds = y.sheds && x.rows = y.rows && x.cols = y.cols && x.ground === y.ground && x.ids === y.ids && x.figures === y.figures)

type real = {q : what | match q with Number -> false | _ -> true}

(* The pixels of [q] in [y] are among those of [p] or [u] in [x]: so is their area. *)
let rec (row_covered @ total) (x : table_input) (y : {y : table_input | alike x y}) (q : real) (p : real) (u : real) (k : int) (r : {r : int | 0 <= r && r < x.rows}) (n : {n : int | 0 <= n && n <= x.cols})
    (fact : ((c : {c : int | 0 <= c && c < x.cols}) -> {t : unit | not (counts y q r c) || counts x p r c || counts x u r c}) @ total) :
    {t : unit | Bigint.( <= ) (in_row y q k r n) (Bigint.add (in_row x p k r n) (in_row x u k r n))} =
  alike_def x y; in_row_def y q k r n; in_row_def x p k r n; in_row_def x u k r n;
  if n = 0 then () else begin
    ground_at x r; amount_def y q k r (n - 1); amount_def x p k r (n - 1); amount_def x u k r (n - 1); fact (n - 1); row_covered x y q p u k r (n - 1) (fun c -> fact c)
  end
[@@decreases let n : int = n in n]

let rec (rows_covered @ total) (x : table_input) (y : {y : table_input | alike x y}) (q : real) (p : real) (u : real) (k : int) (n : {n : int | 0 <= n && n <= x.rows})
    (fact : ((r : {r : int | 0 <= r && r < x.rows}) -> (c : {c : int | 0 <= c && c < x.cols}) -> {t : unit | not (counts y q r c) || counts x p r c || counts x u r c}) @ total) :
    {t : unit | Bigint.( <= ) (in_rows y q k n) (Bigint.add (in_rows x p k n) (in_rows x u k n))} =
  alike_def x y; in_rows_def y q k n; in_rows_def x p k n; in_rows_def x u k n;
  if n = 0 then () else begin pixels_ok_def x; row_covered x y q p u k (n - 1) x.cols (fun c -> fact (n - 1) c); rows_covered x y q p u k (n - 1) (fun r c -> fact r c) end
[@@decreases let n : int = n in n]

let (covered @ total) (x : table_input) (y : {y : table_input | alike x y}) (q : real) (p : real) (u : real) (k : int)
    (fact : ((r : {r : int | 0 <= r && r < x.rows}) -> (c : {c : int | 0 <= c && c < x.cols}) -> {t : unit | not (counts y q r c) || counts x p r c || counts x u r c}) @ total) :
    {t : unit | Bigint.( <= ) (total y q k) (Bigint.add (total x p k) (total x u k))} =
  alike_def x y; pixels_ok_def x; total_def y q k; total_def x p k; total_def x u k; rows_covered x y q p u k x.rows (fun r c -> fact r c)

(* {1 Every way to fill in the missing classes}

   [y] has the classes of [x] wherever [x] has one after step 1, and any class or none where it has none. *)

let rec (tests_settle @ total) (x : input) (y : input) (l : test list) (r : int) (c : int)
    (more : ((m : int) -> {t : unit | known_class x m r c = -1_000_000 || known_class y m r c = known_class x m r c}) @ total) :
    {t : unit | (not (some_test x No l r c) || some_test y No l r c) && (not (every_test x Yes l r c) || every_test y Yes l r c)
      && (not (some_test x Yes l r c) || some_test y Yes l r c) && (not (every_test x No l r c) || every_test y No l r c)
      && not (some_test y No l r c && every_test y Yes l r c)} =
  some_test_def x No l r c; some_test_def y No l r c; every_test_def x Yes l r c; every_test_def y Yes l r c;
  some_test_def x Yes l r c; some_test_def y Yes l r c; every_test_def x No l r c; every_test_def y No l r c;
  match l with
  | [] -> ()
  | t :: later ->
    more t.map; test_status_def x t r c; test_status_def y t r c;
    let a = test_status x t r c in let b = test_status y t r c in
    same_def a No; same_def a Yes; same_def b No; same_def b Yes; tests_settle x y later r c (fun m -> more m)

(* What is yes or no stays so. *)
let (settled @ total) (x : input) (y : input) (s : selection) (r : int) (c : int)
    (more : ((m : int) -> {t : unit | known_class x m r c = -1_000_000 || known_class y m r c = known_class x m r c}) @ total) :
    {t : unit | match status x s r c with Yes -> status y s r c === Yes | No -> status y s r c === No | Open -> true} =
  status_def x s r c; status_def y s r c; tests_settle x y s.tests r c (fun m -> more m); Area_pixel.apart y s.tests r c

let rec (rows_within @ total) (x : table_input) (y : {y : table_input | alike x y}) (q : real) (k : int) (r : {r : int | 0 <= r && r <= x.rows}) (n : {n : int | 0 <= n && n <= x.cols && (n = 0 || r < x.rows)})
    (fact : ((r : {r : int | 0 <= r && r < x.rows}) -> (c : {c : int | 0 <= c && c < x.cols}) -> {t : unit | not (counts x q r c) || counts y q r c}) @ total) :
    {t : unit | Bigint.( <= ) (so_far x q k r n) (so_far y q k r n)} =
  alike_def x y; pixels_ok_def x;
  if n > 0 then begin
    let c = n - 1 in
    next_pixel x q k r c; next_pixel y q k r c; fact r c; amount_def x q k r c; amount_def y q k r c; ground_at x r; rows_within x y q k r c (fun r c -> fact r c)
  end
  else if r > 0 then begin next_row x q k (r - 1); next_row y q k (r - 1); rows_within x y q k (r - 1) x.cols (fun r c -> fact r c) end
  else begin begins x q k; begins y q k end
[@@decreases (let r : int = r in r), (let n : int = n in n)]

let (within_other @ total) (x : table_input) (y : {y : table_input | alike x y}) (q : real) (k : int)
    (fact : ((r : {r : int | 0 <= r && r < x.rows}) -> (c : {c : int | 0 <= c && c < x.cols}) -> {t : unit | not (counts x q r c) || counts y q r c}) @ total) :
    {t : unit | Bigint.( <= ) (total x q k) (total y q k)} =
  alike_def x y; pixels_ok_def x; ends x q k; ends y q k; rows_within x y q k x.rows 0 (fun r c -> fact r c)

let[@def] rec has (t : term) (l : term list) : bool @ ghost = ghost_ (match l with [] -> false | a :: later -> a === t || has t later)

let[@def] rec weights (l : term list) : Bigint.t = match l with [] -> 0Z | t :: later -> Bigint.add (Bigint.of_int t.weight) (weights later)

let rec (opens @ total) (x : input) (l : term list) (t : term) (r : int) (c : int) (is : {u : unit | has t l}) : {u : unit | not (same (status x t.what r c) Open) || some_open x l r c} =
  ghost_ (let _ : {u : unit | has t l} = is in
  has_def t l; some_open_def x l r c;
  match l with [] -> () | _ :: later -> if has t later then opens x later t r c () else ())

let rec (weighted_filled @ total) (x : table_input) (y : {y : table_input | alike x y}) (f : figure) (maps : int) (most : int) (l : {l : term list | terms_ok maps most l}) (k : int)
    (among : ((t : {t : term | has t l}) -> {u : unit | has t f.terms}) @ total)
    (more : ((m : int) -> (r : {r : int | 0 <= r && r < x.rows}) -> (c : {c : int | 0 <= c && c < x.cols}) -> {t : unit | known_class x m r c = -1_000_000 || known_class y m r c = known_class x m r c}) @ total) :
    {t : unit | Bigint.( <= ) (weighted x l None k) (weighted y l None k)
      && Bigint.( <= ) (weighted y l None k) (Bigint.add (weighted x l None k) (Bigint.mul (weights l) (total x (Unknown f) k)))} =
  weighted_def x l None k; weighted_def y l None k; weights_def l; terms_ok_def maps most l;
  match l with
  | [] -> ()
  | t :: later ->
    let s = t.what in let q = Taken s in let u = Unknown f in
    alike_def x y; alike_def y x; within_def t None; has_def t l; among t;
    covered x y q q u k (fun r c ->
      settled x y s r c (fun m -> more m r c); counts_def y q r c; counts_def x q r c; counts_def x u r c; ghost_ (opens x f.terms t r c ());
      same_def (status x s r c) Yes; same_def (status y s r c) Yes; same_def (status x s r c) Open);
    within_other x y q k (fun r c -> settled x y s r c (fun m -> more m r c); counts_def y q r c; counts_def x q r c; same_def (status x s r c) Yes; same_def (status y s r c) Yes);
    total_range x u k;
    weighted_filled x y f maps (most - 1) later k (fun a -> has_def a l; among a) (fun m r c -> more m r c)

(* The rule: with [y] for [x] a figure is not smaller, and larger by at most [open] for each unit of weight.
   For one term of weight 1 the area lies from [area] to [area] + [open]. *)
let (filled_in @ total) (x : {x : input | accepted x}) (y : {y : input | accepted y && alike x y}) (f : {f : figure | figure_ok (Iarray.length x.maps) f}) (o : column) (p : column)
    (k : {k : int | 1 <= k && k <= x.sheds && is_figure x f o k && is_figure y f p k})
    (more : ((m : int) -> (r : {r : int | 0 <= r && r < x.rows}) -> (c : {c : int | 0 <= c && c < x.cols}) -> {t : unit | known_class x m r c = -1_000_000 || known_class y m r c = known_class x m r c}) @ total) :
    {t : unit | let a = item o.area (k - 1) in let b = item p.area (k - 1) in let opened = item o.opened (k - 1) in
      (a = -1_000_000 && b = -1_000_000 && opened = -1_000_000)
      || (0 <= a && a <= b && Bigint.( <= ) (Bigint.of_int b) (Bigint.add (Bigint.of_int a) (Bigint.mul (weights f.terms) (Bigint.of_int opened)))
          && (match f.terms with [{ weight = 1; _ }] -> b - a <= opened | _ -> true))} =
  let maps = Iarray.length x.maps in
  accepted_def x; accepted_def y; figure_ok_def maps f; is_figure_def x f o k; is_figure_def y f p k; alike_def x y;
  empty x k; empty y k; within_other x y Whole k (fun r c -> counts_def y Whole r c; counts_def x Whole r c);
  covered x y Whole Whole (Taken { word = 2; tests = [] }) k (fun r c -> counts_def x Whole r c);
  let none = { word = 2; tests = [] } in
  Area_sheet.less x (Taken none) Whole k (fun r c -> counts_def x Whole r c);
  total_range x Whole k; total_range y Whole k; total_range x (Unknown f) k;
  weighted_filled x y f maps 20 f.terms k (fun t -> ()) (fun m r c -> more m r c);
  weighted_ends x f.terms None k; pixels_ok_def x; weighted_range x maps 20 f.terms None k x.rows 0; weights_def f.terms;
  match f.terms with [] -> () | _ :: later -> weights_def later

(* {1 One answer}  The rule gives one sheet for an input. *)

let (rounded_once @ total) (a : Bigint.t) (b : {b : Bigint.t | Bigint.( < ) 0Z b}) (p : {p : int | Exact.rounded a b (Bigint.of_int p)}) (q : {q : int | Exact.rounded a b (Bigint.of_int q)}) : {u : unit | p = q} =
  Exact.rounded_def a b (Bigint.of_int p); Exact.rounded_def a b (Bigint.of_int q);
  if p < q then (() : {u : unit | Bigint.( <= ) (Bigint.mul (Bigint.mul 2Z (Bigint.add (Bigint.of_int p) 1Z)) b) (Bigint.mul (Bigint.mul 2Z (Bigint.of_int q)) b)})
  else if q < p then (() : {u : unit | Bigint.( <= ) (Bigint.mul (Bigint.mul 2Z (Bigint.add (Bigint.of_int q) 1Z)) b) (Bigint.mul (Bigint.mul 2Z (Bigint.of_int p)) b)}) else ()

let rec (figures_at @ total) (x : input) (f : figure) (o : column) (n : {n : int | all_figures x f o n}) (k : {k : int | 1 <= k && k <= n}) : {u : unit | is_figure x f o k} =
  all_figures_def x f o n; if n = k then () else figures_at x f o (n - 1) k
[@@decreases let n : int = n in n]

let rec (wholes_at @ total) (x : input) (a : int iarray) (n : {n : int | all_wholes x a n}) (k : {k : int | 1 <= k && k <= n}) : {u : unit | is_whole x a k} =
  all_wholes_def x a n; if n = k then () else wholes_at x a (n - 1) k
[@@decreases let n : int = n in n]

let (same_array @ total) (a : int iarray) (b : {b : int iarray | Iarray.length a = Iarray.length b}) (fact : ((i : {i : int | 0 <= i && i < Iarray.length a}) -> {u : unit | item a i = item b i}) @ total) : {u : unit | a === b} =
  Vox_iarray.extensional a b (fun i ->
    Vox_iarray.at_outside a i; Vox_iarray.at_outside b i; item_def a i; item_def b i;
    if 0 <= i && i < Iarray.length a then begin fact i; Vox_iarray.at_get a i; Vox_iarray.at_get b i end else ())

let (one_figure @ total) (x : table_input) (f : figure) (o : column) (p : column) (k : {k : int | 1 <= k && is_figure x f o k && is_figure x f p k}) :
    {u : unit | item o.area (k - 1) = item p.area (k - 1) && item o.opened (k - 1) = item p.opened (k - 1) && item o.under (k - 1) = item p.under (k - 1) && item o.share (k - 1) = item p.share (k - 1)} =
  is_figure_def x f o k; is_figure_def x f p k;
  match f.below with
  | None -> ()
  | Some b ->
    total_range x (Taken b) k;
    if total x Number k = 0Z || total x (Taken b) k = 0Z then ()
    else rounded_once (Bigint.mul 1_000_000Z (weighted x f.terms f.below k)) (total x (Taken b) k) (item o.share (k - 1)) (item p.share (k - 1))

let (one_column @ total) (x : table_input) (f : figure) (o : {o : column | is_column x f o}) (p : {p : column | is_column x f p}) : {u : unit | o === p} =
  is_column_def x f o; is_column_def x f p;
  let (each @ total) (i : {i : int | 0 <= i && i < x.sheds}) :
      {u : unit | item o.area i = item p.area i && item o.opened i = item p.opened i && item o.under i = item p.under i && item o.share i = item p.share i} =
    let k = i + 1 in figures_at x f o x.sheds k; figures_at x f p x.sheds k; one_figure x f o p k in
  same_array o.area p.area (fun i -> each i); same_array o.opened p.opened (fun i -> each i); same_array o.under p.under (fun i -> each i); same_array o.share p.share (fun i -> each i)

let rec (one_list @ total) (x : table_input) (l : figure list) (o : {o : column list | are_columns x l o}) (p : {p : column list | are_columns x l p}) : {u : unit | o === p} =
  are_columns_def x l o; are_columns_def x l p;
  match l, o, p with f :: l, a :: o, b :: p -> one_column x f a b; one_list x l o p | _ -> ()

let (one_sheet @ total) (x : table_input) (s : {s : sheet | is_sheet x s}) (t : {t : sheet | is_sheet x t}) : {u : unit | s === t} =
  is_sheet_def x s; is_sheet_def x t; one_list x x.figures s.columns t.columns;
  same_array s.whole t.whole (fun i -> let k = i + 1 in wholes_at x s.whole x.sheds k; wholes_at x t.whole x.sheds k; is_whole_def x s.whole k; is_whole_def x t.whole k)

(* {1 The same sums give the same sheet} *)

let[@def] same_table (x : input @ immutable total) (y : input @ immutable total) : bool @ ghost = ghost_ (x.sheds = y.sheds && x.figures === y.figures)

let rec (weighted_same @ total) (x : input) (y : input) (l : term list) (below : selection option) (k : int) (sums : ((q : what) -> {u : unit | total x q k = total y q k}) @ total) :
    {u : unit | weighted x l below k = weighted y l below k} =
  weighted_def x l below k; weighted_def y l below k; match l with [] -> () | t :: later -> sums (within t below); weighted_same x y later below k (fun q -> sums q)

let rec (figures_same @ total) (x : input) (y : input) (f : figure) (o : column) (n : int) (sums : ((k : {k : int | 1 <= k}) -> (q : what) -> {u : unit | total x q k = total y q k}) @ total) :
    {u : unit | all_figures x f o n = all_figures y f o n} =
  all_figures_def x f o n; all_figures_def y f o n;
  if 0 < n then begin
    is_figure_def x f o n; is_figure_def y f o n; sums n Number; sums n (Unknown f); weighted_same x y f.terms None n (fun q -> sums n q); weighted_same x y f.terms f.below n (fun q -> sums n q);
    (match f.below with None -> () | Some b -> sums n (Taken b)); figures_same x y f o (n - 1) (fun k q -> sums k q)
  end else ()
[@@decreases let n : int = n in if 0 < n then n else 0]

let rec (wholes_same @ total) (x : input) (y : input) (a : int iarray) (n : int) (sums : ((k : {k : int | 1 <= k}) -> (q : what) -> {u : unit | total x q k = total y q k}) @ total) :
    {u : unit | all_wholes x a n = all_wholes y a n} =
  all_wholes_def x a n; all_wholes_def y a n;
  if 0 < n then begin is_whole_def x a n; is_whole_def y a n; sums n Number; sums n Whole; wholes_same x y a (n - 1) (fun k q -> sums k q) end else ()
[@@decreases let n : int = n in if 0 < n then n else 0]

let rec (columns_same @ total) (x : input) (y : {y : input | same_table x y}) (l : figure list) (o : column list) (sums : ((k : {k : int | 1 <= k}) -> (q : what) -> {u : unit | total x q k = total y q k}) @ total) :
    {u : unit | are_columns x l o = are_columns y l o} =
  are_columns_def x l o; are_columns_def y l o; same_table_def x y;
  match l, o with
  | f :: l, a :: o -> is_column_def x f a; is_column_def y f a; figures_same x y f a x.sheds (fun k q -> sums k q); columns_same x y l o (fun k q -> sums k q)
  | _ -> ()

let (sheet_same @ total) (x : table_input) (y : {y : table_input | same_table x y}) (s : {s : sheet | is_sheet x s}) (t : {t : sheet | is_sheet y t})
    (sums : ((k : {k : int | 1 <= k}) -> (q : what) -> {u : unit | total x q k = total y q k}) @ total) : {u : unit | s === t} =
  is_sheet_def x s; is_sheet_def y s; same_table_def x y; wholes_same x y s.whole x.sheds (fun k q -> sums k q); columns_same x y x.figures s.columns (fun k q -> sums k q); one_sheet y s t

(* {1 What a pixel counts for depends on its classes alone} *)

let rec (tests_same @ total) (x : input) (y : input) (l : test list) (w : status) (r : int) (c : int) (q : int) (d : int) (classes : ((m : int) -> {u : unit | known_class x m r c = known_class y m q d}) @ total) :
    {u : unit | some_test x w l r c = some_test y w l q d && every_test x w l r c = every_test y w l q d} =
  some_test_def x w l r c; some_test_def y w l q d; every_test_def x w l r c; every_test_def y w l q d;
  match l with [] -> () | t :: later -> classes t.map; test_status_def x t r c; test_status_def y t q d; tests_same x y later w r c q d (fun m -> classes m)

let (status_same @ total) (x : input) (y : input) (s : selection) (r : int) (c : int) (q : int) (d : int) (classes : ((m : int) -> {u : unit | known_class x m r c = known_class y m q d}) @ total) :
    {u : unit | status x s r c === status y s q d} =
  status_def x s r c; status_def y s q d; tests_same x y s.tests Yes r c q d (fun m -> classes m); tests_same x y s.tests No r c q d (fun m -> classes m)

let (counts_same @ total) (x : input) (y : input) (w : what) (r : int) (c : int) (q : int) (d : int) (classes : ((m : int) -> {u : unit | known_class x m r c = known_class y m q d}) @ total) :
    {u : unit | counts x w r c = counts y w q d} =
  let rec (opened @ total) (l : term list) : {u : unit | some_open x l r c = some_open y l q d} =
    some_open_def x l r c; some_open_def y l q d; match l with [] -> () | t :: later -> status_same x y t.what r c q d (fun m -> classes m); opened later in
  counts_def x w r c; counts_def y w q d;
  match w with
  | Number | Whole -> ()
  | Taken s -> status_same x y s r c q d (fun m -> classes m)
  | Both (s, b) -> status_same x y s r c q d (fun m -> classes m); status_same x y b r c q d (fun m -> classes m)
  | Unknown f -> opened f.terms; (match f.below with None -> () | Some b -> status_same x y b r c q d (fun m -> classes m))

(* {1 The order of the pixels in a row}

   [y] is [x] with the places [i] and [j] of the row [row] exchanged, on all maps and in the ids. Every
   order of a row comes from such exchanges. *)

let[@def] other (row : int) (i : int) (j : int) (r : int) (c : int) = if r = row && c = i then j else if r = row && c = j then i else c

let rec (row_exchanged @ total) (x : table_input) (y : {y : table_input | x.rows = y.rows && x.cols = y.cols && x.ground === y.ground}) (w : what) (k : int) (row : {r : int | 0 <= r && r < x.rows})
    (i : {i : int | 0 <= i && i < x.cols}) (j : {j : int | i < j && j < x.cols}) (n : {n : int | 0 <= n && n <= x.cols})
    (fact : ((c : {c : int | 0 <= c && c < x.cols}) -> {u : unit | amount y w k row c = amount x w k row (other row i j row c)}) @ total) :
    {u : unit | in_row y w k row n = (if i < n && n <= j then Bigint.add (Bigint.sub (in_row x w k row n) (amount x w k row i)) (amount x w k row j) else in_row x w k row n)} =
  in_row_def x w k row n; in_row_def y w k row n;
  if n = 0 then () else begin fact (n - 1); other_def row i j row (n - 1); row_exchanged x y w k row i j (n - 1) (fun c -> fact c) end
[@@decreases let n : int = n in n]

let rec (row_kept @ total) (x : input) (y : input) (w : what) (k : int) (r : int) (n : {n : int | 0 <= n && n <= x.cols})
    (fact : ((c : {c : int | 0 <= c && c < x.cols}) -> {u : unit | amount y w k r c = amount x w k r c}) @ total) : {u : unit | in_row y w k r n = in_row x w k r n} =
  in_row_def x w k r n; in_row_def y w k r n; if n = 0 then () else begin fact (n - 1); row_kept x y w k r (n - 1) (fun c -> fact c) end
[@@decreases let n : int = n in n]

let rec (rows_kept @ total) (x : input) (y : input) (w : what) (k : int) (n : {n : int | 0 <= n && n <= x.rows})
    (fact : ((r : {r : int | 0 <= r && r < x.rows}) -> {u : unit | in_row y w k r y.cols = in_row x w k r x.cols}) @ total) : {u : unit | in_rows y w k n = in_rows x w k n} =
  in_rows_def x w k n; in_rows_def y w k n; if n = 0 then () else begin fact (n - 1); rows_kept x y w k (n - 1) (fun r -> fact r) end
[@@decreases let n : int = n in n]

let (exchanged @ total) (x : table_input) (y : {y : table_input | same_table x y && x.rows = y.rows && x.cols = y.cols && x.ground === y.ground}) (row : {r : int | 0 <= r && r < x.rows})
    (i : {i : int | 0 <= i && i < x.cols}) (j : {j : int | i < j && j < x.cols})
    (ids : ((r : {r : int | 0 <= r && r < x.rows}) -> (c : {c : int | 0 <= c && c < x.cols}) -> {u : unit | cell y.ids r c = cell x.ids r (other row i j r c)}) @ total)
    (classes : ((m : int) -> (r : {r : int | 0 <= r && r < x.rows}) -> (c : {c : int | 0 <= c && c < x.cols}) -> {u : unit | known_class y m r c = known_class x m r (other row i j r c)}) @ total)
    (s : {s : sheet | is_sheet x s}) (t : {t : sheet | is_sheet y t}) : {u : unit | s === t} =
  sheet_same x y s t (fun k w ->
    pixels_ok_def x; total_def x w k; total_def y w k;
    rows_kept x y w k x.rows (fun r ->
      let (one @ total) (c : {c : int | 0 <= c && c < x.cols}) : {u : unit | amount y w k r c = amount x w k r (other row i j r c)} =
        let d = other row i j r c in ids r c; counts_same y x w r c r d (fun m -> classes m r c); amount_def y w k r c; amount_def x w k r d in
      if r = row then row_exchanged x y w k row i j x.cols (fun c -> one c) else row_kept x y w k r x.cols (fun c -> one c; other_def row i j r c)))

(* {1 Pixels of no watershed} *)

(* Their classes have no effect: the same ids and the same classes in the watersheds give the same sheet. *)
let (outside @ total) (x : table_input) (y : {y : table_input | same_table x y && x.rows = y.rows && x.cols = y.cols && x.ground === y.ground && x.ids === y.ids})
    (classes : ((m : int) -> (r : {r : int | 0 <= r && r < x.rows}) -> (c : {c : int | 0 <= c && c < x.cols}) -> {u : unit | cell x.ids r c = 0 || known_class y m r c = known_class x m r c}) @ total)
    (s : {s : sheet | is_sheet x s}) (t : {t : sheet | is_sheet y t}) : {u : unit | s === t} =
  sheet_same x y s t (fun k w ->
    pixels_ok_def x; total_def x w k; total_def y w k;
    rows_kept x y w k x.rows (fun r -> row_kept x y w k r x.cols (fun c ->
      amount_def x w k r c; amount_def y w k r c; if cell x.ids r c = 0 then () else counts_same y x w r c r c (fun m -> classes m r c))))

(* One more pixel with the id 0 at the end of every row changes nothing. *)
let (wider @ total) (x : table_input) (y : {y : table_input | same_table x y && x.rows = y.rows && y.cols = x.cols + 1 && x.ground === y.ground})
    (ids : ((r : {r : int | 0 <= r && r < x.rows}) -> (c : {c : int | 0 <= c && c <= x.cols}) -> {u : unit | cell y.ids r c = (if c = x.cols then 0 else cell x.ids r c)}) @ total)
    (classes : ((m : int) -> (r : {r : int | 0 <= r && r < x.rows}) -> (c : {c : int | 0 <= c && c < x.cols}) -> {u : unit | known_class y m r c = known_class x m r c}) @ total)
    (s : {s : sheet | is_sheet x s}) (t : {t : sheet | is_sheet y t}) : {u : unit | s === t} =
  sheet_same x y s t (fun k w ->
    pixels_ok_def x; total_def x w k; total_def y w k;
    rows_kept x y w k x.rows (fun r ->
      in_row_def y w k r y.cols; ids r x.cols; amount_def y w k r x.cols;
      row_kept x y w k r x.cols (fun c -> amount_def x w k r c; amount_def y w k r c; ids r c; counts_same y x w r c r c (fun m -> classes m r c))))

(* One more row of such pixels neither. *)
let (longer @ total) (x : table_input) (y : {y : table_input | same_table x y && y.rows = x.rows + 1 && x.cols = y.cols})
    (ground : ((r : {r : int | 0 <= r && r < x.rows}) -> {u : unit | item x.ground r = item y.ground r}) @ total)
    (ids : ((r : {r : int | 0 <= r && r <= x.rows}) -> (c : {c : int | 0 <= c && c < x.cols}) -> {u : unit | cell y.ids r c = (if r = x.rows then 0 else cell x.ids r c)}) @ total)
    (classes : ((m : int) -> (r : {r : int | 0 <= r && r < x.rows}) -> (c : {c : int | 0 <= c && c < x.cols}) -> {u : unit | known_class y m r c = known_class x m r c}) @ total)
    (s : {s : sheet | is_sheet x s}) (t : {t : sheet | is_sheet y t}) : {u : unit | s === t} =
  sheet_same x y s t (fun k w ->
    pixels_ok_def x; total_def x w k; total_def y w k; in_rows_def y w k y.rows;
    let rec (nothing @ total) (n : {n : int | 0 <= n && n <= x.cols}) : {u : unit | in_row y w k x.rows n = 0Z} =
      in_row_def y w k x.rows n; if n = 0 then () else begin ids x.rows (n - 1); amount_def y w k x.rows (n - 1); nothing (n - 1) end
    [@@decreases let n : int = n in n] in
    nothing x.cols;
    rows_kept x y w k x.rows (fun r -> ground r;
      row_kept x y w k r x.cols (fun c -> amount_def x w k r c; amount_def y w k r c; ids r c; counts_same y x w r c r c (fun m -> classes m r c))))
