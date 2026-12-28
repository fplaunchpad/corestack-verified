(* The figures of any table in the words of [plain.ml]. *)
open Values
open Borrow_iarray
open Area_spec
open Area_facts
open Area_kernel
open Plain
open Area_words

let rec (instead_is @ total) (l : int list) (m : {m : int | 0 <= m}) : {u : unit | instead l m = place l m} =
  instead_def l m; place_def l m; match l with [] -> () | _ :: later -> if m = 0 then () else instead_is later (m - 1)

let (reply_is @ total) (x : table_input) (t : {t : test | 0 <= t.map && t.map < Iarray.length x.maps}) (r : {r : int | 0 <= r && r < x.rows}) (c : {c : int | 0 <= c && c < x.cols}) :
    {u : unit | reply x t r c = (match test_status x t r c with Open -> -1 | No -> 0 | Yes -> 1)} =
  let v = known_class x t.map r c in
  class_is x t.map r c; instead_is x.fill t.map; reply_def x t r c; test_status_def x t r c; missed_is v t.ranges; gap_def v

let rec (tallies @ total) (x : table_input) (most : int) (l : {l : test list | tests_ok (Iarray.length x.maps) most l}) (r : {r : int | 0 <= r && r < x.rows}) (c : {c : int | 0 <= c && c < x.cols}) :
    {u : unit | Bigint.( <= ) 0Z (tally x 1 l r c) && Bigint.( <= ) 0Z (tally x 0 l r c) && Bigint.( <= ) 0Z (tally x (-1) l r c)
      && Bigint.add (tally x 1 l r c) (Bigint.add (tally x 0 l r c) (tally x (-1) l r c)) = how_many l
      && (tally x 1 l r c = 0Z) = not (some_test x Yes l r c) && (tally x 0 l r c = 0Z) = not (some_test x No l r c)
      && (tally x 1 l r c = how_many l) = every_test x Yes l r c && (tally x 0 l r c = how_many l) = every_test x No l r c} =
  tally_def x 1 l r c; tally_def x 0 l r c; tally_def x (-1) l r c; how_many_def l;
  some_test_def x Yes l r c; some_test_def x No l r c; every_test_def x Yes l r c; every_test_def x No l r c; tests_ok_def (Iarray.length x.maps) most l;
  match l with
  | [] -> ()
  | t :: later -> reply_is x t r c; same_def (test_status x t r c) Yes; same_def (test_status x t r c) No; tallies x (most - 1) later r c

let (taken_is @ total) (x : table_input) (s : {s : selection | selection_ok (Iarray.length x.maps) s}) (r : {r : int | 0 <= r && r < x.rows}) (c : {c : int | 0 <= c && c < x.cols}) :
    {u : unit | taken x s r c = same (status x s r c) Yes && undecided x s r c = same (status x s r c) Open} =
  selection_ok_def (Iarray.length x.maps) s; tallies x 20 s.tests r c; taken_def x s r c; undecided_def x s r c; status_def x s r c; same_def (status x s r c) Yes; same_def (status x s r c) Open;
  Area_pixel.apart x s.tests r c

let rec (owed_is @ total) (x : table_input) (most : int) (l : {l : term list | terms_ok (Iarray.length x.maps) most l}) (below : {b : selection option | match b with None -> true | Some b -> selection_ok (Iarray.length x.maps) b}) (k : int) :
    {u : unit | weighted x l below k = owed x k l below} =
  weighted_def x l below k; owed_def x k l below; terms_ok_def (Iarray.length x.maps) most l;
  match l with
  | [] -> ()
  | t :: later ->
    let s = t.what in
    within_def t below; owed_is x (most - 1) later below k;
    (match below with
     | None -> size_is x (Taken s) (Picked s) k (fun r c -> taken_is x s r c; counts_def x (Taken s) r c; holds_def x (Picked s) r c)
     | Some b -> size_is x (Both (s, b)) (Picked_twice (s, b)) k (fun r c -> taken_is x s r c; taken_is x b r c; counts_def x (Both (s, b)) r c; holds_def x (Picked_twice (s, b)) r c))

let rec (some_is @ total) (x : table_input) (most : int) (l : {l : term list | terms_ok (Iarray.length x.maps) most l}) (r : {r : int | 0 <= r && r < x.rows}) (c : {c : int | 0 <= c && c < x.cols}) :
    {u : unit | some_undecided x l r c = some_open x l r c} =
  some_undecided_def x l r c; some_open_def x l r c; terms_ok_def (Iarray.length x.maps) most l;
  match l with [] -> () | t :: later -> taken_is x t.what r c; some_is x (most - 1) later r c

let (place_is @ total) (a : int iarray) (k : {k : int | 1 <= k && k <= Iarray.length a}) : {u : unit | at a k = item a (k - 1)} =
  at_def a k; item_def a (k - 1); Vox_iarray.at_get a (k - 1)

let (figure_says @ total) (x : table_input) (f : {f : figure | figure_ok (Iarray.length x.maps) f}) (o : {o : column | is_column x f o}) (k : {k : int | 1 <= k && k <= x.sheds}) : {u : unit | rule_tells x k f o} =
  let n = Iarray.length x.maps in
  is_column_def x f o; Laws.figures_at x f o x.sheds k; is_figure_def x f o k; rule_tells_def x k f o; nobody x k; figure_ok_def n f;
  place_is o.area k; place_is o.opened k; place_is o.under k; place_is o.share k; gap_def (at o.area k); gap_def (at o.opened k); gap_def (at o.under k); gap_def (at o.share k);
  owed_is x 20 f.terms None k; owed_is x 20 f.terms f.below k;
  size_is x (Unknown f) (Undecided f) k (fun r c -> some_is x 20 f.terms r c; counts_def x (Unknown f) r c; holds_def x (Undecided f) r c; match f.below with None -> () | Some b -> taken_is x b r c);
  match f.below with
  | None -> ()
  | Some b ->
    size_is x (Taken b) (Picked b) k (fun r c -> taken_is x b r c; counts_def x (Taken b) r c; holds_def x (Picked b) r c);
    if total x Number k = 0Z || total x (Taken b) k = 0Z then () else nearest_is (weighted x f.terms f.below k) (total x (Taken b) k) (at o.share k)

let rec (figures_say @ total) (x : table_input) (most : int) (l : {l : figure list | figures_ok (Iarray.length x.maps) most l}) (o : {o : column list | are_columns x l o}) (k : {k : int | 1 <= k && k <= x.sheds}) : {u : unit | rule_tells_all x k l o} =
  figures_ok_def (Iarray.length x.maps) most l; are_columns_def x l o; rule_tells_all_def x k l o;
  match l, o with f :: l, a :: o -> figure_says x f a k; figures_say x (most - 1) l o k | _ -> ()

let (whole_says @ total) (x : table_input) (s : {s : sheet | is_sheet x s}) (k : {k : int | 1 <= k && k <= x.sheds}) : {u : unit | whole_tells x k s.whole} =
  is_sheet_def x s; Laws.wholes_at x s.whole x.sheds k; is_whole_def x s.whole k; whole_tells_def x k s.whole; nobody x k; place_is s.whole k; gap_def (at s.whole k);
  size_is x Whole Everything k (fun r c -> counts_def x Whole r c; holds_def x Everything r c)
