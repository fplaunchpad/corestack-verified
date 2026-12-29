(* The groups in a tree of their keys, so that the number of a group is found without going over all. *)
open Bigint
open Cell_spec
open Words_spec
open Rule_spec
open Sort

(* A tree with a key and how many are to its left. *)
type search = Leaf | Knot of search * t * t list * search [@@inductive]
let[@def] rec find (k : t list) (i : t) (tree : search) : t =
  match tree with Leaf -> 0Z | Knot (l, n, x, r) -> let o = order k x in if o = 0Z then i + n else if o < 0Z then find k i l else find k (i + n + 1Z) r
let[@def] rec flat (tree : search) (rest : keys) : keys = match tree with Leaf -> rest | Knot (l, _, x, r) -> flat l (x :: flat r rest)

(* {1 A key in two lists, the one behind the other} *)

let rec (both_size @ total) (a : keys) (b : keys) : {u : unit | tally (both a b) = tally a + tally b} = both_def a b; tally_def a; tally_def (both a b); match a with [] -> () | _ :: r -> both_size r b
let rec (place_both @ total) (k : t list) (i : {i : t | 1Z <= i}) (a : keys) (b : keys) : {u : unit | place_in k i (both a b) = (if has k a then place_in k i a else place_in k (i + tally a) b)} =
  both_def a b; place_in_def k i a; place_in_def k i (both a b); has_def k a; tally_def a; match a with [] -> () | _ :: r -> place_both k (i + 1Z) r b
let rec (no_place @ total) (k : t list) (i : {i : t | 1Z <= i}) (a : keys) : {u : unit | (place_in k i a = 0Z) === not (has k a) && (place_in k i a = 0Z || i <= place_in k i a)} = place_in_def k i a; has_def k a; match a with [] -> () | _ :: r -> no_place k (i + 1Z) r
(* All of the first list are before [x], when [x] is behind it in a rising one; and the two parts rise. *)
let rec (parts @ total) (a : keys) (x : t list) (b : {b : keys | rising (both a (x :: b))}) (k : t list) : {u : unit | rising a && rising (x :: b) && (not (has k a) || before k x)} =
  both_def a (x :: b); has_def k a; rising_def (both a (x :: b)); rising_def a; rising_def [];
  match a with
  | [] -> ()
  | y :: r -> parts r x b k; both_has r (x :: b) x; has_def x (x :: b); one_of x x; least y (both r (x :: b)) x; one_of k y; both_def r (x :: b); (match r with [] -> () | z :: _ -> both_has r (x :: b) z; has_def z r; one_of z z; least y (both r (x :: b)) z)

(* {1 The tree} *)

let rec (both_three @ total) (a : keys) (b : keys) (c : keys) : {u : unit | both (both a b) c === both a (both b c)} = both_def a b; both_def (both a b) c; both_def a (both b c); match a with [] -> () | _ :: r -> both_three r b c
let rec (both_none @ total) (a : keys) : {u : unit | both a [] === a} = both_def a []; match a with [] -> () | _ :: r -> both_none r
let rec (flat_both @ total) (tree : search) (rest : keys) : {u : unit | flat tree rest === both (flat tree []) rest} =
  flat_def tree rest; flat_def tree []; both_def [] rest;
  match tree with Leaf -> () | Knot (l, _, x, r) -> flat_both l (x :: flat r rest); flat_both l (x :: flat r []); flat_both r rest; both_three (flat l []) (x :: flat r []) rest; both_def (x :: flat r []) rest
let[@def] rec is_built (tree : search) : bool = match tree with Leaf -> true | Knot (l, n, _, r) -> n = tally (flat l []) && is_built l && is_built r
let rec (find_told @ total) (k : t list) (i : {i : t | 1Z <= i}) (tree : {s : search | is_built s && rising (flat s [])}) : {u : unit | find k i tree = place_in k i (flat tree [])} =
  find_def k i tree; flat_def tree []; is_built_def tree; place_in_def k i [];
  match tree with
  | Leaf -> ()
  | Knot (l, n, x, r) ->
    let a = flat l [] in let b = flat r [] in flat_both l (x :: b); parts a x b k; place_both k i a (x :: b); let j = i + n in size_up a; no_place k i a; place_in_def k j (x :: b); one_of k x; order_back k x; before_def k x; before_def x k; rising_def (x :: b); rising_def [];
    (match b with [] -> () | _ :: _ -> ()); no_place k (j + 1Z) b; (if has k b then least x b k else ()); find_told k i l; find_told k (j + 1Z) r

(* The first [n] keys as a tree, and those behind them. *)
type built = { tree : search; behind_ : keys }
let[@def transparent] half_of (n : t) : t = n / 2Z
let rec (build @ total) (n : {n : t | 0Z <= n}) (l : {l : keys | n <= tally l}) : {r : built | is_built r.tree && l === flat r.tree r.behind_ && tally (flat r.tree []) = n} =
  if n = 0Z then begin ghost_ (is_built_def Leaf; flat_def Leaf l; flat_def Leaf []; tally_def []); { tree = Leaf; behind_ = l } end
  else begin
    let m = half_of n in let a = build m l in
    ghost_ (flat_both a.tree a.behind_; both_size (flat a.tree []) a.behind_; tally_def a.behind_);
    match a.behind_ with
    | [] -> a
    | x :: more ->
      let b = build (n - m - 1Z) more in let tree = Knot (a.tree, m, x, b.tree) in
      ghost_ (is_built_def tree; flat_def tree b.behind_; flat_def tree []; flat_both a.tree (x :: flat b.tree []); both_size (flat a.tree []) (x :: flat b.tree []); tally_def (x :: flat b.tree []));
      { tree; behind_ = b.behind_ } end
[@@decreases n]
let (tree_of @ total) (l : keys) : {r : search | is_built r && flat r [] === l} =
  ghost_ (size_up l); let r = build (tally l) l in ghost_ (flat_both r.tree r.behind_; both_size (flat r.tree []) r.behind_; tally_def r.behind_; both_none (flat r.tree []); match r.behind_ with [] -> () | _ :: s -> size_up s); r.tree
