(* The lines of a layer in a tree by their keys, so that the lines of one watershed are found without a search of all. The tree has the numbers [lo] to [hi],
   and the middle one at its top. *)
open Cell_spec

type tree = Tip | Fork of tree * line list * tree [@@inductive]

let[@def transparent] is_wide (w : int) : bool = 0 <= w && w <= 100_000
let[@def transparent] middle (lo : int) (hi : int) : int = Int.Refined.div (lo + hi) 2
let[@def transparent] is_range (lo : int) (hi : int) : bool = 1 <= lo && lo <= hi && hi <= 100_000
let[@def] rec get (tree : tree) (lo : int) (hi : int) (key : int) : line list =
  match tree with
  | Tip -> []
  | Fork (l, here, r) -> let c = middle lo hi in if key = c then here else if key < c then get l lo (c - 1) key else get r (c + 1) hi key

let[@def] rec put_at (tree : tree) (lo : int) (hi : int) (key : int) (x : line) : tree =
  if not (is_range lo hi) then tree
  else
    let c = middle lo hi in
    match tree with
    | Tip -> if key = c then Fork (Tip, [ x ], Tip) else if key < c then Fork (put_at Tip lo (c - 1) key x, [], Tip) else Fork (Tip, [], put_at Tip (c + 1) hi key x)
    | Fork (l, here, r) -> if key = c then Fork (l, x :: here, r) else if key < c then Fork (put_at l lo (c - 1) key x, here, r) else Fork (l, here, put_at r (c + 1) hi key x)
[@@decreases let lo : int = lo in let hi : int = hi in if is_range lo hi then hi - lo + 1 else 0]
let rec (put_at_told @ total) (tree : tree) (lo : int) (hi : {hi : int | is_range lo hi}) (new_ : {k : int | lo <= k && k <= hi}) (x : line) (key : int) :
    {u : unit | get (put_at tree lo hi new_ x) lo hi key === (if key = new_ then x :: get tree lo hi key else get tree lo hi key)} =
  let more = put_at tree lo hi new_ x in let c = middle lo hi in
  put_at_def tree lo hi new_ x; get_def tree lo hi key; get_def more lo hi key; get_def Tip lo (c - 1) key; get_def Tip (c + 1) hi key;
  let l = (match tree with Tip -> Tip | Fork (l, _, _) -> l) in let r = (match tree with Tip -> Tip | Fork (_, _, r) -> r) in
  if new_ = c then () else if new_ < c then put_at_told l lo (c - 1) new_ x key else put_at_told r (c + 1) hi new_ x key
[@@decreases let lo : int = lo in let hi : int = hi in if is_range lo hi then hi - lo + 1 else 0]

(* A watershed number as a place in the tree, 0 for one that has none. *)
let[@def] place_of (v : Bigint.t) : int = if Bigint.( <= ) 1Z v && Bigint.( <= ) v 100_000Z then (match Bigint.to_int_opt v with Some k -> k | None -> 0) else 0

(* {1 The lines of one key} *)

let[@def] rec with_key (key : Bigint.t) (l : line list) : line list = match l with [] -> [] | x :: rest -> if Bigint.equal x.key key then x :: with_key key rest else with_key key rest
(* The lines with a key from 1 to [w], those of one key in their order. *)
let[@def] rec grow (w : {w : int | is_wide w}) (l : line list) : tree = match l with [] -> Tip | x :: rest -> let tree = grow w rest in let k = place_of x.key in if 1 <= k && k <= w then put_at tree 1 w k x else tree
let rec (grow_told @ total) (w : {w : int | is_wide w}) (l : line list) (key : {k : Bigint.t | Bigint.( <= ) 1Z k && Bigint.( <= ) k (Bigint.of_int w)}) : {u : unit | get (grow w l) 1 w (place_of key) === with_key key l} =
  let at = place_of key in place_of_def key; grow_def w l; with_key_def key l; get_def Tip 1 w at;
  match l with [] -> () | x :: rest -> grow_told w rest key; let k = place_of x.key in place_of_def x.key; if 1 <= k && k <= w then put_at_told (grow w rest) 1 w k x at else ()
