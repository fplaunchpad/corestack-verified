(* Lines in a tree by their keys, so that those of one key are found without a search of all. A key goes from the top to the left when it is even and to
   the right when it is odd, and on with its half, until 1 is left. So the numbers of villages need no limit. *)
open Cell_spec

type tree = Tip | Fork of tree * line list * tree [@@inductive]

(* The keys that a tree has. Lines with others stand in a list. *)
let[@def transparent] is_small (k : int) : bool = 1 <= k && k <= 1_000_000_000_000_000
let[@def transparent] half (k : int) : int = Int.Refined.div k 2
let[@def transparent] is_even (k : int) : bool = Int.Refined.rem k 2 = 0
let[@def] rec get (tree : tree) (key : int) : line list =
  match tree with Tip -> [] | Fork (l, here, r) -> if key <= 1 then here else if is_even key then get l (half key) else get r (half key)
let[@def] rec grow (tree : tree) (key : int) (x : line) : tree =
  match tree with
  | Tip -> if key <= 1 then Fork (Tip, [ x ], Tip) else if is_even key then Fork (grow Tip (half key) x, [], Tip) else Fork (Tip, [], grow Tip (half key) x)
  | Fork (l, here, r) -> if key <= 1 then Fork (l, x :: here, r) else if is_even key then Fork (grow l (half key) x, here, r) else Fork (l, here, grow r (half key) x)
[@@decreases let key : int = key in if key <= 1 then 0 else key]
let rec (grow_told @ total) (tree : tree) (new_ : {k : int | is_small k}) (x : line) (key : {k : int | is_small k}) :
    {u : unit | get (grow tree new_ x) key === (if key = new_ then x :: get tree key else get tree key)} =
  grow_def tree new_ x; get_def tree key; get_def (grow tree new_ x) key; get_def Tip (half key);
  let l = (match tree with Tip -> Tip | Fork (l, _, _) -> l) in let r = (match tree with Tip -> Tip | Fork (_, _, r) -> r) in
  if new_ = 1 || key = 1 then () else if is_even new_ && is_even key then grow_told l (half new_) x (half key) else if is_even new_ || is_even key then () else grow_told r (half new_) x (half key)
[@@decreases let new_ : int = new_ in if new_ <= 1 then 0 else new_]

(* A key as a place in the tree, 0 for one that has none. *)
let[@def] place_of (v : Bigint.t) : int = if Bigint.( <= ) 1Z v && Bigint.( <= ) v 1_000_000_000_000_000Z then (match Bigint.to_int_opt v with Some k -> k | None -> 0) else 0
let (places_tell @ total) (v : Bigint.t) (w : Bigint.t) : {u : unit | place_of v = 0 || (is_small (place_of v) && (place_of v = place_of w) === Bigint.equal v w)} = place_of_def v; place_of_def w

(* {1 The lines of one key} *)

let[@def] rec those (key : Bigint.t) (l : line list) : line list = match l with [] -> [] | x :: rest -> if Bigint.equal (Cell_spec.key x) key then x :: those key rest else those key rest
type index = { small : tree; large : line list }
let[@def] keep (x : line) (i : index) : index = let k = place_of (Cell_spec.key x) in if k = 0 then { small = i.small; large = x :: i.large } else { small = grow i.small k x; large = i.large }
let[@def] rec index (l : line list) : index = match l with [] -> { small = Tip; large = [] } | x :: rest -> keep x (index rest)
let[@def] lines_at (i : index) (key : Bigint.t) : line list = let k = place_of key in if k = 0 then those key i.large else get i.small k
let rec (index_told @ total) (l : line list) (key : Bigint.t) : {u : unit | lines_at (index l) key === those key l} =
  index_def l; those_def key l; lines_at_def (index l) key; let k = place_of key in places_tell key key;
  match l with
  | [] -> get_def Tip k; those_def key []
  | x :: rest ->
    index_told rest key; let i = index rest in keep_def x i; lines_at_def i key; places_tell (Cell_spec.key x) key; places_tell key (Cell_spec.key x); those_def key (x :: i.large);
    let n = place_of (Cell_spec.key x) in if n = 0 || k = 0 then () else grow_told i.small n x k
