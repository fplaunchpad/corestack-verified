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

(* A key as a place in the tree, 0 for one below 1. Two keys above 1,000,000,000,000,000 can have one place, and so can one above it and one below. *)
let[@def] place_of (v : Bigint.t) : int =
  if Bigint.( < ) v 1Z then 0
  else match Bigint.to_int_opt (if Bigint.( <= ) v 1_000_000_000_000_000Z then v else Bigint.( + ) (Bigint.modulo v 1_000_000_000_000_000Z) 1Z) with Some k -> k | None -> 0
let (places @ total) (v : Bigint.t) : {u : unit | place_of v = 0 || is_small (place_of v)} = place_of_def v

(* {1 The lines of one key} *)

let[@def] rec those (key : Bigint.t) (l : line list) : line list = match l with [] -> [] | x :: rest -> if Bigint.equal x.key key then x :: those key rest else those key rest
type index = { small : tree; low : line list }
let[@def] keep (x : line) (i : index) : index = let k = place_of x.key in if k = 0 then { small = i.small; low = x :: i.low } else { small = grow i.small k x; low = i.low }
let[@def] rec index (l : line list) : index = match l with [] -> { small = Tip; low = [] } | x :: rest -> keep x (index rest)
let[@def] lines_at (i : index) (key : Bigint.t) : line list = let k = place_of key in those key (if k = 0 then i.low else get i.small k)
let (keep_told @ total) (x : line) (i : index) (key : Bigint.t) : {u : unit | lines_at (keep x i) key === (if Bigint.equal x.key key then x :: lines_at i key else lines_at i key)} =
  let n = place_of x.key in let k = place_of key in keep_def x i; lines_at_def i key; lines_at_def (keep x i) key; places x.key; places key;
  those_def key (x :: i.low); those_def key (x :: get i.small k); if n = 0 || k = 0 then () else grow_told i.small n x k
let rec (index_told @ total) (l : line list) (key : Bigint.t) : {u : unit | lines_at (index l) key === those key l} =
  index_def l; those_def key l; match l with [] -> lines_at_def (index l) key; get_def Tip (place_of key); those_def key [] | x :: rest -> index_told rest key; keep_told x (index rest) key
(* The key has a line. The search ends with the first. *)
let[@def] rec some_key (key : Bigint.t) (l : line list) : bool = match l with [] -> false | x :: rest -> Bigint.equal x.key key || some_key key rest
let rec (some_told @ total) (key : Bigint.t) (l : line list) : {u : unit | some_key key l === (match those key l with [] -> false | _ -> true)} =
  some_key_def key l; those_def key l; match l with [] -> () | _ :: rest -> some_told key rest
let[@def] member (i : index) (key : Bigint.t) : bool = let k = place_of key in some_key key (if k = 0 then i.low else get i.small k)
let (member_is @ total) (i : index) (key : Bigint.t) : {u : unit | member i key === (match lines_at i key with [] -> false | _ -> true)} =
  member_def i key; lines_at_def i key; let k = place_of key in some_told key (if k = 0 then i.low else get i.small k)
