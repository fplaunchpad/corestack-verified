(* Things in a tree by a number, so that those of one number are found without a search of all. A number goes from the top to the left when it is even and to the
   right when it is odd, and on with its half, until 1 is left. *)
type ('a : immutable_data) tree = Tip | Fork of 'a tree * 'a list * 'a tree [@@inductive]

let[@def transparent] is_small (k : int) : bool = 1 <= k && Stdlib.( <= ) k 1_000_000_000_000_000
let[@def transparent] half (k : int) : int = Int.Refined.div k 2
let[@def transparent] is_even (k : int) : bool = Int.Refined.rem k 2 = 0
let[@def] rec get (tree : ('a : immutable_data) tree) (key : int) : 'a list =
  match tree with Tip -> [] | Fork (l, here, r) -> if key <= 1 then here else if is_even key then get l (half key) else get r (half key)
let[@def] rec grow (tree : ('a : immutable_data) tree) (key : int) (x : 'a) : 'a tree =
  match tree with
  | Tip -> if key <= 1 then Fork (Tip, [ x ], Tip) else if is_even key then Fork (grow Tip (half key) x, [], Tip) else Fork (Tip, [], grow Tip (half key) x)
  | Fork (l, here, r) -> if key <= 1 then Fork (l, x :: here, r) else if is_even key then Fork (grow l (half key) x, here, r) else Fork (l, here, grow r (half key) x)
[@@decreases let key : int = key in if key <= 1 then 0 else key]
let rec (grow_told @ total) (tree : ('a : immutable_data) tree) (new_ : {k : int | is_small k}) (x : 'a) (key : {k : int | is_small k}) :
    {u : unit | get (grow tree new_ x) key === (if key = new_ then x :: get tree key else get tree key)} =
  grow_def tree new_ x; get_def tree key; get_def (grow tree new_ x) key; get_def (Tip : 'a tree) (half key);
  let l = (match tree with Tip -> Tip | Fork (l, _, _) -> l) in let r = (match tree with Tip -> Tip | Fork (_, _, r) -> r) in
  if new_ = 1 || key = 1 then () else if is_even new_ && is_even key then grow_told l (half new_) x (half key) else if is_even new_ || is_even key then () else grow_told r (half new_) x (half key)
[@@decreases let new_ : int = new_ in if new_ <= 1 then 0 else new_]

(* The place of a whole number of any size. Two numbers can share one, so what is found there has to be asked for its number. *)
let[@def] slot (v : Bigint.t) : int = match Bigint.to_int_opt (Bigint.modulo v 1_000_000_000_000_000Z) with Some r -> if 0 <= r && r < 1_000_000_000_000_000 then r + 1 else 1 | None -> 1
let (slot_small @ total) (v : Bigint.t) : {u : unit | is_small (slot v)} = slot_def v
