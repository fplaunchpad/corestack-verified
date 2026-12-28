(* A table with a key from 1 on for each entry, as a tree. An entry of [k] stands on the way that the binary digits of [k] show.
   It needs no array, so nothing here can stop for want of a place. *)

type entry = int list list option
type tree = Leaf | Node of tree * entry * tree
[@@inductive]

let[@def] rec find (t : tree) (k : int) : entry =
  match t with Leaf -> None | Node (even, v, odd) -> if k <= 1 then v else if Int.Refined.rem k 2 = 0 then find even (Int.Refined.div k 2) else find odd (Int.Refined.div k 2)

let[@def] rec put (t : tree) (k : int) (v : int list list) : tree =
  let even = (match t with Leaf -> Leaf | Node (l, _, _) -> l) in
  let here = (match t with Leaf -> None | Node (_, v, _) -> v) in
  let odd = (match t with Leaf -> Leaf | Node (_, _, l) -> l) in
  if k <= 1 then Node (even, Some v, odd)
  else if Int.Refined.rem k 2 = 0 then Node (put even (Int.Refined.div k 2) v, here, odd)
  else Node (even, here, put odd (Int.Refined.div k 2) v)
[@@decreases let k : int = k in if 1 < k then k else 0]

let rec (find_put @ total) (t : tree) (k : {k : int | 1 <= k}) (v : int list list) (q : {q : int | 1 <= q}) :
    {u : unit | find (put t k v) q === (if q = k then Some v else find t q)} =
  put_def t k v; find_def t q; find_def (put t k v) q; find_def Leaf (Int.Refined.div q 2);
  let even = (match t with Leaf -> Leaf | Node (l, _, _) -> l) in
  let odd = (match t with Leaf -> Leaf | Node (_, _, l) -> l) in
  if k = 1 || q = 1 then () else
  let half = Int.Refined.div k 2 in let half_q = Int.Refined.div q 2 in
  if Int.Refined.rem k 2 = 0 then find_put even half v half_q else find_put odd half v half_q
[@@decreases let k : int = k in k]
