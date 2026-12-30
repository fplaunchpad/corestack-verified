(* How often each number stands in a list, as a tree of the digits of the number in the number system of base 2, the last digit first. The numbers are from 0 up. *)

type tree = Leaf | Node of Bigint.t * tree * tree [@@inductive]
let[@def] rec look (t : tree) (k : int) : Bigint.t =
  match t with Leaf -> 0Z | Node (here, even, odd) -> if k = 0 then here else if Int.Refined.rem k 2 = 0 then look even (Int.Refined.div k 2) else look odd (Int.Refined.div k 2)
let[@def] rec add (t : tree) (k : int) : tree =
  let here = (match t with Leaf -> 0Z | Node (h, _, _) -> h) in let even = (match t with Leaf -> Leaf | Node (_, e, _) -> e) in let odd = (match t with Leaf -> Leaf | Node (_, _, o) -> o) in
  if k <= 0 then Node (Bigint.add 1Z here, even, odd) else if Int.Refined.rem k 2 = 0 then Node (here, add even (Int.Refined.div k 2), odd) else Node (here, even, add odd (Int.Refined.div k 2))
[@@decreases let k : int = k in if 0 < k then k else 0]
let rec (added @ total) (t : tree) (k : {k : int | 0 <= k}) (j : {j : int | 0 <= j}) : {u : unit | look (add t k) j = Bigint.add (if j = k then 1Z else 0Z) (look t j)} =
  add_def t k; look_def t j; look_def (add t k) j;
  let even = (match t with Leaf -> Leaf | Node (_, e, _) -> e) in let odd = (match t with Leaf -> Leaf | Node (_, _, o) -> o) in
  look_def Leaf (Int.Refined.div j 2);
  if k = 0 then () else if j = 0 then ()
  else if Int.Refined.rem k 2 = 0 then (if Int.Refined.rem j 2 = 0 then added even (Int.Refined.div k 2) (Int.Refined.div j 2) else ())
  else if Int.Refined.rem j 2 = 0 then () else added odd (Int.Refined.div k 2) (Int.Refined.div j 2)
[@@decreases let k : int = k in k]
