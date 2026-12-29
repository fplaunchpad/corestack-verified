(* A set of whole numbers from 0 up, as a tree of their digits in the number system of base 2, the last digit first. *)
open Refusal_spec

type tree = Leaf | Node of bool * tree * tree [@@inductive]
let[@def] rec look (t : tree) (k : int) : bool =
  match t with Leaf -> false | Node (here, even, odd) -> if k = 0 then here else if Int.Refined.rem k 2 = 0 then look even (Int.Refined.div k 2) else look odd (Int.Refined.div k 2)
let[@def] rec add (t : tree) (k : int) : tree =
  let here = (match t with Leaf -> false | Node (h, _, _) -> h) in let even = (match t with Leaf -> Leaf | Node (_, e, _) -> e) in let odd = (match t with Leaf -> Leaf | Node (_, _, o) -> o) in
  if k <= 0 then Node (true, even, odd) else if Int.Refined.rem k 2 = 0 then Node (here, add even (Int.Refined.div k 2), odd) else Node (here, even, add odd (Int.Refined.div k 2))
[@@decreases let k : int = k in if 0 < k then k else 0]
let rec (added @ total) (t : tree) (k : {k : int | 0 <= k}) (j : {j : int | 0 <= j}) : {u : unit | look (add t k) j = (j = k || look t j)} =
  add_def t k; look_def t j; look_def (add t k) j;
  let even = (match t with Leaf -> Leaf | Node (_, e, _) -> e) in let odd = (match t with Leaf -> Leaf | Node (_, _, o) -> o) in
  look_def Leaf (Int.Refined.div j 2);
  if k = 0 then () else if j = 0 then ()
  else if Int.Refined.rem k 2 = 0 then (if Int.Refined.rem j 2 = 0 then added even (Int.Refined.div k 2) (Int.Refined.div j 2) else ())
  else if Int.Refined.rem j 2 = 0 then () else added odd (Int.Refined.div k 2) (Int.Refined.div j 2)
[@@decreases let k : int = k in k]

(* The tree goes with the list. Numbers below 0 are looked for in the list itself. *)
type seen = { tree : tree; list : int list }
let[@def] rec from_0 (l : int list) : tree = match l with [] -> Leaf | v :: later -> if v < 0 then from_0 later else add (from_0 later) v
let rec (from_0_told @ total) (l : int list) (j : {j : int | 0 <= j}) : {u : unit | look (from_0 l) j = member j l} =
  from_0_def l; member_def j l; look_def Leaf j; match l with [] -> () | v :: later -> from_0_told later j; if v < 0 then () else added (from_0 later) v j
let[@def] is_seen (s : seen) : bool @ ghost = ghost_ (s.tree === from_0 s.list)
let (none @ total) (u : unit) : {s : seen | is_seen s && s.list === []} = let s = { tree = Leaf; list = [] } in ghost_ (is_seen_def s; from_0_def []); s
let (with_ @ total) (s : {s : seen | is_seen s}) (v : int) : {r : seen | is_seen r && r.list === v :: s.list} =
  let l = v :: s.list in let r = { tree = (if v < 0 then s.tree else add s.tree v); list = l } in ghost_ (is_seen_def s; is_seen_def r; from_0_def l); r
let (has @ total) (s : {s : seen | is_seen s}) (v : int) : {r : bool | r = member v s.list} = ghost_ (is_seen_def s); if v < 0 then member v s.list else begin ghost_ (from_0_told s.list v); look s.tree v end
