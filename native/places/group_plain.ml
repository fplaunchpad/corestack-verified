(* Section 9 of the rule a second time. [l] are the distances of the classes, the first that of class 1, and [g] is a group. *)
open Form_spec
open Shapes_plain

let[@def] rec distance (k : int) (l : line list) : int option = if k < 1 then None else match l with [] -> None | h :: later -> if 1 < k then distance (k - 1) later else h.number
let[@def] better (near : bool) (d : int) (e : int) : bool = if near then d < e else e < d
let[@def] rec none_better (near : bool) (l : line list) (g : int list) (d : int) : bool = match g with [] -> true | k :: later -> (match distance k l with None -> true | Some e -> not (better near e d)) && none_better near l later d
(* The class [c] has the distance [d], each class before it a worse one or none, and no class behind it a better one. *)
let[@def] rec is_answer (near : bool) (l : line list) (g : int list) (c : int) (d : int) : bool =
  match g with
  | [] -> false
  | k :: later -> let e = distance k l in (k = c && (match e with None -> false | Some e -> e = d) && none_better near l later d) || ((match e with None -> true | Some e -> better near d e) && is_answer near l later c d)
let[@def] rec classes_in (g : int list) : Bigint.t = match g with [] -> 0Z | _ :: later -> Bigint.add (classes_in later) 1Z
let[@def] rec distances_in (l : line list) (g : int list) : Bigint.t = match g with [] -> 0Z | k :: later -> Bigint.add (distances_in l later) (match distance k l with None -> 0Z | Some _ -> 1Z)

let[@def] number_in (c : cell) : int = match c with Shape_spec.M -> 0 | Shape_spec.N v -> (match Bigint.to_int_opt v with Some n -> n | None -> 0)
let[@def] row_says (near : bool) (skip : bool) (l : line list) (g : int list) (r : cell list) : bool =
  let k = distances_in l g in let n = classes_in g in
  match r with
  | [] -> false
  | d :: more ->
    (match more with
     | [] -> false
     | c :: more ->
       (match more with
        | [] -> false
        | a :: more ->
          (match more with
           | [] -> false
           | b :: more ->
             says a k && says b n && (match more with [] -> true | _ -> false)
             && (if Bigint.equal k 0Z || (not skip && Bigint.( < ) k n) then is_missing d && says c 0Z else says d (big (number_in d)) && says c (big (number_in c)) && is_answer near l g (number_in c) (number_in d)))))
let[@def] group_in (h : line) : int list = match h.rows with [] -> [] | r :: _ -> (match r with None -> [] | Some g -> g)
let[@def] rec answers (near : bool) (skip : bool) (l : line list) (m : line list) (a : cell list list) : bool =
  match m with [] -> (match a with [] -> true | _ -> false) | h :: later -> (match a with [] -> false | r :: rest -> row_says near skip l (group_in h) r && answers near skip l later rest)
