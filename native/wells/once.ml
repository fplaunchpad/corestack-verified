(* Whether a number stands twice in an array, for arrays of any length and numbers of any size. *)
open Values

(* {1 Definition} *)

(* [x] is one of the first [n] numbers. *)
let[@def] rec among (a : int iarray) (x : int) (n : int) = 0 < n && (item a (n - 1) = x || among a x (n - 1))
[@@decreases let n : int = n in if 0 < n then n else 0]

(* None of the first [n] numbers is an earlier one again. *)
let[@def] rec once (a : int iarray) (n : int) = n <= 0 || (once a (n - 1) && not (among a (item a (n - 1)) (n - 1)))
[@@decreases let n : int = n in if 0 < n then n else 0]

(* {1 In words}  Two places have two numbers, and when [once] fails, two places have one. *)

let rec (among_at @ total) (a : int iarray) (i : {i : int | 0 <= i}) (n : {n : int | i < n}) : {u : unit | among a (item a i) n} =
  among_def a (item a i) n; if i = n - 1 then () else among_at a i (n - 1)
[@@decreases let n : int = n in let i : int = i in n - i]

let rec (where @ total) (a : int iarray) (x : int) (n : {n : int | among a x n}) : {i : int | 0 <= i && i < n && item a i = x} =
  among_def a x n; if item a (n - 1) = x then n - 1 else where a x (n - 1)
[@@decreases let n : int = n in if 0 < n then n else 0]

let rec (differ @ total) (a : int iarray) (i : {i : int | 0 <= i}) (j : {j : int | i < j}) (n : {n : int | j < n && once a n}) : {u : unit | item a i <> item a j} =
  once_def a n; if j = n - 1 then among_at a i j else differ a i j (n - 1)
[@@decreases let n : int = n in let j : int = j in n - j]

(* Each of the first [n] numbers of [a] is a number of [b]. *)
let[@def] rec within (a : int iarray) (b : int iarray) (n : int) = n <= 0 || (within a b (n - 1) && among b (item a (n - 1)) (Iarray.length b))
[@@decreases let n : int = n in if 0 < n then n else 0]

let rec (within_at @ total) (a : int iarray) (b : int iarray) (i : {i : int | 0 <= i}) (n : {n : int | i < n && within a b n}) :
    {j : int | 0 <= j && j < Iarray.length b && item b j = item a i} =
  within_def a b n; if i = n - 1 then where b (item a i) (Iarray.length b) else within_at a b i (n - 1)
[@@decreases let n : int = n in let i : int = i in n - i]

let rec (not_within @ total) (a : int iarray) (b : int iarray) (n : {n : int | not (within a b n)}) :
    {i : int | 0 <= i && i < n && not (among b (item a i) (Iarray.length b))} =
  within_def a b n; if among b (item a (n - 1)) (Iarray.length b) then not_within a b (n - 1) else n - 1
[@@decreases let n : int = n in if 0 < n then n else 0]

type pair = { early : int; late : int }

let rec (twice @ total) (a : int iarray) (n : {n : int | not (once a n)}) :
    {p : pair | 0 <= p.early && p.early < p.late && p.late < n && item a p.early = item a p.late} =
  once_def a n;
  if among a (item a (n - 1)) (n - 1) then { early = where a (item a (n - 1)) (n - 1); late = n - 1 } else twice a (n - 1)
[@@decreases let n : int = n in if 0 < n then n else 0]

(* {1 Code}  A tree of the binary digits: at each node, whether the number ends there, and the numbers
   whose next digit is 0 or 1. A number below 0 has a tree of its own. *)

type tree = Empty | Node of bool * tree * tree
[@@inductive]

type size = {k : int | 0 <= k}

let[@def] rec inside (t : tree) (k : int) =
  match t with
  | Empty -> false
  | Node (here, even, odd) ->
    if k <= 0 then here else if Int.Refined.rem k 2 = 0 then inside even (Int.Refined.div k 2) else inside odd (Int.Refined.div k 2)

let[@def] rec put (t : tree) (k : int) : tree =
  if k <= 0 then (match t with Empty -> Node (true, Empty, Empty) | Node (_, even, odd) -> Node (true, even, odd))
  else if Int.Refined.rem k 2 = 0 then
    (match t with Empty -> Node (false, put Empty (Int.Refined.div k 2), Empty) | Node (here, even, odd) -> Node (here, put even (Int.Refined.div k 2), odd))
  else
    (match t with Empty -> Node (false, Empty, put Empty (Int.Refined.div k 2)) | Node (here, even, odd) -> Node (here, even, put odd (Int.Refined.div k 2)))
[@@decreases let k : int = k in if 0 < k then k else 0]

let rec (put_says @ total) (t : tree) (k : size) (x : size) : {u : unit | inside (put t k) x = (k = x || inside t x)} =
  let h = Int.Refined.div k 2 in let y = Int.Refined.div x 2 in
  put_def t k; inside_def t x; inside_def Empty x; inside_def (put t k) x; inside_def Empty y;
  if k = 0 || x = 0 then () else
    match t with
    | Empty -> if Int.Refined.rem k 2 = 0 then put_says Empty h y else put_says Empty h y
    | Node (_, even, odd) -> if Int.Refined.rem k 2 = 0 then put_says even h y else put_says odd h y
[@@decreases let k : int = k in k]

type seen = { above : tree; below : tree }

let[@def] nothing = { above = Empty; below = Empty }

(* A number below 0 stands as the number from 0 on that is one less than its size. *)
let[@def] seen (s : seen) (x : int) = if 0 <= x then inside s.above x else inside s.below (-1 - x)

let[@def] add (s : seen) (x : int) = if 0 <= x then { above = put s.above x; below = s.below } else { above = s.above; below = put s.below (-1 - x) }

let (nothing_says @ total) (x : int) : {u : unit | not (seen nothing x)} =
  let _ = nothing_def in seen_def nothing x; inside_def Empty x; inside_def Empty (-1 - x)

let (add_says @ total) (s : seen) (y : int) (x : int) : {u : unit | seen (add s y) x = (y = x || seen s x)} =
  add_def s y; seen_def s x; seen_def (add s y) x;
  if 0 <= y && 0 <= x then put_says s.above y x else if y < 0 && x < 0 then put_says s.below (-1 - y) (-1 - x) else ()

(* When it fails for the first numbers, it fails for more. *)
let rec (fails @ total) (a : int iarray) (n : {n : int | not (once a n)}) (m : {m : int | n <= m}) : {u : unit | not (once a m)} =
  if n = m then () else begin once_def a m; once_def a n; fails a n (m - 1) end
[@@decreases let m : int = m in let n : int = n in m - n]

(* The numbers in [s] are the first [i] of [a]. *)
let rec (from @ total) (a : int iarray) (i : {i : int | 0 <= i && i <= Iarray.length a && once a i}) (s : seen)
    (same : ((x : int) -> {u : unit | seen s x = among a x i}) @ total ghost) : {b : bool | b = once a (Iarray.length a)} =
  if i = Iarray.length a then true
  else begin
    let x = get a i in
    ghost_ (same x; once_def a (i + 1));
    if seen s x then begin ghost_ (fails a (i + 1) (Iarray.length a)); false end
    else begin
      let t = add s x in
      from a (i + 1) t (ghost_ (fun y -> same y; add_says s x y; among_def a y (i + 1)))
    end
  end
[@@decreases let i : int = i in Iarray.length a - i]

(* No number of [a] is there twice. *)
let (is_once @ total) (a : int iarray) : {b : bool | b = once a (Iarray.length a)} =
  ghost_ (once_def a 0);
  from a 0 nothing (ghost_ (fun x -> nothing_says x; among_def a x 0))

let[@def] rec gather (b : int iarray) (n : int) : seen = if 0 < n then add (gather b (n - 1)) (item b (n - 1)) else nothing
[@@decreases let n : int = n in if 0 < n then n else 0]

let rec (gather_says @ total) (b : int iarray) (n : int) (x : int) : {u : unit | seen (gather b n) x = among b x n} =
  gather_def b n; among_def b x n;
  if 0 < n then begin gather_says b (n - 1) x; add_says (gather b (n - 1)) (item b (n - 1)) x end else nothing_says x
[@@decreases let n : int = n in if 0 < n then n else 0]

let rec (all @ total) (a : int iarray) (b : int iarray) (s : {s : seen | s === gather b (Iarray.length b)}) (n : int) : {r : bool | r = within a b n} =
  ghost_ (within_def a b n; gather_says b (Iarray.length b) (item a (n - 1)));
  n <= 0 || (seen s (get a (n - 1)) && all a b s (n - 1))
[@@decreases let n : int = n in if 0 < n then n else 0]

let (is_within @ total) (a : int iarray) (b : int iarray) : {r : bool | r = within a b (Iarray.length a)} = all a b (gather b (Iarray.length b)) (Iarray.length a)
