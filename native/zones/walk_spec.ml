(* Walks over the wet pixels of a map. Definition.

   The pixels of a map with [w] columns are numbered from 0 on, the northern row first and in a row from west to east.
   A map [m] has a number for each pixel, and a pixel is wet when its number is not below 0. *)

(* The number at place [i], and -1 outside the array. *)
let[@def] at (a : int iarray) (i : int) =
  if 0 <= i && i < Iarray.length a then
    let j : {i : int | 0 <= i && i < Iarray.length a} = i in let v : int = Iarray.Refined.get a j in v
  else -1

let[@def] wet (m : int iarray) (i : int) = 0 <= at m i

let[@def] row (w : int) (i : int) = if 0 < w then (let d : {d : int | d <> 0} = w in Int.Refined.div i d) else 0
let[@def] col (w : int) (i : int) = if 0 < w then (let d : {d : int | d <> 0} = w in Int.Refined.rem i d) else 0

(* [Side]: the neighbours share a side. [Corner]: a side or a corner. *)
type join = Side | Corner

let[@def] near (j : join) (w : int) (a : int) (b : int) =
  let down = row w a - row w b in let right = col w a - col w b in
  -1 <= down && down <= 1 && -1 <= right && right <= 1
  && (match j with Corner -> down <> 0 || right <> 0 | Side -> (down = 0 && right <> 0) || (down <> 0 && right = 0))

(* One can walk from [a] over the pixels of the list to [b]. All are wet, and each is a neighbour of the one before. *)
let[@def] rec is_walk (m : int iarray) (j : join) (w : int) (a : int) (over : int list) (b : int) =
  match over with
  | [] -> a = b && wet m a
  | c :: rest -> wet m a && near j w a c && is_walk m j w c rest b

(* The same without the list: in at most [k] steps. [walk_of] and [reach_of] in forest.ml go from one to the other. *)
let[@def] rec reach (m : int iarray) (j : join) (w : int) (k : Bigint.t) (a : int) (b : int) =
  wet m a && (a = b || (Bigint.( < ) 0Z k && (
    let l = Bigint.sub k 1Z in
    (near j w a (a - w - 1) && reach m j w l (a - w - 1) b) || (near j w a (a - w) && reach m j w l (a - w) b)
    || (near j w a (a - w + 1) && reach m j w l (a - w + 1) b) || (near j w a (a - 1) && reach m j w l (a - 1) b)
    || (near j w a (a + 1) && reach m j w l (a + 1) b) || (near j w a (a + w - 1) && reach m j w l (a + w - 1) b)
    || (near j w a (a + w) && reach m j w l (a + w) b) || (near j w a (a + w + 1) && reach m j w l (a + w + 1) b))))
[@@decreases if Bigint.( < ) k 0Z then 0Z else k]
