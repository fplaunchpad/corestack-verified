(* A row of numbers: the file that is stored, or one put together from pieces of it. Definition.

   What a question says about its numbers it says about a row. The questions about series and about rings with their groups are answered by rows
   that are put together here from the numbers of the stored file. *)

type file =
  | Stored of Number_spec.bytes
  (* The numbers of a row from a place on, and how many. *)
  | Cut of file * int * int
  (* One row behind another. *)
  | Joined of file * file
  | Given of int list
[@@inductive]

let[@def] rec long (l : int list) : int = match l with [] -> 0 | _ :: later -> let n = long later in if n < 576_460_752_303_423_487 then 1 + n else n
let[@def] rec nth (l : int list) (k : int) : int = match l with [] -> 0 | v :: later -> if k = 0 then v else nth later (k - 1)
(* A length, and 0 when the number is none: no file has more than 2^59 - 1 numbers, as its bytes are counted by an int. *)
let[@def] bounded (n : int) : int = if 0 <= n && n <= 576_460_752_303_423_487 then n else 0

(* How many numbers a row has. *)
let[@def] rec count (f : file) : int =
  match f with
  | Stored b -> Number_spec.count b
  | Cut (_, _, n) -> bounded n
  | Joined (g, h) -> bounded (count g + count h)
  | Given l -> long l
(* How many bytes. A stored file can have some behind its last number. *)
let[@def] extent (f : file) : int = match f with Stored b -> Iarray.length b | _ -> 8 * count f
(* Number [k], and 0 where there is none. *)
let[@def] rec number (f : file) (k : int) : int =
  if not (0 <= k && k < count f) then 0
  else match f with
    | Stored b -> Number_spec.number b k
    | Cut (g, from, _) -> number g (from + k)
    | Joined (g, h) -> if k < count g then number g k else number h (k - count g)
    | Given l -> nth l k
