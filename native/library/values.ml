(* Numbers in arrays, and which of them are missing.

   A series is an array of whole numbers. The caller says from where to where the real
   values lie. Any other number, and a place outside the array, is a missing value. *)

(* The type says that [item a] is a total function, so that it can be given to [Best]. *)
let[@def] item : int iarray @ immutable total -> (int -> int) @ total = fun a i ->
  if 0 <= i && i < Iarray.length a then
    let j : {i : int | 0 <= i && i < Iarray.length a} = i in
    let v : int = Iarray.Refined.get a j in
    v
  else 0

type range = { low : int; high : int }

let[@def] present (r : range) (x : int) = r.low <= x && x <= r.high

(* Place [i] exists and holds a real value. *)
let[@def] known (r : range) (a : int iarray) (i : int) =
  0 <= i && i < Iarray.length a && present r (item a i)

(* {1 Laws} *)

let (item_inside @ total) (a : int iarray) (i : {i : int | 0 <= i && i < Iarray.length a}) :
    {u : unit | item a i = Iarray.Refined.get a i} =
  item_def a i

(* A place outside the array reads as 0, and is never a known value. *)
let (item_outside @ total) (r : range) (a : int iarray) (i : {i : int | i < 0 || Iarray.length a <= i}) :
    {u : unit | item a i = 0 && not (known r a i)} =
  item_def a i; known_def r a i

(* Both ends of the range are real values. *)
let (known_inside @ total) (r : range) (a : int iarray) (i : {i : int | 0 <= i && i < Iarray.length a}) :
    {u : unit | known r a i = (r.low <= item a i && item a i <= r.high)} =
  known_def r a i; present_def r (item a i)

(* {1 Code} *)

let[@inline] (get @ total) (a : int iarray) (i : int) : {v : int | v = item a i} =
  ghost_ (item_def a i);
  if 0 <= i && i < Iarray.length a then Iarray.Refined.get a i else 0

let[@inline] (is_present @ total) (r : range) (x : int) : {b : bool | b = present r x} =
  ghost_ (present_def r x);
  r.low <= x && x <= r.high

let[@inline] (is_known @ total) (r : range) (a : int iarray) (i : int) : {b : bool | b = known r a i} =
  ghost_ (known_def r a i);
  0 <= i && i < Iarray.length a && is_present r (get a i)
