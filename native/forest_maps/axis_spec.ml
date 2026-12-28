(* Which source row or column a new one takes, section 3 of the rule. Definition. *)
open Bigint

(* One direction of the source grid. Pixels of a size in mm, columns of a width in units of 1 / 10^15 of a degree, or rows from a northern
   side with a height in these units. *)
type axis = Metres of int | Columns of int | Rows of int * int

(* A length on the new map is a whole number of parts, of which a mm has [parts]. *)
let[@def] parts (a : axis) : Bigint.t = match a with Metres _ -> 1Z | Columns _ -> Bounds_spec.across_parts () | Rows (_, _) -> Bounds_spec.down_parts ()

(* Bounds of the distance from the northern or western side of the source to that of row or column [n]. For metres it is exact. *)
let[@def] low (a : axis) (n : int) : Bigint.t =
  match a with
  | Metres d -> of_int n * of_int d
  | Columns dx -> Bounds_spec.across_low (of_int dx) (of_int n)
  | Rows (y0, dy) -> Bounds_spec.down_low (of_int y0) (of_int dy) (of_int n)
let[@def] high (a : axis) (n : int) : Bigint.t =
  match a with
  | Metres d -> of_int n * of_int d
  | Columns dx -> Bounds_spec.across_high (of_int dx) (of_int n)
  | Rows (y0, dy) -> Bounds_spec.down_high (of_int y0) (of_int dy) (of_int n)

(* {1 The size of the new map}  A new pixel is 25,000 mm wide and high. *)

let[@def] ceiling (v : Bigint.t) (d : Bigint.t) : Bigint.t = 0Z - (0Z - v) / d
let[@def] at_least_one (v : Bigint.t) : Bigint.t = if v < 1Z then 1Z else v
(* How many new rows or columns [n] source ones need. When the bounds leave two numbers this is the smaller one. There is at least one, as a
   source pixel has a size. *)
let[@def] side (a : axis) (n : int) : Bigint.t = at_least_one (ceiling (low a n) (25_000Z * parts a))
let[@def] side_sure (a : axis) (n : int) : bool = high a n <= side a n * (25_000Z * parts a)

(* {1 The source of a new row or column} *)

(* The centre of new row or column [k]. *)
let[@def] centre (a : axis) (k : int) : Bigint.t = (25_000Z * of_int k + 12_500Z) * parts a

(* [v] is the smallest number that the bounds leave for [k], when the source has [n] rows or columns. It is -1, for none, when the centre may
   lie at or beyond the last side. Else the centre may lie before the far side of [v], and it does not lie before the near side. *)
let[@def] is_source (a : axis) (n : int) (k : int) (v : int) =
  let p = centre a k in
  if Stdlib.( = ) v (-1) then low a n <= p
  else Stdlib.( <= ) 0 v && Stdlib.( < ) v n && p < low a n && high a v <= p && p < high a (Stdlib.( + ) v 1)
(* The same with the axis and the number of source rows or columns in one, for [Fill.every]. *)
type source = { a : axis; n : int }
let[@def] is_from : source @ immutable total -> (int -> int -> bool) @ total stateless = fun x k v -> is_source x.a x.n k v
(* The bounds leave no other number. *)
let[@def] source_sure (a : axis) (n : int) (k : int) (v : int) : bool =
  let p = centre a k in if Stdlib.( = ) v (-1) then high a n <= p else p < low a (Stdlib.( + ) v 1)

(* All of the first [m] new rows or columns are sure. *)
let[@def] rec sources_sure (a : axis) (n : int) (t : int iarray) (m : int) : bool =
  if Stdlib.( < ) 0 m then source_sure a n (Stdlib.( - ) m 1) (Walk_spec.at t (Stdlib.( - ) m 1)) && sources_sure a n t (Stdlib.( - ) m 1) else true
[@@decreases let m : int = m in if Stdlib.( < ) 0 m then m else 0]
