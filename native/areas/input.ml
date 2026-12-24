(* The only way into [Kernel] for data from files. Each value is checked when
   the program runs, so that a value outside the types stops it. *)
open Zone

let pixel_area (x : int) : pixel_area =
  if 0 <= x && x <= 2_000_000_000 then x else failwith "pixel area out of range"

(* [inside i] says whether pixel [i] is in the zone, and [value i] is its value in
   the raster. *)
let row (n : int) (inside : int -> bool) (value : int -> int) : row =
  let r = (Iarray.init : int -> local_ (int -> code) -> code iarray) n (fun i -> Kernel.code (inside i) (value i)) in
  if Iarray.length r <= 40_000 then r else failwith "row too long"

let rows (n : int) (f : int -> row) : rows =
  let z = (Iarray.init : int -> local_ (int -> Zone.row) -> Zone.row iarray) n f in
  if Iarray.length z <= 40_000 then z else failwith "too many rows"

let areas (n : int) (f : int -> int) : areas =
  (Iarray.init : int -> local_ (int -> pixel_area) -> pixel_area iarray) n
    (fun i -> pixel_area (f i))

let iter (z : rows) (a : areas) (f : int -> int -> unit) : int =
  if Iarray.length a = Iarray.length z then Table.iter z a (fun g t -> f g t)
  else failwith "one area for each row expected"
