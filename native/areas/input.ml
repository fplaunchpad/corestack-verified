(* The only way into [Kernel] for data from files. Each value is checked when
   the program runs, so that a value outside the types stops it. *)
open Zone

let code (x : int) : code =
  if 0 <= x && x <= 15 then x else failwith "unknown class code"

let pixel_area (x : int) : pixel_area =
  if 0 <= x && x <= 2_000_000_000 then x else failwith "pixel area out of range"

let row (n : int) (f : int -> int) : row =
  let r = (Iarray.init : int -> local_ (int -> code) -> code iarray) n (fun i -> code (f i)) in
  if Iarray.length r <= 40_000 then r else failwith "row too long"

let rows (n : int) (f : int -> row) : rows =
  let z = (Iarray.init : int -> local_ (int -> Zone.row) -> Zone.row iarray) n f in
  if Iarray.length z <= 40_000 then z else failwith "too many rows"

let areas (n : int) (f : int -> int) : areas =
  (Iarray.init : int -> local_ (int -> pixel_area) -> pixel_area iarray) n
    (fun i -> pixel_area (f i))

let totals (z : rows) (a : areas) (g : int) (h : int) (k : int) =
  if Iarray.length a = Iarray.length z then Kernel.totals z a g h k
  else begin
    (failwith "one area for each row expected" : unit);
    #{ Kernel.a = 0; b = 0; c = 0 }
  end
