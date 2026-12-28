(* The sums of native/source/shared_terrain.ml and of grounded/plane_facts.ml before they became those of ../../source/shared_sums.ml,
   beside the shared ones. Text of the old definitions as it was. *)
open Shared_terrain
open Plane
let[@def] weight (at : (place -> int) @ total) (ground : (int -> int) @ total) (g : int) (p : place) =
  if meant g (at p) then ground p.r else 0

let[@def] rec along (at : (place -> int) @ total) (ground : (int -> int) @ total) (g : int) (r : int) (from : int) (n : int) =
  if 0 < n then along at ground g r from (n - 1) + weight at ground g { r; c = from + (n - 1) } else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] rec over (at : (place -> int) @ total) (ground : (int -> int) @ total) (g : int) (row : int) (n : int) (col : int)
    (width : int) =
  if 0 < n then over at ground g row (n - 1) col width + along at ground g (row + (n - 1)) col width else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

(* Every pixel of the grid within 10^12 rows and columns of its corner. An outline that goes further is refused. *)
let[@def] old_everywhere (at : (place -> int) @ total) (ground : (int -> int) @ total)
    (g : int) = over at ground g (-1_000_000_000_000) 2_000_000_000_000 (-1_000_000_000_000) 2_000_000_000_000

let[@def] rec number (at : (place -> int) @ total) (g : int) (r : int) (from : int) (n : int) =
  if 0 < n then number at g r from (n - 1) + (if meant g (at { r; c = from + (n - 1) }) then 1 else 0) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

module Sum = struct
  open Bigint
  let[@def] rec area (at : (place -> int) @ total) (c : corner) (g : int) (row : int) (n : int) (col : int) (width : int) =
    if Stdlib.( < ) 0 n then
      let r = Stdlib.( + ) row (Stdlib.( - ) n 1) in
      area at c g row (Stdlib.( - ) n 1) col width + of_int (number at g r col width) * of_int ((area_in c) r)
    else 0Z
  [@@decreases let n : int = n in if Stdlib.( < ) 0 n then n else 0]
end
