(* The definition of [native/landforms] for the places of a grid without ends: [at] has a number for each place in place of a
   map. Rings, rounding, scale and classes are those of [Landforms_spec]. *)
open Shared_terrain
module L = Landforms_spec

(* {1 Rings} *)

let[@def] term_at (q : L.count) (at : (place -> int) @ total) (p : place) =
  let h : int = at p in
  if L.is_height h then (match q with L.Cells -> 1 | L.Heights -> h) else 0

(* Over the columns from [-outer] to [n], in the row [dy] below that of [p]. *)
let[@def] rec row_at (q : L.count) (at : (place -> int) @ total) (k : L.ring) (p : place) (dy : int) (n : int) =
  if -k.outer <= n then
    row_at q at k p dy (n - 1) + (if L.on_ring k dy n then term_at q at { r = p.r + dy; c = p.c + n } else 0)
  else 0
[@@decreases let n : int = n in if -k.outer <= n then Bigint.add (Bigint.add (Bigint.of_int n)
    (Bigint.of_int k.outer)) 1Z else 0Z]

let[@def] rec rows_at (q : L.count) (at : (place -> int) @ total) (k : L.ring) (p : place) (m : int) =
  if -k.outer <= m then rows_at q at k p (m - 1) + row_at q at k p m k.outer else 0
[@@decreases let m : int = m in if -k.outer <= m then Bigint.add (Bigint.add (Bigint.of_int m)
    (Bigint.of_int k.outer)) 1Z else 0Z]

let[@def] ring_at (q : L.count) (at : (place -> int) @ total) (k : L.ring) (p : place) = rows_at q at k p k.outer

(* The height [h] less the mean [sum / cells], from centimetres to the nearest micrometre, a half going up. *)
module Nearest = struct
  open Bigint
  let[@def] nearest (h : int) (cells : {n : int | Stdlib.( < ) 0 n}) (sum : int) : int =
    match to_int_opt ((20_000Z * (of_int cells * of_int h - of_int sum) + of_int cells) / (2Z * of_int cells)) with
    | Some t -> t | None -> L.none ()
end

(* The position of a place. None without a height, or without any on the ring. *)
let[@def] position_at (at : (place -> int) @ total) (k : L.ring) (p : place) : int =
  let n : int = ring_at L.Cells at k p in
  if L.is_height (at p) && 0 < n then Nearest.nearest (at p) n (ring_at L.Heights at k p) else L.none ()

(* {1 Mean and deviation}  Over all places of the plane that have a number, twice as far as [Shared_terrain.everywhere]. *)

let[@def] power_at (e : int) (at : (place -> int) @ total) (p : place) =
  if at p = L.none () then 0Z else L.power e (at p)

let[@def] rec power_row (e : int) (at : (place -> int) @ total) (r : int) (from : int) (n : int) =
  if 0 < n then Bigint.add (power_row e at r from (n - 1)) (power_at e at { r; c = from + (n - 1) }) else 0Z
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] rec power_rows (e : int) (at : (place -> int) @ total) (row : int) (n : int) (col : int) (width : int) =
  if 0 < n then Bigint.add (power_rows e at row (n - 1) col width) (power_row e at (row + (n - 1)) col width) else 0Z
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] all_powers (e : int) (at : (place -> int) @ total) =
  power_rows e at (-2_000_000_000_000) 4_000_000_000_000 (-2_000_000_000_000) 4_000_000_000_000

(* The number of values, their sum and the sum of their squares. *)
let[@def] sums_at (at : (place -> int) @ total) (s : L.sums) =
  Bigint.equal s.n (all_powers 0 at) && Bigint.equal s.sum (all_powers 1 at) && Bigint.equal s.squares (all_powers 2 at)

(* {1 Slope}  From the four neighbours, with the width and the height of a pixel in millimetres for each row. *)
let[@def] slope_level (at : (place -> int) @ total) (east : ground) (south : ground) (p : place) : int =
  let e : int = at { r = p.r; c = p.c + 1 } in let w : int = at { r = p.r; c = p.c - 1 } in
  let d : int = at { r = p.r + 1; c = p.c } in let u : int = at { r = p.r - 1; c = p.c } in
  if L.is_height e && L.is_height w && L.is_height d && L.is_height u then
    L.level (L.Exact.rise (e - w) (d - u) ((ground_at east) p.r) ((ground_at south) p.r))
      (L.Exact.ground ((ground_at east) p.r) ((ground_at south) p.r))
  else L.none ()

(* {1 The lines of one grid that the lines of another one are over}  [at] has the number of the line below, one more, or 0. *)

(* The first of [low] and the lines below the [n] lines from [from] on, and the last of [high] and these. *)
let[@def] rec lowest (at : (int -> int) @ total) (from : int) (n : int) (low : int) : int =
  if 0 < n then
    let k : int = lowest at from (n - 1) low in let v : int = at (from + (n - 1)) in if 1 <= v && v - 1 < k then v - 1 else k
  else low
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] rec highest (at : (int -> int) @ total) (from : int) (n : int) (high : int) : int =
  if 0 < n then
    let k : int = highest at from (n - 1) high in let v : int = at (from + (n - 1)) in if 1 <= v && k < v - 1 then v - 1 else k
  else high
[@@decreases let n : int = n in if 0 < n then n else 0]
