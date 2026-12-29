(* Section 3 of the rule for one pixel: its distance, its ring and its code. Definition. A missing class or height is [None]. *)
open Pixel_spec

type point = { px : Bigint.t; py : Bigint.t; h : Bigint.t option; kx : Bigint.t; ky : Bigint.t; inner : Bigint.t; step : Bigint.t; rings : int; wanted : int list }
type spot = { x : Bigint.t; y : Bigint.t; class_ : int option; height : Bigint.t option }

let[@def] square (v : Bigint.t) : Bigint.t = Bigint.mul v v
(* Step 1. *)
let[@def] distance (c : point) (p : spot) : Bigint.t = Bigint.add (square (Bigint.mul (Bigint.sub p.x c.px) c.kx)) (square (Bigint.mul (Bigint.sub p.y c.py) c.ky))
(* The distance at which circle [k] is reached. Circle 0 is the inner one. *)
let[@def] circle (c : point) (k : int) : Bigint.t = square (Bigint.mul (Bigint.add c.inner (Bigint.mul (Bigint.of_int k) c.step)) 1_000_000_000Z)
(* Step 2. *)
let[@def] in_ring (c : point) (d : Bigint.t) (k : int) : bool =
  (Bigint.( <= ) d (circle c k) && Bigint.( < ) (circle c (k - 1)) d) || (k = 1 && Bigint.equal c.inner 0Z && Bigint.equal d 0Z)
(* The first ring from [k] on that has this distance, and 0 when there is none. *)
let[@def] rec ring_from (c : point) (d : Bigint.t) (k : int) : int = if 1 <= k && k <= c.rings then (if in_ring c d k then k else ring_from c d (k + 1)) else 0
[@@decreases let k : int = k in let n : int = c.rings in if 1 <= k && k <= n then n - k + 1 else 0]

(* Step 3: the first that holds. *)
let[@def] code (c : point) (p : spot) : field =
  let k = ring_from c (distance c p) 1 in
  if k = 0 then Number 0Z
  else if (match p.class_ with None -> false | Some v -> not (Group_spec.among v c.wanted)) then Number 0Z
  else if (match p.height with None -> false | Some v -> (match c.h with None -> false | Some h -> not (Bigint.( < ) v h))) then Number 0Z
  else if (match p.class_ with None -> true | Some _ -> false) || (match p.height with None -> true | Some _ -> false) || (match c.h with None -> true | Some _ -> false) then Nothing
  else Number (Bigint.of_int k)
