(* The circles grow, so a distance is in one ring at most. *)
open Ring_spec

let[@def] is_point (c : point) : bool = Bigint.( <= ) 0Z c.inner && Bigint.( < ) 0Z c.step && Bigint.( < ) 0Z c.kx && Bigint.( < ) 0Z c.ky && 0 <= c.rings && c.rings <= 255
let (square_grows @ total) (v : {v : Bigint.t | Bigint.( <= ) 0Z v}) (w : {w : Bigint.t | Bigint.( <= ) v w}) : {u : unit | Bigint.( <= ) 0Z (square v) && Bigint.( <= ) (square v) (square w)} =
  square_def v; square_def w; let _ : {u : unit | Bigint.( <= ) (Bigint.mul v v) (Bigint.mul v w) && Bigint.( <= ) (Bigint.mul v w) (Bigint.mul w w)} = () in ()
let (circle_grows @ total) (c : {c : point | is_point c}) (j : {j : int | 0 <= j}) (k : {k : int | j <= k}) : {u : unit | Bigint.( <= ) 0Z (circle c j) && Bigint.( <= ) (circle c j) (circle c k)} =
  is_point_def c; circle_def c j; circle_def c k; let a = Bigint.mul (Bigint.of_int j) c.step in let b = Bigint.mul (Bigint.of_int k) c.step in
  let _ : {u : unit | Bigint.( <= ) 0Z a && Bigint.( <= ) a b} = () in square_grows (Bigint.mul (Bigint.add c.inner a) 1_000_000_000Z) (Bigint.mul (Bigint.add c.inner b) 1_000_000_000Z)
let (square_zero @ total) (u : unit) : {u : unit | square 0Z = 0Z} = square_def 0Z
let (square_above @ total) (v : {v : Bigint.t | Bigint.( < ) 0Z v}) : {u : unit | Bigint.( < ) 0Z (square v)} = square_def v
(* The inner circle is 0 exactly when [inner] is. *)
let (inner_told @ total) (c : {c : point | is_point c}) : {u : unit | Bigint.equal (circle c 0) 0Z = Bigint.equal c.inner 0Z} =
  is_point_def c; circle_def c 0; let r = Bigint.mul (Bigint.add c.inner (Bigint.mul (Bigint.of_int 0) c.step)) 1_000_000_000Z in
  let _ : {u : unit | r = Bigint.mul c.inner 1_000_000_000Z} = () in if Bigint.equal c.inner 0Z then square_zero () else square_above r
let (one_ring @ total) (c : {c : point | is_point c}) (d : Bigint.t) (j : {j : int | 1 <= j && in_ring c d j}) (k : {k : int | 1 <= k && in_ring c d k}) : {u : unit | j = k} =
  in_ring_def c d j; in_ring_def c d k; inner_told c; circle_grows c 0 (j - 1); circle_grows c 0 (k - 1); if j < k then circle_grows c j (k - 1) else if k < j then circle_grows c k (j - 1) else ()
let rec (ring_is @ total) (c : {c : point | is_point c}) (d : Bigint.t) (k : {k : int | 1 <= k && k <= c.rings && in_ring c d k}) (from : {j : int | 1 <= j && j <= k}) : {u : unit | ring_from c d from = k} =
  ring_from_def c d from; if from = k then () else begin (if in_ring c d from then one_ring c d from k else ()); is_point_def c; ring_is c d k (from + 1) end
[@@decreases let k : int = k in let from : int = from in k - from]
(* Beyond the last circle, or within the inner one, there is no ring. *)
let rec (no_ring @ total) (c : {c : point | is_point c}) (d : {d : Bigint.t | Bigint.( < ) (circle c c.rings) d || (Bigint.( <= ) d (circle c 0) && not (Bigint.equal c.inner 0Z && Bigint.equal d 0Z))}) (from : {j : int | 1 <= j}) : {u : unit | ring_from c d from = 0} =
  ring_from_def c d from; is_point_def c;
  if from <= c.rings then begin in_ring_def c d from; circle_grows c 0 (from - 1); circle_grows c from c.rings; inner_told c; circle_grows c 0 from; circle_grows c 0 c.rings; no_ring c d (from + 1) end else ()
[@@decreases let n : int = 256 in let from : int = from in if from < n then n - from else 0]
