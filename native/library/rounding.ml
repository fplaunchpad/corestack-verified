(* Quotients of whole numbers with a stated rounding. *)

(* {1 Specification} *)

(* [Down] takes the next whole number that is not larger. [Nearest] takes the nearest one,
   and of two that are equally near the larger. So -7/2 gives -4 and -3, and 7/2 gives
   3 and 4. *)
type rounding = Down | Nearest

(* The products are exact, in numbers without a bound. *)
module Exact = struct
  open Bigint
  (* q <= n/d < q + 1 *)
  let[@def] down (n : int) (d : int) (q : int) =
    of_int q * of_int d <= of_int n && of_int n < of_int q * of_int d + of_int d

  (* q - 1/2 <= n/d < q + 1/2 *)
  let[@def] nearest (n : int) (d : int) (q : int) =
    of_int 2 * of_int q * of_int d <= of_int 2 * of_int n + of_int d
    && of_int 2 * of_int n < of_int 2 * of_int q * of_int d + of_int d

  (* low <= n/d <= high *)
  let[@def] between (low : int) (high : int) (n : int) (d : int) =
    of_int low * of_int d <= of_int n && of_int n <= of_int high * of_int d

  (* [n] values up to [x] add up to at most [limit] *)
  let[@def] covers (x : int) (n : int) (limit : int) = of_int x * of_int n <= of_int limit

  (* [n] values from [low] to [high] cannot add up to [x] *)
  let[@def] outside (low : int) (high : int) (n : int) (x : int) =
    of_int x < of_int low * of_int n || of_int high * of_int n < of_int x
end

(* [q] is [n / d], rounded. *)
let[@def] rounds (how : rounding) (n : int) (d : int) (q : int) =
  match how with Down -> Exact.down n d q | Nearest -> Exact.nearest n d q

(* {1 Bounds and laws} *)

type divisor = {d : int | 0 < d && d <= 2_000_000_000_000_000_000}
type positive = {d : int | 0 < d}

(* There is one rounded quotient. *)
let (unique @ total) (how : rounding) (n : int) (d : positive) (q : {q : int | rounds how n d q})
    (p : {p : int | rounds how n d p}) : {u : unit | p = q} =
  rounds_def how n d q; rounds_def how n d p;
  Exact.down_def n d q; Exact.down_def n d p; Exact.nearest_def n d q; Exact.nearest_def n d p;
  if p < q then () else if q < p then () else ()

(* A quotient between two whole numbers stays between them. *)
let (stays @ total) (how : rounding) (low : int) (high : int) (n : int)
    (d : {d : positive | Exact.between low high n d}) (q : {q : int | rounds how n d q}) :
    {u : unit | low <= q && q <= high} =
  rounds_def how n d q; Exact.between_def low high n d;
  Exact.down_def n d q; Exact.nearest_def n d q;
  if q < low then () else if q > high then () else ()

let (grows @ total) (how : rounding) (n : int) (m : {m : int | n <= m}) (d : positive)
    (q : {q : int | rounds how n d q}) (p : {p : int | rounds how m d p}) : {u : unit | q <= p} =
  rounds_def how n d q; rounds_def how m d p;
  Exact.down_def n d q; Exact.down_def m d p; Exact.nearest_def n d q; Exact.nearest_def m d p;
  if p < q then () else ()

(* 7/2 and -7/2: halves go up, also below 0. *)
let (halves @ total) (how : rounding) (q : {q : int | rounds how 7 2 q}) (p : {p : int | rounds how (-7) 2 p}) :
    {u : unit | match how with Down -> q = 3 && p = -4 | Nearest -> q = 4 && p = -3} =
  rounds_def how 7 2 q; rounds_def how (-7) 2 p;
  Exact.down_def 7 2 q; Exact.down_def (-7) 2 p; Exact.nearest_def 7 2 q; Exact.nearest_def (-7) 2 p

(* {1 Code} *)

let (divide @ total) (how : rounding) (n : int) (d : divisor) : {q : int | rounds how n d q} =
  let q = Int.Refined.div n d in
  let r = Int.Refined.rem n d in
  match how with
  | Down ->
    let q = if r < 0 then q - 1 else q in
    ghost_ (rounds_def how n d q; Exact.down_def n d q);
    q
  | Nearest ->
    let q = if r + r >= d then q + 1 else if r + r < -d then q - 1 else q in
    ghost_ (rounds_def how n d q; Exact.nearest_def n d q);
    q
