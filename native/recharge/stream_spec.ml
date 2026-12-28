(* Section 2, the length of streams in a watershed by order, and its density. Definition. *)
open Bigint
open Fraction_spec
open Region_spec

(* {1 The length of an edge} *)

(* The largest whole number whose square is at most [n]. *)
let[@def] rec root (n : t) : t = if n <= 0Z then 0Z else let r = 2Z * root (n / 4Z) in if (r + 1Z) * (r + 1Z) <= n then r + 1Z else r
[@@decreases if n <= 0Z then 0Z else n]
(* In thousandths of a mm, nearest. Twice the root of [q] is the length in units of 10^-12 thousandths of a mm, doubled. *)
let[@def] length_of (kx : t) (ky : t) (p : point) (q : point) : t =
  let e = (q.x - p.x) * kx in let n = (q.y - p.y) * ky in
  (root (4Z * (e * e + n * n)) + 1_000_000_000_000Z) / 2_000_000_000_000Z

(* {1 The share of an edge that is in the outline}

   The place at [s] of the edge from [p] to [q] is p + s (q - p). The edge is cut wherever it comes to the latitude of a corner of the outline or
   meets the line through an edge of the outline. Between two cuts it is in the outline everywhere or nowhere, so a piece counts when its middle
   is in. stream_laws.ml proves this, and that any other way to cut that has this property gives the same sum. *)

(* From one point to another. *)
let[@def] way (p : point) (q : point) : point = { x = q.x - p.x; y = q.y - p.y }
let[@def] at_share (p : point) (q : point) (s : fraction) : spot =
  let d : t = s.d in let w = way p q in { sx = p.x * d + s.n * w.x; sy = p.y * d + s.n * w.y; size = s.d }

(* The number base + slope s, which is 0 at one [s] or at none, or everywhere. *)
type line = { base : t; slope : t }
let[@def] level (p : point) (q : point) (c : point) : line = { base = p.y - c.y; slope = (way p q).y }
let[@def] side (p : point) (q : point) (e : edge) : line =
  let w = way p q in let v = way e.a e.b in let u = way e.a p in
  { base = u.x * v.y - u.y * v.x; slope = w.x * v.y - w.y * v.x }
let[@def] rec lines_of (p : point) (q : point) (l : edge list) (onto : line list) : line list =
  match l with [] -> onto | e :: rest -> level p q e.a :: level p q e.b :: side p q e :: lines_of p q rest onto

type cut = Nowhere | At of fraction
let[@def] cut_of (l : line) : cut =
  if 0Z < l.slope then At { n = - l.base; d = l.slope } else if l.slope < 0Z then At { n = l.base; d = - l.slope } else Nowhere

let[@def] rec all_lines (p : point) (q : point) (l : edge list list) : line list = match l with [] -> [] | es :: rest -> lines_of p q es (all_lines p q rest)

(* How much of the edge from [from] to [upto] is in, when it is cut by the lines of [ls]. *)
let[@def] rec inside (r : edge list list) (p : point) (q : point) (from : fraction) (upto : fraction) (ls : line list) : fraction =
  match ls with
  | [] -> if in_some r (at_share p q (middle from upto)) then minus upto from else whole 0Z
  | l :: rest ->
    match cut_of l with
    | At c when less from c && less c upto -> plus (inside r p q from c rest) (inside r p q c upto rest)
    | _ -> inside r p q from upto rest
let[@def] share (r : edge list list) (p : point) (q : point) : fraction = inside r p q (whole 0Z) (whole 1Z) (all_lines p q r)

(* {1 Sums} *)

type stream = { order : t; paths : path list }
type wanted = Order of t | Other
let[@def] is_wanted (w : wanted) (k : t) : bool = match w with Order n -> k = n | Other -> k < 1Z || 11Z < k

type ground = { kx : t; ky : t; area : t; times : t }
let[@def] amount_of (g : ground) (r : edge list list) (p : point) (q : point) : fraction = scaled (length_of g.kx g.ky p q) (share r p q)
let[@def] rec path_sum (g : ground) (r : edge list list) (from : point) (p : path) (onto : fraction) : fraction =
  match p with [] -> onto | next :: rest -> plus (amount_of g r from next) (path_sum g r next rest onto)
let[@def] rec paths_sum (g : ground) (r : edge list list) (l : path list) (onto : fraction) : fraction =
  match l with [] -> onto | [] :: rest -> paths_sum g r rest onto | (first :: p) :: rest -> path_sum g r first p (paths_sum g r rest onto)
(* L(k), or L(other), in thousandths of a mm. *)
let[@def] rec sum_of (g : ground) (r : edge list list) (w : wanted) (l : stream list) : fraction =
  match l with [] -> whole 0Z | s :: rest -> if is_wanted w s.order then paths_sum g r s.paths (sum_of g r w rest) else sum_of g r w rest

(* {1 The figures} *)

(* The sums of the orders from [k] to 11. *)
let[@def] rec sums_from (g : ground) (r : edge list list) (l : stream list) (k : t) : fraction list =
  if k <= 11Z then sum_of g r (Order k) l :: sums_from g r l (k + 1Z) else []
[@@decreases if k <= 11Z then 12Z - k else 0Z]
let[@def] rec added (l : fraction list) : fraction = match l with [] -> whole 0Z | a :: rest -> plus a (added rest)
(* Each times 65 - 5 k. *)
let[@def] rec weighed (l : fraction list) (k : t) : fraction list = match l with [] -> [] | a :: rest -> scaled (65Z - 5Z * k) a :: weighed rest (k + 1Z)

let[@def] rec in_mm (l : fraction list) (onto : t list) : t list = match l with [] -> onto | a :: rest -> nearest (over a 1_000Z) :: in_mm rest onto
(* 10^7 [k] times a sum over [d]: a density in millionths of a km per km2. -1 is a density that is missing. *)
let[@def] density (g : ground) (k : t) (d : above) (a : fraction) : t =
  if 0Z < g.area then nearest (over (scaled (10_000_000Z * k) a) (times d g.area)) else -1Z
let[@def] rec densities (g : ground) (l : fraction list) (onto : t list) : t list = match l with [] -> onto | a :: rest -> density g g.times 385Z a :: densities g rest onto

let[@def] stream_figures (g : ground) (r : region) (l : stream list) : t list =
  let r = edges_of r in
  let sums = sums_from g r l 1Z in let other = sum_of g r Other l in let w = weighed sums 1Z in
  in_mm sums (nearest (over other 1_000Z) :: density g 1Z 1Z (added sums) :: densities g w [ density g g.times 385Z (added w) ])

(* {1 Refusals} *)

let[@def] rec size_of_streams (l : stream list) : t = match l with [] -> 0Z | s :: rest -> 1Z + size_of_part s.paths + size_of_streams rest
let[@def] rec streams_right (l : stream list) : bool = match l with [] -> true | s :: rest -> part_right s.paths && streams_right rest
let[@def] rec orders_right (l : stream list) : bool = match l with [] -> true | s :: rest -> -1_000_000Z <= s.order && s.order <= 1_000_000Z && orders_right rest
let[@def] stream_refusal (g : ground) (r : region) (l : stream list) : t =
  if g.kx < 1Z || 120_000_000Z < g.kx || g.ky < 1Z || 120_000_000Z < g.ky then 22Z
  else if g.area < 0Z || 100_000_000_000_000_000Z < g.area then 23Z
  else if not (region_right r && streams_right l) then 24Z
  else if g.times <> 1Z && g.times <> 100Z then 25Z
  else if not (orders_right l) then 26Z
  else 0Z
