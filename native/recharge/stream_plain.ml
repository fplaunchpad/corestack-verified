(* Section 2 a second time, in real numbers. Of the definition two functions are used, whose meaning stream_laws.ml and share_laws.ml give in words
   of their own: [length_of], the length of an edge (length_is), and [share], how much of it is in the outline (share_says, share_only). *)
open Bigint
open Fraction_spec
open Region_spec
open Stream_spec
module R = Vox_real

let[@def transparent] real (n : t) : R.t @ ghost = ghost_ (R.of_bigint n)
(* Of an order from 1 to 11 the lines of that order, and of 0 the lines of all orders but these. *)
let[@def] belongs (k : t) (order : t) : bool = if k = 0Z then order <= 0Z || 12Z <= order else order = k
let[@def] weight (k : t) : t =
  if k = 1Z then 60Z else if k = 2Z then 55Z else if k = 3Z then 50Z else if k = 4Z then 45Z else if k = 5Z then 40Z else if k = 6Z then 35Z else if k = 7Z then 30Z
  else if k = 8Z then 25Z else if k = 9Z then 20Z else if k = 10Z then 15Z else if k = 11Z then 10Z else 0Z

(* {1 Sums}  In thousandths of a mm. The length of an edge that is inside is its share of the whole length. *)

let[@def] edge_in (g : ground) (r : region) (p : point) (q : point) : R.t @ ghost = ghost_ (
  let s = share (edges_of r) p q in R.mul (R.div (real s.n) (real s.d)) (real (length_of g.kx g.ky p q)))
(* Each corner is joined to the next one, the last to none. *)
let[@def] rec part_in (g : ground) (r : region) (p : path) : R.t @ ghost = ghost_ (match p with [] -> real 0Z | a :: rest -> R.add (part_in g r rest) (match rest with [] -> real 0Z | b :: _ -> edge_in g r a b))
let[@def] rec line_in (g : ground) (r : region) (l : path list) : R.t @ ghost = ghost_ (match l with [] -> real 0Z | p :: rest -> R.add (line_in g r rest) (part_in g r p))
let[@def] rec order_in (g : ground) (r : region) (l : stream list) (k : t) : R.t @ ghost = ghost_ (
  match l with [] -> real 0Z | s :: rest -> if belongs k s.order then R.add (order_in g r rest k) (line_in g r s.paths) else order_in g r rest k)

(* {1 The figures} *)

(* [v] is x / d to the nearest whole number, a half up: x / d is from v - 1/2 up to and without v + 1/2. *)
let[@def] rounded (v : t) (x : R.t) (d : t) : bool @ ghost = ghost_ (R.le (real ((2Z * v - 1Z) * d)) (R.mul (real 2Z) x) && R.lt (R.mul (real 2Z) x) (real ((2Z * v + 1Z) * d)))
(* The density of a length, or that it is missing. *)
let[@def] dense (g : ground) (v : t) (x : R.t) (d : t) : bool @ ghost = ghost_ (if g.area = 0Z then v = -1Z else rounded v (R.mul (real 10_000_000Z) x) (d * g.area))
(* The orders from [k] to 11: their lengths in mm; the length of all of them, each with its weight or without; their densities. *)
let[@def] rec lengths_right (g : ground) (r : region) (l : stream list) (k : t) (a : t list) (rest : t list) : bool @ ghost = ghost_ (
  if k = 12Z then a === rest else match a with [] -> false | v :: more -> k <= 11Z && rounded v (order_in g r l k) 1_000Z && lengths_right g r l (k + 1Z) more rest)
[@@decreases if k <= 11Z then 12Z - k else 0Z]
let[@def] rec whole_in (g : ground) (r : region) (l : stream list) (weighed : bool) (k : t) : R.t @ ghost = ghost_ (
  if 1Z <= k then R.add (whole_in g r l weighed (k - 1Z)) (R.mul (real (if weighed then weight k else 1Z)) (order_in g r l k)) else real 0Z)
[@@decreases if 1Z <= k then k else 0Z]
let[@def] rec densities_right (g : ground) (r : region) (l : stream list) (k : t) (a : t list) (rest : t list) : bool @ ghost = ghost_ (
  if k = 12Z then a === rest
  else match a with [] -> false | v :: more -> k <= 11Z && dense g v (R.mul (real (g.times * weight k)) (order_in g r l k)) 385Z && densities_right g r l (k + 1Z) more rest)
[@@decreases if k <= 11Z then 12Z - k else 0Z]

(* The list behind the first [n]. *)
let[@def] rec behind (n : t) (a : t list) : t list = if n <= 0Z then a else match a with [] -> [] | _ :: more -> behind (n - 1Z) more
[@@decreases if n <= 0Z then 0Z else n]
(* 25 numbers: the eleven lengths, that of the other orders, the plain density, the eleven densities and the weighted one. *)
let[@def] stream_right (g : ground) (r : region) (l : stream list) (a : t list) : bool @ ghost = ghost_ (
  match behind 11Z a with
  | other :: plain :: more ->
    lengths_right g r l 1Z a (other :: plain :: more) && rounded other (order_in g r l 0Z) 1_000Z && dense g plain (whole_in g r l false 11Z) 1Z
    && (match behind 11Z more with
      | [ weighted ] -> densities_right g r l 1Z more [ weighted ] && dense g weighted (R.mul (real g.times) (whole_in g r l true 11Z)) 385Z
      | _ -> false)
  | _ -> false)

(* {1 Why it is refused}  Each reason alone. *)

let[@def] rec stray_line (l : stream list) : bool = match l with [] -> false | s :: rest -> Raster_plain.stray_ring s.paths || stray_line rest
let[@def] rec stray_order (l : stream list) : bool = match l with [] -> false | s :: rest -> Raster_plain.beyond (-1_000_000Z) s.order 1_000_000Z || stray_order rest
let[@def] stream_wrong (g : ground) (r : region) (l : stream list) (why : t) : bool =
  if why = 22Z then Raster_plain.beyond 1Z g.kx 120_000_000Z || Raster_plain.beyond 1Z g.ky 120_000_000Z
  else if why = 23Z then Raster_plain.beyond 0Z g.area 100_000_000_000_000_000Z
  else if why = 24Z then Raster_plain.stray_part r || stray_line l
  else if why = 25Z then not (g.times = 1Z || g.times = 100Z)
  else if why = 26Z then stray_order l
  else false
