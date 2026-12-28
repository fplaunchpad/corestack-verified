(* Section 2: the definition is right by the second statement, which allows one answer only, and the length of an edge is what the rule says. *)
open Bigint
open Fraction_spec
open Region_spec
open Stream_spec
open Real_laws
module P = Stream_plain

(* {1 The length of an edge} *)

let rec (root_is @ total) (n : {n : t | 0Z <= n}) : {u : unit | let r = root n in 0Z <= r && r * r <= n && n < (r + 1Z) * (r + 1Z)} =
  root_def n; if n <= 0Z then () else begin
    root_is (n / 4Z); let h = root (n / 4Z) in let q = n / 4Z in let r = 2Z * h in
    let _ : {u : unit | 4Z * q <= n && n < 4Z * q + 4Z} = () in
    let _ : {u : unit | r * r = 4Z * (h * h) && (r + 2Z) * (r + 2Z) = 4Z * ((h + 1Z) * (h + 1Z))} = () in
    let _ : {u : unit | r * r <= n && n < (r + 2Z) * (r + 2Z)} = () in () end
[@@decreases if n <= 0Z then 0Z else n]
let (square_grows @ total) (a : {a : t | 0Z <= a}) (b : {b : t | a <= b}) : {u : unit | a * a <= b * b} =
  let _ : {u : unit | b * b - a * a = (b - a) * (b + a)} = () in let _ : {u : unit | 0Z <= (b - a) * (b + a)} = () in ()

(* The square of the length of the whole edge, in units of 10^-24 of the square of a thousandth of a mm. *)
let[@def] square (kx : t) (ky : t) (p : point) (q : point) : t = let e = (q.x - p.x) * kx in let n = (q.y - p.y) * ky in e * e + n * n
(* 2 d - 1 is at most twice the length and 2 d + 1 is above it, both in squares. *)
let[@def] is_length (q : t) (d : t) : bool = 0Z <= d && (d = 0Z || (2Z * d - 1Z) * (2Z * d - 1Z) * 1_000_000_000_000_000_000_000_000Z <= 4Z * q) && 4Z * q < (2Z * d + 1Z) * (2Z * d + 1Z) * 1_000_000_000_000_000_000_000_000Z
let (big_square @ total) (a : t) : {u : unit | let b = a * 1_000_000_000_000Z in b * b = a * a * 1_000_000_000_000_000_000_000_000Z} = ()
let (length_is @ total) (kx : t) (ky : t) (p : point) (q : point) : {u : unit | is_length (square kx ky p q) (length_of kx ky p q)} =
  let s = square kx ky p q in let d = length_of kx ky p q in length_of_def kx ky p q; square_def kx ky p q; is_length_def s d;
  let e = (q.x - p.x) * kx in let n = (q.y - p.y) * ky in let _ : {u : unit | 0Z <= e * e && 0Z <= n * n} = () in
  root_is (4Z * s); let r = root (4Z * s) in
  let _ : {u : unit | 2_000_000_000_000Z * d <= r + 1_000_000_000_000Z && r + 1_000_000_000_000Z < 2_000_000_000_000Z * d + 2_000_000_000_000Z} = () in
  let a = 2Z * d - 1Z in let b = 2Z * d + 1Z in big_square a; big_square b; let u = a * 1_000_000_000_000Z in let v = b * 1_000_000_000_000Z in
  let _ : {u : unit | 0Z <= d} = () in let _ : {x : unit | u <= r && r + 1Z <= v} = () in
  square_grows (r + 1Z) v; if d = 0Z then () else square_grows u r
let (one_length @ total) (q : t) (d : {d : t | is_length q d}) (e : {e : t | is_length q e}) : {u : unit | d = e} =
  is_length_def q d; is_length_def q e;
  let less (d : {d : t | 0Z <= d && is_length q d}) (e : {e : t | d < e && is_length q e}) : {u : unit | false} = is_length_def q d; is_length_def q e; square_grows (2Z * d + 1Z) (2Z * e - 1Z) in
  if d < e then less d e else if e < d then less e d else ()

(* {1 Sums} *)

let (edge_is @ total) (g : ground) (r : region) (p : point) (q : point) : {u : unit | P.edge_in g r p q === value (amount_of g (edges_of r) p q)} @ ghost = ghost_ (
  let e = edges_of r in let s = share e p q in P.edge_in_def g r p q; amount_of_def g e p q; value_def s; scaled_is (length_of g.kx g.ky p q) s)
let rec (path_is @ total) (g : ground) (r : region) (from : point) (p : path) (onto : fraction) : {u : unit | value (path_sum g (edges_of r) from p onto) === R.add (P.part_in g r (from :: p)) (value onto)} @ ghost = ghost_ (
  let e = edges_of r in path_sum_def g e from p onto; P.part_in_def g r (from :: p); P.part_in_def g r [];
  match p with [] -> () | next :: rest -> path_is g r next rest onto; edge_is g r from next; plus_is (amount_of g e from next) (path_sum g e next rest onto))
let rec (paths_are @ total) (g : ground) (r : region) (l : path list) (onto : fraction) : {u : unit | value (paths_sum g (edges_of r) l onto) === R.add (P.line_in g r l) (value onto)} @ ghost = ghost_ (
  let e = edges_of r in paths_sum_def g e l onto; P.line_in_def g r l;
  match l with [] -> () | [] :: rest -> P.part_in_def g r []; paths_are g r rest onto | (first :: p) :: rest -> paths_are g r rest onto; path_is g r first p (paths_sum g e rest onto))
let[@def] wanted_of (k : t) : wanted = if k = 0Z then Other else Order k
let rec (order_is @ total) (g : ground) (r : region) (l : stream list) (k : t) : {u : unit | value (sum_of g (edges_of r) (wanted_of k) l) === P.order_in g r l k} @ ghost = ghost_ (
  let e = edges_of r in let w = wanted_of k in wanted_of_def k; sum_of_def g e w l; P.order_in_def g r l k; whole_is 0Z;
  match l with [] -> () | s :: rest -> is_wanted_def w s.order; P.belongs_def k s.order; order_is g r rest k; paths_are g r s.paths (sum_of g e w rest))

(* {1 The figures} *)

let (rounded_is @ total) (a : fraction) (k : above) : {u : unit | P.rounded (nearest (over a k)) (value a) k} @ ghost = ghost_ (
  let b = over a k in let v = nearest b in let d : t = k in nearest_is b; over_is a k; is_nearest_def v (value b); P.rounded_def v (value a) d;
  let two = R.mul (real 2Z) (value b) in times_is (2Z * v - 1Z) d; times_is (2Z * v + 1Z) d; less_times two (real (2Z * v + 1Z)) (real d); less_times two (real (2Z * v - 1Z)) (real d);
  let _ : {u : unit | R.mul two (real d) === R.mul (real 2Z) (value a)} = () in ())
let (dense_is @ total) (g : {g : ground | 0Z <= g.area}) (k : t) (d : above) (a : fraction) (x : {x : R.t | x === R.mul (real k) (value a)}) : {u : unit | P.dense g (density g k d a) x d} @ ghost = ghost_ (
  density_def g k d a; P.dense_def g (density g k d a) x d;
  if 0Z < g.area then begin let c = 10_000_000Z * k in let e = times d g.area in times_def d g.area; scaled_is c a; rounded_is (scaled c a) e; times_is 10_000_000Z k;
    let _ : {u : unit | R.mul (real 10_000_000Z) x === R.mul (real c) (value a)} = () in () end else ())
let (weights @ total) (k : {k : t | 1Z <= k && k <= 11Z}) : {u : unit | P.weight k = 65Z - 5Z * k} = P.weight_def k

let rec (lengths_are @ total) (g : ground) (r : region) (l : stream list) (k : {k : t | 1Z <= k && k <= 12Z}) (rest : t list) : {u : unit | P.lengths_right g r l k (in_mm (sums_from g (edges_of r) l k) rest) rest} @ ghost = ghost_ (
  let e = edges_of r in let s = sums_from g e l k in sums_from_def g e l k; in_mm_def s rest; P.lengths_right_def g r l k (in_mm s rest) rest;
  if k = 12Z then () else begin wanted_of_def k; order_is g r l k; rounded_is (sum_of g e (Order k) l) 1_000Z; lengths_are g r l (k + 1Z) rest end)
[@@decreases 12Z - k]
let rec (densities_are @ total) (g : {g : ground | 0Z <= g.area}) (r : region) (l : stream list) (k : {k : t | 1Z <= k && k <= 12Z}) (rest : t list) :
    {u : unit | P.densities_right g r l k (densities g (weighed (sums_from g (edges_of r) l k) k) rest) rest} @ ghost = ghost_ (
  let e = edges_of r in let s = sums_from g e l k in sums_from_def g e l k; weighed_def s k; let w = weighed s k in densities_def g w rest; P.densities_right_def g r l k (densities g w rest) rest;
  if k = 12Z then () else begin
    wanted_of_def k; order_is g r l k; weights k; let a = sum_of g e (Order k) l in let c = 65Z - 5Z * k in scaled_is c a; times_is g.times c;
    let x = R.mul (real (g.times * P.weight k)) (P.order_in g r l k) in let _ : {u : unit | x === R.mul (real g.times) (value (scaled c a))} = () in
    dense_is g g.times 385Z (scaled c a) x; densities_are g r l (k + 1Z) rest end)
[@@decreases 12Z - k]
(* The sum from [k] on and the one up to [k] - 1 are all of it. *)
let rec (added_is @ total) (g : ground) (r : region) (l : stream list) (k : {k : t | 1Z <= k && k <= 12Z}) :
    {u : unit | R.add (value (added (sums_from g (edges_of r) l k))) (P.whole_in g r l false (k - 1Z)) === P.whole_in g r l false 11Z
      && R.add (value (added (weighed (sums_from g (edges_of r) l k) k))) (P.whole_in g r l true (k - 1Z)) === P.whole_in g r l true 11Z} @ ghost = ghost_ (
  let e = edges_of r in let s = sums_from g e l k in sums_from_def g e l k; weighed_def s k; added_def s; added_def (weighed s k); whole_is 0Z;
  if k = 12Z then () else begin
    P.whole_in_def g r l false k; P.whole_in_def g r l true k; wanted_of_def k; order_is g r l k; weights k; let a = sum_of g e (Order k) l in let c = 65Z - 5Z * k in scaled_is c a;
    let more = sums_from g e l (k + 1Z) in plus_is a (added more); plus_is (scaled c a) (added (weighed more (k + 1Z))); added_is g r l (k + 1Z) end)
[@@decreases 12Z - k]

(* What is behind [k] numbers of a list. *)
let rec (behind_lengths @ total) (g : ground) (r : region) (l : stream list) (k : {k : t | 1Z <= k && k <= 12Z}) (a : t list) (rest : {b : t list | P.lengths_right g r l k a b}) : {u : unit | P.behind (12Z - k) a === rest} @ ghost = ghost_ (
  P.lengths_right_def g r l k a rest; P.behind_def (12Z - k) a; if k = 12Z then () else match a with [] -> () | _ :: more -> behind_lengths g r l (k + 1Z) more rest)
[@@decreases 12Z - k]
let rec (behind_densities @ total) (g : ground) (r : region) (l : stream list) (k : {k : t | 1Z <= k && k <= 12Z}) (a : t list) (rest : {b : t list | P.densities_right g r l k a b}) : {u : unit | P.behind (12Z - k) a === rest} @ ghost = ghost_ (
  P.densities_right_def g r l k a rest; P.behind_def (12Z - k) a; if k = 12Z then () else match a with [] -> () | _ :: more -> behind_densities g r l (k + 1Z) more rest)
[@@decreases 12Z - k]

let (streams_told @ total) (g : {g : ground | 0Z <= g.area}) (r : region) (l : stream list) : {u : unit | P.stream_right g r l (stream_figures g r l)} @ ghost = ghost_ (
  let e = edges_of r in let sums = sums_from g e l 1Z in let other = sum_of g e Other l in let w = weighed sums 1Z in let a = stream_figures g r l in
  stream_figures_def g r l; P.stream_right_def g r l a;
  let weighted = density g g.times 385Z (added w) in let more = densities g w [ weighted ] in let plain = density g 1Z 1Z (added sums) in let o = nearest (over other 1_000Z) in
  lengths_are g r l 1Z (o :: plain :: more); behind_lengths g r l 1Z a (o :: plain :: more);
  densities_are g r l 1Z [ weighted ]; behind_densities g r l 1Z more [ weighted ];
  wanted_of_def 0Z; order_is g r l 0Z; rounded_is other 1_000Z;
  added_is g r l 1Z; P.whole_in_def g r l false 0Z; P.whole_in_def g r l true 0Z;
  dense_is g 1Z 1Z (added sums) (P.whole_in g r l false 11Z); dense_is g g.times 385Z (added w) (R.mul (real g.times) (P.whole_in g r l true 11Z)))

(* {1 One answer} *)

let (one_rounded @ total) (x : R.t) (d : {d : t | 0Z < d}) (v : {v : t | P.rounded v x d}) (w : {w : t | P.rounded w x d}) : {u : unit | v = w} @ ghost = ghost_ (
  P.rounded_def v x d; P.rounded_def w x d;
  let less (v : t) (w : {w : t | v < w}) : {u : unit | (2Z * v + 1Z) * d <= (2Z * w - 1Z) * d} = let _ : {u : unit | 0Z <= (w - v - 1Z) * d} = () in () in if v < w then less v w else if w < v then less w v else ())
let (one_dense @ total) (g : {g : ground | 0Z <= g.area}) (x : R.t) (d : {d : t | 0Z < d}) (v : {v : t | P.dense g v x d}) (w : {w : t | P.dense g w x d}) : {u : unit | v = w} @ ghost = ghost_ (
  P.dense_def g v x d; P.dense_def g w x d; if g.area = 0Z then () else begin let _ : {u : unit | 0Z < d * g.area} = () in one_rounded (R.mul (real 10_000_000Z) x) (d * g.area) v w end)
let rec (one_lengths @ total) (g : ground) (r : region) (l : stream list) (k : {k : t | 1Z <= k && k <= 12Z}) (rest : t list) (a : {a : t list | P.lengths_right g r l k a rest}) (b : {b : t list | P.lengths_right g r l k b rest}) : {u : unit | a === b} @ ghost = ghost_ (
  P.lengths_right_def g r l k a rest; P.lengths_right_def g r l k b rest; if k = 12Z then () else match a, b with v :: a, w :: b -> one_rounded (P.order_in g r l k) 1_000Z v w; one_lengths g r l (k + 1Z) rest a b | _ -> ())
[@@decreases 12Z - k]
let rec (one_densities @ total) (g : {g : ground | 0Z <= g.area}) (r : region) (l : stream list) (k : {k : t | 1Z <= k && k <= 12Z}) (rest : t list) (a : {a : t list | P.densities_right g r l k a rest}) (b : {b : t list | P.densities_right g r l k b rest}) : {u : unit | a === b} @ ghost = ghost_ (
  P.densities_right_def g r l k a rest; P.densities_right_def g r l k b rest;
  if k = 12Z then () else match a, b with v :: a, w :: b -> one_dense g (R.mul (real (g.times * P.weight k)) (P.order_in g r l k)) 385Z v w; one_densities g r l (k + 1Z) rest a b | _ -> ())
[@@decreases 12Z - k]
let (one_streams @ total) (g : {g : ground | 0Z <= g.area}) (r : region) (l : stream list) (a : {a : t list | P.stream_right g r l a}) (b : {b : t list | P.stream_right g r l b}) : {u : unit | a === b} @ ghost = ghost_ (
  P.stream_right_def g r l a; P.stream_right_def g r l b;
  match P.behind 11Z a, P.behind 11Z b with
  | o :: p :: m, o' :: p' :: m' ->
    (match P.behind 11Z m, P.behind 11Z m' with
     | [ w ], [ w' ] ->
       one_dense g (R.mul (real g.times) (P.whole_in g r l true 11Z)) 385Z w w'; one_densities g r l 1Z [ w ] m m';
       one_rounded (P.order_in g r l 0Z) 1_000Z o o'; one_dense g (P.whole_in g r l false 11Z) 1Z p p'; one_lengths g r l 1Z (o :: p :: m) a b
     | _ -> ())
  | _ -> ())

(* {1 Refusals} *)

let rec (line_stray @ total) (l : stream list) : {u : unit | P.stray_line l === not (streams_right l)} = P.stray_line_def l; streams_right_def l; match l with [] -> () | s :: rest -> Raster_laws.part_stray s.paths; line_stray rest
let rec (order_stray @ total) (l : stream list) : {u : unit | P.stray_order l === not (orders_right l)} =
  P.stray_order_def l; orders_right_def l; match l with [] -> () | s :: rest -> Raster_plain.beyond_def (-1_000_000Z) s.order 1_000_000Z; order_stray rest
let (stream_refused @ total) (g : ground) (r : region) (l : stream list) :
    {u : unit | let why = stream_refusal g r l in
      if why = 0Z then not (P.stream_wrong g r l 22Z) && not (P.stream_wrong g r l 23Z) && not (P.stream_wrong g r l 24Z) && not (P.stream_wrong g r l 25Z) && not (P.stream_wrong g r l 26Z)
      else 22Z <= why && why <= 26Z && P.stream_wrong g r l why && (why = 22Z || not (P.stream_wrong g r l 22Z)) && (why <= 23Z || not (P.stream_wrong g r l 23Z)) && (why <= 24Z || not (P.stream_wrong g r l 24Z)) && (why <= 25Z || not (P.stream_wrong g r l 25Z))} =
  stream_refusal_def g r l; P.stream_wrong_def g r l 22Z; P.stream_wrong_def g r l 23Z; P.stream_wrong_def g r l 24Z; P.stream_wrong_def g r l 25Z; P.stream_wrong_def g r l 26Z;
  Raster_plain.beyond_def 1Z g.kx 120_000_000Z; Raster_plain.beyond_def 1Z g.ky 120_000_000Z; Raster_plain.beyond_def 0Z g.area 100_000_000_000_000_000Z;
  Raster_laws.region_stray r; line_stray l; order_stray l
