(* What the squares of squares.ml are, in points of the plane. A point is a fraction: (x / m, y / m) for whole numbers x, y and m above 0. *)
open Bigint
open Land_spec
open Point_laws
open Parity_laws
open Half_planes
open Squares
open Gap_spec

type up_0 = {s : t | 0Z <= s}
type corner_at = {w : spot | 0Z < w.n}

(* {1 The six lines part an edge from a square exactly when they have no point in common} *)

let[@def transparent] box_of (s : t) (w : spot) : box = { west = w.a; east = w.a + s * w.n; south = w.b; north = w.b + s * w.n }
let (least_times @ total) (n : above_0) (p : t) (q : t) : {o : unit | least (n * p) (n * q) = n * least p q && most (n * p) (n * q) = n * most p q} =
  least_def p q; most_def p q; least_def (n * p) (n * q); most_def (n * p) (n * q); scaled n p q; scaled n q p
(* The cross product without its part that is the same for all points. *)
let[@def] value (e : edge) (n : t) (x : t) (y : t) : t = (e.b.x - e.a.x) * y - (e.b.y - e.a.y) * x + ((e.b.y - e.a.y) * e.a.x - (e.b.x - e.a.x) * e.a.y) * n
(* The parts of the next one, each a product of few numbers. *)
let (moved @ total) (n : t) (d : t) (y : t) (a : t) : {o : unit | (n * d) * (y - n * a) = n * (d * y) - n * ((d * a) * n)} =
  let _ : {o : unit | (n * d) * (y - n * a) = (n * d) * y - (n * d) * (n * a)} = () in let _ : {o : unit | (n * d) * y = n * (d * y)} = () in let _ : {o : unit | (n * d) * (n * a) = n * ((d * a) * n)} = () in ()
let (together @ total) (n : t) (p : t) (q : t) (r : t) (s : t) : {o : unit | (n * p - n * (r * n)) - (n * q - n * (s * n)) = n * (p - q + (s - r) * n)} =
  let _ : {o : unit | (s - r) * n = s * n - r * n} = () in let u = ghost_ (r * n) in let v = ghost_ (s * n) in let _ : {o : unit | n * (p - q + (v - u)) = n * p - n * q + n * v - n * u} = () in ()
(* [g] is the value of an edge, and [h] the cross product of the edge that is n times as large. *)
let (expanded @ total) (n : t) (ax : t) (ay : t) (bx : t) (by : t) (x : t) (y : t) (g : {g : t | g = (bx - ax) * y - (by - ay) * x + ((by - ay) * ax - (bx - ax) * ay) * n})
    (h : {h : t | h = (n * bx - n * ax) * (y - n * ay) - (n * by - n * ay) * (x - n * ax)}) : {o : unit | h = n * g} =
  let dx = bx - ax in let dy = by - ay in
  let _ : {o : unit | n * bx - n * ax = n * dx && n * by - n * ay = n * dy} = () in moved n dx y ay; moved n dy x ax; together n (dx * y) (dy * x) (dx * ay) (dy * ax)
let (signs @ total) (n : above_0) (g : t) (h : {h : t | h = n * g}) : {o : unit | (0Z < g) === (0Z < h) && (0Z <= g) === (0Z <= h)} = product n g
let (left_times @ total) (n : above_0) (e : edge) (x : t) (y : t) :
    {o : unit | (0Z < value e n x y) === (0Z < left (times n e) x y) && (0Z <= value e n x y) === (0Z <= left (times n e) x y)} =
  let g = value e n x y in let h = left (times n e) x y in
  times_def n e; left_def (times n e) x y; value_def e n x y; expanded n e.a.x e.a.y e.b.x e.b.y x y g h; signs n g h
(* The value of the two slanted lines, from the value at the south-west corner. *)
let (less_times @ total) (k : t) (c : t) (u : t) (n : t) : {o : unit | (k * (c - u)) * n = (k * c) * n - k * (u * n)} =
  let _ : {o : unit | k * (c - u) = k * c - k * u} = () in let _ : {o : unit | (k * u) * n = k * (u * n)} = () in let a = ghost_ (k * c) in let b = ghost_ (k * u) in let _ : {o : unit | (a - b) * n = a * n - b * n} = () in ()
let (apart @ total) (p : t) (q : t) (n : t) : {o : unit | (p - q) * n = p * n - q * n} = ()
let (leaning @ total) (dx : t) (dy : t) (ax : t) (ay : t) (a : t) (b : t) (n : t) (u : t) (v : t) (p : {p : t | p = 0Z - dy}) (q : {q : t | q = dx}) (r : {r : t | r = dy * (ax - u) - dx * (ay - v)})
    (g : {g : t | g = dx * b - dy * a + (dy * ax - dx * ay) * n}) : {o : unit | p * a + q * b + r * n = g - dy * (u * n) + dx * (v * n)} =
  less_times dy ax u n; less_times dx ay v n; apart (dy * (ax - u)) (dx * (ay - v)) n; apart (dy * ax) (dx * ay) n;
  let _ : {o : unit | p * a = 0Z - dy * a} = () in ()
(* [u] and [v] are the side or 0. *)
let (left_value @ total) (s : t) (e : edge) (w : spot) (u : t) (v : {v : t | u = (if 0Z < e.b.y - e.a.y then s else 0Z) && v = (if e.b.x - e.a.x < 0Z then s else 0Z)}) :
    {o : unit | holds (to_left s e) w === (0Z < value e w.n w.a w.b - (e.b.y - e.a.y) * (u * w.n) + (e.b.x - e.a.x) * (v * w.n))} =
  let l = to_left s e in let g = value e w.n w.a w.b in
  value_def e w.n w.a w.b; to_left_def s e; leaning (e.b.x - e.a.x) (e.b.y - e.a.y) e.a.x e.a.y w.a w.b w.n u v l.p l.q l.r g; holds_def l w
let (minus @ total) (l : line) (w : spot) : {o : unit | (0Z - l.p) * w.a + (0Z - l.q) * w.b + (0Z - l.r) * w.n = 0Z - (l.p * w.a + l.q * w.b + l.r * w.n)} = ()
let (right_value @ total) (s : t) (e : edge) (w : spot) (u : t) (v : {v : t | u = (if e.b.y - e.a.y < 0Z then s else 0Z) && v = (if 0Z < e.b.x - e.a.x then s else 0Z)}) :
    {o : unit | holds (to_right s e) w === (value e w.n w.a w.b - (e.b.y - e.a.y) * (u * w.n) + (e.b.x - e.a.x) * (v * w.n) < 0Z)} =
  let l = to_right s e in let g = value e w.n w.a w.b in
  value_def e w.n w.a w.b; to_right_def s e; leaning (e.b.x - e.a.x) (e.b.y - e.a.y) e.a.x e.a.y w.a w.b w.n u v (0Z - l.p) (0Z - l.q) (0Z - l.r) g; minus l w; holds_def l w
(* The value at the other corners. *)
let (moved_value @ total) (e : edge) (n : t) (x : t) (y : t) (u : t) (v : t) : {o : unit | value e n (x + u) (y + v) = value e n x y + (e.b.x - e.a.x) * v - (e.b.y - e.a.y) * u} =
  value_def e n x y; value_def e n (x + u) (y + v);
  let same (dx : t) (dy : t) (k : t) : {o : unit | dx * (y + v) - dy * (x + u) + k = dx * y - dy * x + k + dx * v - dy * u} = () in same (e.b.x - e.a.x) (e.b.y - e.a.y) (((e.b.y - e.a.y) * e.a.x - (e.b.x - e.a.x) * e.a.y) * n)
let (misses_is @ total) (s : up_0) (e : edge) (w : corner_at) : {o : unit | misses s e w === not (meets (times w.n e) (box_of s w))} =
  let q = box_of s w in let n = w.n in let f = times n e in
  misses_def s e w; meets_def f q; times_def n e;
  east_def e; west_def s e; north_def e; south_def s e; holds_def (east e) w; holds_def (west s e) w; holds_def (north e) w; holds_def (south s e) w;
  least_times n e.a.x e.b.x; least_times n e.a.y e.b.y; let dx = e.b.x - e.a.x in let dy = e.b.y - e.a.y in left_value s e w (if 0Z < dy then s else 0Z) (if dx < 0Z then s else 0Z); right_value s e w (if dy < 0Z then s else 0Z) (if 0Z < dx then s else 0Z);
  left_times n e q.west q.south; left_times n e q.west q.north; left_times n e q.east q.south; left_times n e q.east q.north;
  let long = s * n in product (e.b.x - e.a.x) long; product (e.b.y - e.a.y) long;
  moved_value e n w.a w.b 0Z long; moved_value e n w.a w.b long 0Z; moved_value e n w.a w.b long long

(* {1 Points of a square} *)

(* The point (x_ / m, y_ / m). *)
type point = { x_ : t; y_ : t; m : t }
(* It is in the square or on its border: a / n <= x_ / m <= a / n + s, and the same for y. *)
let[@def] in_square (s : t) (w : spot) (z : point) : bool =
  0Z < z.m && z.m * w.a <= w.n * z.x_ && w.n * z.x_ <= z.m * (w.a + s * w.n) && z.m * w.b <= w.n * z.y_ && w.n * z.y_ <= z.m * (w.b + s * w.n)
let (at_times @ total) (n : t) (a : t) (b : t) (k : t) (m : t) : {o : unit | m * (n * a) + k * (n * b - n * a) = n * (m * a + k * (b - a))} = ()
(* p / m is k / n of the way from a to b: then it stands to the two sides of a square as the point of the way does. *)
let (same_place @ total) (m : above_0) (p : t) (n : above_0) (at : {v : t | n * p = m * v}) (w : above_0) (side : t) :
    {o : unit | (m * side <= w * p) === (n * side <= w * at) && (w * p <= m * side) === (w * at <= n * side)} =
  let _ : {o : unit | n * (m * side) = m * (n * side) && n * (w * p) = w * (n * p) && w * (m * at) = m * (w * at)} = () in
  scaled n (m * side) (w * p); scaled n (w * p) (m * side); scaled m (n * side) (w * at); scaled m (w * at) (n * side)

(* A point of an edge that is in the square: then the edge does not miss it. *)
let (met_by @ total) (s : up_0) (w : corner_at) (z : {z : point | in_square s w z}) (e : edge) (k : t) (n : {n : t | on_way k n && n * z.x_ = z.m * x_at e k n && n * z.y_ = z.m * y_at e k n}) :
    {o : unit | not (misses s e w)} =
  misses_is s e w; let q = box_of s w in in_square_def s w z; let x = x_at e k n in let y = y_at e k n in
  same_place z.m z.x_ n x w.n w.a; same_place z.m z.x_ n x w.n (w.a + s * w.n); same_place z.m z.y_ n y w.n w.b; same_place z.m z.y_ n y w.n (w.b + s * w.n);
  let f = times w.n e in times_def w.n e; at_times w.n e.a.x e.b.x k n; at_times w.n e.a.y e.b.y k n; in_box_def q n (x_at f k n) (y_at f k n); meets_by f q k n

let (level_point @ total) (n : t) (p : t) (v : {v : t | n * p <= v && v <= n * p}) : {o : unit | v = n * p} = ()
(* A point on an edge is some way along it. *)
let (along_edge @ total) (e : edge) (z : {z : point | 0Z < z.m && on_edge (times z.m e) z.x_ z.y_}) : {h : share | on_way h.k h.n && h.n * z.x_ = z.m * x_at e h.k h.n && h.n * z.y_ = z.m * y_at e h.k h.n} =
  let f = times z.m e in let q = { west = z.x_; east = z.x_; south = z.y_; north = z.y_ } in
  ghost_ (on_edge_def f z.x_ z.y_; meets_def f q);
  let h = meeting_point f q in
  ghost_ (in_box_def q h.n (x_at f h.k h.n) (y_at f h.k h.n); times_def z.m e; at_times z.m e.a.x e.b.x h.k h.n; at_times z.m e.a.y e.b.y h.k h.n); h

(* The point of an edge at a share of the way is on the edge. *)
let (on_it @ total) (e : edge) (k : t) (n : {n : t | on_way k n}) : {o : unit | on_edge (times n e) (x_at e k n) (y_at e k n)} =
  let f = times n e in let x = x_at e k n in let y = y_at e k n in
  on_edge_def f x y; times_def n e; between e.a.x e.b.x k n; between e.a.y e.b.y k n; least_times n e.a.x e.b.x; least_times n e.a.y e.b.y; left_def f x y;
  let zero (n : t) (k : t) (dx : t) (dy : t) (u : {u : t | u = k * dy}) (v : {v : t | v = k * dx}) (p : {p : t | p = n * dx}) (q : {q : t | q = n * dy}) : {o : unit | p * u - q * v = 0Z} = () in
  zero n k (e.b.x - e.a.x) (e.b.y - e.a.y) (y - f.a.y) (x - f.a.x) (f.b.x - f.a.x) (f.b.y - f.a.y)
(* An edge that does not miss the square has a point in it. *)
let (meeting @ total) (s : up_0) (w : corner_at) (e : {e : edge | not (misses s e w)}) : {z : point | in_square s w z && on_edge (times z.m e) z.x_ z.y_} =
  let f = ghost_ (times w.n e) in let q = box_of s w in
  ghost_ (misses_is s e w; product s w.n); let h = meeting_point (times w.n e) q in
  let z = { x_ = x_at e h.k h.n; y_ = y_at e h.k h.n; m = h.n } in
  ghost_ (on_it e h.k h.n; in_box_def q h.n (x_at f h.k h.n) (y_at f h.k h.n); times_def w.n e; at_times w.n e.a.x e.b.x h.k h.n; at_times w.n e.a.y e.b.y h.k h.n; in_square_def s w z); z

(* {1 The land with all its numbers taken [m] times}  The point (x / m, y / m) is on the land when (x, y) is on this one. *)

let[@def] corner_by (m : t) (c : corner) : corner = { x = m * c.x; y = m * c.y }
let[@def] rec ring_by (m : t) (r : ring) : ring = match r with [] -> [] | c :: rest -> corner_by m c :: ring_by m rest
let[@def] rec part_by (m : t) (p : part) : part = match p with [] -> [] | r :: rest -> ring_by m r :: part_by m rest
let[@def] rec shed_by (m : t) (o : shed) : shed = match o with [] -> [] | p :: rest -> part_by m p :: shed_by m rest
let[@def] rec land_by (m : t) (l : shed list) : shed list = match l with [] -> [] | o :: rest -> shed_by m o :: land_by m rest
let[@def] has_point (l : shed list) (z : point) : bool = on_land (land_by z.m l) z.x_ z.y_

let rec (joined_misses @ total) (s : t) (a : edge list) (b : edge list) (w : spot) : {o : unit | misses_all s (joined a b) w === (misses_all s a w && misses_all s b w)} =
  joined_def a b; misses_all_def s a w; misses_all_def s (joined a b) w; match a with [] -> () | _ :: rest -> joined_misses s rest b w

(* {1 No edge comes to the square: then no point of it is on an edge} *)

let (clear @ total) (s : up_0) (w : corner_at) (z : {z : point | in_square s w z}) (e : {e : edge | misses s e w}) : {o : unit | not (on_edge (times z.m e) z.x_ z.y_)} =
  in_square_def s w z; if on_edge (times z.m e) z.x_ z.y_ then begin let h = along_edge e z in met_by s w z e h.k h.n end else ()
let rec (path_clear @ total) (s : up_0) (w : corner_at) (z : {z : point | in_square s w z}) (first : corner) (from : corner) (r : {r : ring | misses_all s (path first from r) w}) :
    {o : unit | not (on_one (path (corner_by z.m first) (corner_by z.m from) (ring_by z.m r)) z.x_ z.y_)} =
  let m = z.m in let l = path (corner_by m first) (corner_by m from) (ring_by m r) in
  path_def first from r; path_def (corner_by m first) (corner_by m from) (ring_by m r); ring_by_def m r; misses_all_def s (path first from r) w; on_one_def l z.x_ z.y_; on_one_def [] z.x_ z.y_;
  corner_by_def m first; corner_by_def m from;
  match r with
  | [] -> let e = { a = from; b = first } in times_def m e; clear s w z e
  | c :: rest -> let e = { a = from; b = c } in times_def m e; corner_by_def m c; clear s w z e; path_clear s w z first c rest
let rec (part_clear @ total) (s : up_0) (w : corner_at) (z : {z : point | in_square s w z}) (p : {p : part | misses_all s (part_edges p) w}) : {o : unit | not (on_part (part_by z.m p) z.x_ z.y_)} =
  part_edges_def p; part_by_def z.m p; on_part_def (part_by z.m p) z.x_ z.y_;
  match p with [] -> () | r :: rest ->
    joined_misses s (ring_edges r) (part_edges rest) w; part_clear s w z rest; ring_edges_def r; ring_by_def z.m r; ring_edges_def (ring_by z.m r); on_one_def [] z.x_ z.y_;
    (match r with [] -> () | c :: later -> path_clear s w z c c later)
let rec (shed_clear @ total) (s : up_0) (w : corner_at) (z : {z : point | in_square s w z}) (o : {o : shed | misses_all s (shed_edges o) w}) : {u : unit | not (on_shed (shed_by z.m o) z.x_ z.y_)} =
  shed_edges_def o; shed_by_def z.m o; on_shed_def (shed_by z.m o) z.x_ z.y_;
  match o with [] -> () | p :: rest -> joined_misses s (part_edges p) (shed_edges rest) w; part_clear s w z p; shed_clear s w z rest

(* {1 Nor is one in a part, when one point of the square is in none}  On the straight way from a point in a part to one that is not there is a point of an
   edge, and the whole way is in the square. *)

let rec (path_by @ total) (n : t) (first : corner) (p : corner) (r : ring) (x : t) (y : t) : {o : unit | odd_at n (path first p r) x y === odd_crossed (path (corner_by n first) (corner_by n p) (ring_by n r)) x y} =
  let f = corner_by n first in let q = corner_by n p in let l = path first p r in let m = path f q (ring_by n r) in
  path_def first p r; ring_by_def n r; path_def f q (ring_by n r); odd_at_def n l x y; odd_crossed_def m x y; odd_at_def n [] x y; odd_crossed_def [] x y; corner_by_def n first; corner_by_def n p;
  match r with [] -> times_def n { a = p; b = first } | c :: rest -> corner_by_def n c; times_def n { a = p; b = c }; path_by n first c rest x y
let rec (parts_by @ total) (n : t) (p : part) (x : t) (y : t) : {o : unit | part_at n p x y === in_part (part_by n p) x y} =
  part_at_def n p x y; part_by_def n p; in_part_def (part_by n p) x y;
  match p with [] -> () | r :: rest ->
    parts_by n rest x y; ring_edges_def r; ring_by_def n r; ring_edges_def (ring_by n r); odd_at_def n [] x y; odd_crossed_def [] x y; (match r with [] -> () | c :: later -> path_by n c c later x y)
let rec (sheds_by @ total) (n : t) (o : shed) (x : t) (y : t) : {u : unit | shed_at n o x y === in_shed (shed_by n o) x y} =
  shed_at_def n o x y; shed_by_def n o; in_shed_def (shed_by n o) x y; match o with [] -> () | p :: rest -> sheds_by n rest x y; parts_by n p x y

let rec (one_missed @ total) (s : t) (w : spot) (l : {l : edge list | misses_all s l w}) (e : {e : edge | has_edge l e}) : {o : unit | misses s e w} =
  has_edge_def l e; misses_all_def s l w;
  let point (c : corner) (d : {d : corner | c.x = d.x && c.y = d.y}) : {o : unit | c === d} = () in
  match l with [] -> () | f :: rest -> if same_edge f e then begin point e.a f.a; point e.b f.b end else one_missed s w rest e
let rec (part_missed @ total) (s : t) (w : spot) (p : {p : part | misses_all s (part_edges p) w}) (e : {e : edge | part_has p e}) : {o : unit | misses s e w} =
  part_has_def p e; part_edges_def p; match p with [] -> () | r :: rest -> joined_misses s (ring_edges r) (part_edges rest) w; if has_edge (ring_edges r) e then one_missed s w (ring_edges r) e else part_missed s w rest e
let rec (shed_missed @ total) (s : t) (w : spot) (o : {o : shed | misses_all s (shed_edges o) w}) (e : {e : edge | shed_has o e}) : {u : unit | misses s e w} =
  shed_has_def o e; shed_edges_def o; match o with [] -> () | p :: rest -> joined_misses s (part_edges p) (shed_edges rest) w; if part_has p e then part_missed s w p e else shed_missed s w rest e

let (between_ends @ total) (a : t) (b : t) (low : t) (high : {h : t | low <= a && a <= h && low <= b && b <= h}) (k : t) (n : {n : t | on_way k n}) : {o : unit | let v = n * a + k * (b - a) in n * low <= v && v <= n * high} =
  between a b k n; least_def a b; most_def a b; scaled n low (least a b); scaled n (most a b) high
(* The point k / n of the way from p to q / m is between two sides when both ends are. *)
let (between_sides @ total) (low : t) (high : t) (w : above_0) (m : above_0) (p : {p : t | low <= w * p && w * p <= high}) (q : {q : t | m * low <= w * q && w * q <= m * high}) (k : t) (n : {n : t | on_way k n}) :
    {o : unit | let v = n * (m * p) + k * (q - m * p) in (n * m) * low <= w * v && w * v <= (n * m) * high} =
  let a = w * (m * p) in let b = w * q in let _ : {o : unit | a = m * (w * p)} = () in scaled m low (w * p); scaled m (w * p) high;
  between_ends a b (m * low) (m * high) k n; let _ : {o : unit | w * (n * (m * p) + k * (q - m * p)) = n * a + k * (b - a) && (n * m) * low = n * (m * low) && (n * m) * high = n * (m * high)} = () in ()
let (none_within @ total) (s : up_0) (w : corner_at) (o : {o : shed | misses_all s (shed_edges o) w}) (p : {p : corner | w.a <= w.n * p.x && w.n * p.x <= w.a + s * w.n && w.b <= w.n * p.y && w.n * p.y <= w.b + s * w.n && not (in_shed o p.x p.y)})
    (z : {z : point | in_square s w z}) : {u : unit | not (in_shed (shed_by z.m o) z.x_ z.y_)} =
  in_square_def s w z; let m = z.m in sheds_by m o z.x_ z.y_; shed_whole m o p.x p.y;
  if shed_at m o z.x_ z.y_ then begin
    let g = { a = { x = m * p.x; y = m * p.y }; b = { x = z.x_; y = z.y_ } } in
    let h = shed_hit m g o in let e = h.of_ in let k = h.at_.on_g in let j = h.at_.on_e in let n = h.at_.over in
    shed_missed s w o e; is_meeting_def g (times m e) h.at_; times_def m e;
    between_sides w.a (w.a + s * w.n) w.n m p.x z.x_ k n; between_sides w.b (w.b + s * w.n) w.n m p.y z.y_ k n;
    let y = { x_ = x_at g k n; y_ = y_at g k n; m = n * m } in product n m; in_square_def s w y;
    at_times m e.a.x e.b.x j n; at_times m e.a.y e.b.y j n;
    let same (v : t) (u : {u : t | u = m * v}) : {o : unit | n * u = (n * m) * v} = () in same (x_at e j n) y.x_; same (y_at e j n) y.y_;
    met_by s w y e j n
  end else ()

(* {1 An edge that comes to the square has a point in it, and this is on the land} *)

let rec (path_met @ total) (s : up_0) (w : corner_at) (first : corner) (from : corner) (r : {r : ring | not (misses_all s (path first from r) w)}) :
    {z : point | in_square s w z && on_one (path (corner_by z.m first) (corner_by z.m from) (ring_by z.m r)) z.x_ z.y_} =
  ghost_ (path_def first from r; misses_all_def s (path first from r) w; misses_all_def s [] w);
  match r with
  | [] -> let e = { a = from; b = first } in let z = meeting s w e in
    ghost_ (path_def (corner_by z.m first) (corner_by z.m from) (ring_by z.m r); ring_by_def z.m r; corner_by_def z.m first; corner_by_def z.m from; times_def z.m e;
      on_one_def (path (corner_by z.m first) (corner_by z.m from) (ring_by z.m r)) z.x_ z.y_); z
  | c :: rest ->
    let e = { a = from; b = c } in
    let z = if misses s e w then path_met s w first c rest else meeting s w e in
    ghost_ (path_def (corner_by z.m first) (corner_by z.m from) (ring_by z.m r); ring_by_def z.m r; corner_by_def z.m c; corner_by_def z.m from; times_def z.m e;
      on_one_def (path (corner_by z.m first) (corner_by z.m from) (ring_by z.m r)) z.x_ z.y_); z
let rec (part_met @ total) (s : up_0) (w : corner_at) (p : {p : part | not (misses_all s (part_edges p) w)}) : {z : point | in_square s w z && on_part (part_by z.m p) z.x_ z.y_} =
  ghost_ (part_edges_def p; misses_all_def s [] w);
  match p with
  | [] -> { x_ = 0Z; y_ = 0Z; m = 1Z }
  | r :: rest ->
    ghost_ (joined_misses s (ring_edges r) (part_edges rest) w; ring_edges_def r);
    let z = if misses_all s (ring_edges r) w then part_met s w rest else (match r with [] -> { x_ = 0Z; y_ = 0Z; m = 1Z } | c :: later -> path_met s w c c later) in
    ghost_ (part_by_def z.m p; on_part_def (part_by z.m p) z.x_ z.y_; ring_by_def z.m r; ring_edges_def (ring_by z.m r)); z
let rec (shed_met @ total) (s : up_0) (w : corner_at) (o : {o : shed | not (misses_all s (shed_edges o) w)}) : {z : point | in_square s w z && on_shed (shed_by z.m o) z.x_ z.y_} =
  ghost_ (shed_edges_def o; misses_all_def s [] w);
  match o with
  | [] -> { x_ = 0Z; y_ = 0Z; m = 1Z }
  | p :: rest ->
    ghost_ (joined_misses s (part_edges p) (shed_edges rest) w);
    let z = if misses_all s (part_edges p) w then shed_met s w rest else part_met s w p in
    ghost_ (shed_by_def z.m o; on_shed_def (shed_by z.m o) z.x_ z.y_); z
let rec (land_met @ total) (s : up_0) (w : corner_at) (l : {l : shed list | not (misses_all s (land_edges l) w)}) : {z : point | in_square s w z && has_point l z} =
  ghost_ (land_edges_def l; misses_all_def s [] w);
  match l with
  | [] -> { x_ = 0Z; y_ = 0Z; m = 1Z }
  | o :: rest ->
    ghost_ (joined_misses s (shed_edges o) (land_edges rest) w);
    let z = if misses_all s (shed_edges o) w then land_met s w rest else shed_met s w o in
    ghost_ (has_point_def l z; has_point_def rest z; land_by_def z.m l; on_land_def (land_by z.m l) z.x_ z.y_); z
let rec (land_clear @ total) (s : up_0) (w : corner_at) (l : {l : shed list | misses_all s (land_edges l) w})
    (p : {p : corner | w.a <= w.n * p.x && w.n * p.x <= w.a + s * w.n && w.b <= w.n * p.y && w.n * p.y <= w.b + s * w.n && not (on_land l p.x p.y)}) (z : {z : point | in_square s w z}) : {o : unit | not (has_point l z)} =
  land_edges_def l; has_point_def l z; land_by_def z.m l; on_land_def (land_by z.m l) z.x_ z.y_; on_land_def l p.x p.y;
  match l with [] -> () | o :: rest -> joined_misses s (shed_edges o) (land_edges rest) w; shed_clear s w z o; none_within s w o p z; land_clear s w rest p z; has_point_def rest z

(* {1 The free square of a point} *)

let[@def transparent] whole (p : corner) : point = { x_ = p.x; y_ = p.y; m = 1Z }
let (around_is @ total) (s : t) (p : corner) (w : corner_at) : {o : unit | all_hold (around s p) w === in_square s w (whole p)} =
  around_def s p; let l1 = { Half_planes.p = -1Z; q = 0Z; r = p.x; strict = false } in let l2 = { Half_planes.p = 1Z; q = 0Z; r = s - p.x; strict = false } in
  let l3 = { Half_planes.p = 0Z; q = -1Z; r = p.y; strict = false } in let l4 = { Half_planes.p = 0Z; q = 1Z; r = s - p.y; strict = false } in
  all_hold_def [ l1; l2; l3; l4 ] w; all_hold_def [ l2; l3; l4 ] w; all_hold_def [ l3; l4 ] w; all_hold_def [ l4 ] w; all_hold_def [] w; holds_def l1 w; holds_def l2 w; holds_def l3 w; holds_def l4 w; in_square_def s w (whole p);
  let _ : {o : unit | (s - p.x) * w.n = s * w.n - w.n * p.x && (s - p.y) * w.n = s * w.n - w.n * p.y} = () in ()
(* The square that is found has the point, *)
let (it_has_the_point @ total) (t : up_0) (l : shed list) (p : corner) : {o : unit | match free_square t l p with None -> true | Some w -> 0Z < w.n && in_square (2Z * t) w (whole p)} =
  free_square_def t l p; let s = 2Z * t in found s (around s p) (land_edges l); match free_square t l p with None -> () | Some w -> around_is s p w
(* and no point of the land. *)
let (it_is_free @ total) (t : up_0) (l : shed list) (p : {p : corner | not (on_land l p.x p.y)}) (z : {z : point | match free_square t l p with None -> false | Some w -> in_square (2Z * t) w z}) :
    {o : unit | not (has_point l z)} =
  free_square_def t l p; let s = 2Z * t in found s (around s p) (land_edges l); match free_square t l p with None -> () | Some w -> around_is s p w; in_square_def s w (whole p); land_clear s w l p z
(* When none is found, every square that has the point has a point of the land. *)
let (none_is_free @ total) (t : up_0) (l : shed list) (p : {p : corner | match free_square t l p with None -> true | Some _ -> false}) (w : {w : corner_at | in_square (2Z * t) w (whole p)}) :
    {z : point | in_square (2Z * t) w z && has_point l z} =
  let s = 2Z * t in ghost_ (free_square_def t l p; around_is s p w; none_found s (around s p) (land_edges l) w); land_met s w l
