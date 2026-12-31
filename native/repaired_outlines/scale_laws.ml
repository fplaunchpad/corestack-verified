(* From the edges of an answer, whose corners are pairs of fractions, to edges in whole numbers: all corners are taken so many times that no fraction is left, and all
   of them the same number of times. *)
open Bigint
open In_shapes
open Shape_spec
open Point_laws
open Edge_spec
open Edge_plain
open Near_laws
open Alike_laws
open Neat_laws

(* {1 Words} *)

(* The arrow taken so many times that it is whole, and [r] times more. *)
let[@def transparent] lifted (a : arrow) (r : t) : edge =
  let p = spot_of a.from_ in let q = spot_of a.to_ in let f = q.Sort_laws.n_ * r in let g = p.Sort_laws.n_ * r in
  { a = { x = p.Sort_laws.x_ * f; y = p.Sort_laws.y_ * f }; b = { x = q.Sort_laws.x_ * g; y = q.Sort_laws.y_ * g } }
let[@def] below (a : arrow) : {n : t | 0Z < n} = let p = (spot_of a.from_).Sort_laws.n_ in let q = (spot_of a.to_).Sort_laws.n_ in ghost_ (product p q); p * q
let[@def] rec all_below (l : arrow list) : {n : t | 0Z < n} = match l with [] -> 1Z | a :: rest -> let p = below a in let q = all_below rest in ghost_ (product p q); p * q
(* All arrows taken [c * all_below l] times. *)
let[@def] rec lifted_all (c : t) (l : arrow list) : edge list = match l with [] -> [] | a :: rest -> lifted a (c * all_below rest) :: lifted_all (c * below a) rest

(* {1 Products}  Each says one step about numbers alone, so that the solver has little to look at. *)

let (less_times @ total) (k : t) (a : t) (b : t) : {u : unit | k * (a - b) = k * a - k * b} = ()
let (along_times @ total) (n : t) (v : t) (j : t) : {u : unit | (n * v) * j = n * (v * j)} = ()
let (both_times @ total) (k : t) (v : t) (j : t) : {u : unit | (k * v) * (k * j) = (k * k) * (v * j)} = ()
(* What [beside] is made of, with both numbers of the direction taken [n] times. *)
let (beside_times @ total) (n : t) (v : t) (h : t) (i : t) (j : t) : {u : unit | (n * v) * j - (n * h) * i = n * (v * j - h * i)} = along_times n v j; along_times n h i; less_times n (v * j) (h * i)
let (side_told @ total) (n : t) (v : t) (h : t) (i : t) (j : t) (w : {w : t | w = n * v}) (g : {g : t | g = n * h}) (s : {s : t | s = i}) (z : {z : t | z = j}) : {u : unit | w * z - g * s = n * (v * j - h * i)} = beside_times n v h i j
let (side_told_twice @ total) (k : t) (m : t) (v : t) (h : t) (i : t) (j : t) (w : {w : t | w = k * (m * v)}) (g : {g : t | g = k * (m * h)}) (s : {s : t | s = k * i}) (z : {z : t | z = k * j}) :
    {u : unit | w * z - g * s = (k * k) * (m * (v * j - h * i))} =
  let mv = m * v in let mh = m * h in let kk = k * k in both_times k mv j; both_times k mh i; beside_times m v h i j; less_times kk (mv * j) (mh * i)
let (less_times_twice @ total) (k : t) (m : t) (a : t) (b : t) : {u : unit | k * (m * a) - k * (m * b) = k * (m * (a - b))} = less_times m a b; less_times k (m * a) (m * b)
(* A number and [n] times it are 0 together, and above 0 together when [n] is above 0. *)
let (sign_times @ total) (n : {n : t | 0Z < n}) (v : t) (z : {z : t | z = n * v}) : {u : unit | (z = 0Z) === (v = 0Z) && (0Z < z) === (0Z < v)} = product n v
let (between_times @ total) (k : {k : t | 0Z < k}) (p : t) (q : t) (v : t) (f : {f : t | f = k * p}) (g : {g : t | g = k * q}) (z : {z : t | z = k * v}) :
    {u : unit | (least f g <= z && z <= most f g) === amid p q v && (f < z) === (p < v) && (z < f) === (v < p) && (g < z) === (q < v) && (z < g) === (v < q)} =
  scaled k p v; scaled k v p; scaled k q v; scaled k v q; scaled k p q; least_def f g; most_def f g

(* {1 One arrow} *)

let (three @ total) (a : t) (b : t) (c : t) (r : t) (m : t) : {u : unit | a * (b * (((c * b) * r) * m)) = (c * b) * (m * (a * (b * r)))} =
  let k = c * b in along_times k r m; let v = r * m in let front (p : t) (q : t) (s : t) : {u : unit | p * (q * s) = q * (p * s)} = () in front b k v; let bv = b * v in front a k bv; front b r m; let w = b * r in
  let _ : {u : unit | bv = m * w} = along_times r b m; along_times b r m in front a m w
let (left_times @ total) (e : edge) (k : t) (m : t) (x : t) (y : t) (f : {f : edge | f.a.x = k * (m * e.a.x) && f.a.y = k * (m * e.a.y) && f.b.x = k * (m * e.b.x) && f.b.y = k * (m * e.b.y)}) :
    {u : unit | left f (k * x) (k * y) = (k * k) * (m * beside e m x y)} =
  left_def f (k * x) (k * y); beside_def e m x y; let v = wide e in let h = high e in let i = x - m * e.a.x in let j = y - m * e.a.y in
  less_times_twice k m e.b.x e.a.x; less_times_twice k m e.b.y e.a.y; less_times k x (m * e.a.x); less_times k y (m * e.a.y); side_told_twice k m v h i j (f.b.x - f.a.x) (f.b.y - f.a.y) (k * x - f.a.x) (k * y - f.a.y)
let (one_arrow @ total) (a : arrow) (r : {r : t | 0Z < r}) (m : {m : t | 0Z < m}) (x : t) (y : t) (w : {w : location | w.Sort_laws.n_ = (below a * r) * m && w.Sort_laws.x_ = x && w.Sort_laws.y_ = y}) :
    {u : unit | let e = lifted a r in turn_at a w = turn e m x y && has_point a w === on e m x y && begins_at a w === (x = m * e.a.x && y = m * e.a.y) && ends_at a w === (x = m * e.b.x && y = m * e.b.y)} =
  let e = lifted a r in let l = laid_out a w in let f = l.edge_ in let k = below a in below_def a; laid_out_def a w; turn_at_def a w; has_point_def a w; begins_at_def a w; ends_at_def a w;
  let p = spot_of a.from_ in let q = spot_of a.to_ in let i = p.Sort_laws.n_ in let j = q.Sort_laws.n_ in
  three p.Sort_laws.x_ j i r m; three p.Sort_laws.y_ j i r m; let _ : {u : unit | j * i = k} = () in three q.Sort_laws.x_ i j r m; three q.Sort_laws.y_ i j r m;
  let _ : {u : unit | f.a.x = k * (m * e.a.x) && f.a.y = k * (m * e.a.y) && f.b.x = k * (m * e.b.x) && f.b.y = k * (m * e.b.y) && l.at_.x = k * x && l.at_.y = k * y} = () in
  left_times e k m x y f; let v = beside e m x y in let kk = k * k in product k k; let mv = m * v in sign_times m v mv; sign_times kk mv (left f (k * x) (k * y)); crosses_def f (k * x) (k * y); on_edge_def f (k * x) (k * y); climb_def f; turn_def e m x y; on_def e m x y;
  between_times k (m * e.a.x) (m * e.b.x) x f.a.x f.b.x (k * x); between_times k (m * e.a.y) (m * e.b.y) y f.a.y f.b.y (k * y)

(* {1 All arrows} *)

let (parts_of_all @ total) (c : {c : t | 0Z < c}) (a : arrow) (rest : arrow list) : {u : unit | let r = c * all_below rest in 0Z < r && 0Z < c * below a && c * (below a * all_below rest) = below a * r && (c * below a) * all_below rest = below a * r} =
  let p = below a in let q = all_below rest in product c q; product c p; let _ : {u : unit | c * (p * q) = p * (c * q) && (c * p) * q = p * (c * q)} = () in ()
let rec (all_arrows @ total) (c : {c : t | 0Z < c}) (l : arrow list) (m : {m : t | 0Z < m}) (x : t) (y : t) (w : {w : location | w.Sort_laws.n_ = (c * all_below l) * m && w.Sort_laws.x_ = x && w.Sort_laws.y_ = y}) :
    {u : unit | let k = lifted_all c l in turns_at l w = turns_of k m x y && (have_point l w = 0Z) === not (some_on k m x y) && 0Z <= have_point l w} =
  let k = lifted_all c l in lifted_all_def c l; all_below_def l; turns_at_def l w; have_point_def l w; turns_of_def k m x y; some_on_def k m x y;
  match l with [] -> () | a :: rest -> parts_of_all c a rest; let r = c * all_below rest in one_arrow a r m x y w; all_arrows (c * below a) rest m x y w
let rec (all_ends @ total) (c : {c : t | 0Z < c}) (l : arrow list) (p : corner) (w : {w : location | w.Sort_laws.n_ = c * all_below l && w.Sort_laws.x_ = p.x && w.Sort_laws.y_ = p.y}) :
    {u : unit | let k = lifted_all c l in begin_at l w = starts k p && end_at l w = stops k p} =
  let k = lifted_all c l in lifted_all_def c l; all_below_def l; begin_at_def l w; end_at_def l w; starts_def k p; stops_def k p;
  match l with [] -> () | a :: rest -> parts_of_all c a rest; let r = c * all_below rest in one_arrow a r 1Z p.x p.y w; all_ends (c * below a) rest p w
(* The arrow number [i], and how many times it was taken. *)
type origin = { arrow_ : arrow; r_ : t }
let rec (origin_of @ total) (c : {c : t | 0Z < c}) (l : arrow list) (i : t) (e : {e : edge | item (lifted_all c l) i === Some e}) :
    {o : origin | edge_at l i === Some o.arrow_ && 0Z < o.r_ && c * all_below l = below o.arrow_ * o.r_ && e === lifted o.arrow_ o.r_} =
  ghost_ (lifted_all_def c l; all_below_def l; edge_at_def l i; item_def (lifted_all c l) i);
  match l with
  | [] -> let z = { Area_spec.n = 0Z; d = 1Z } in let p = { px = z; py = z } in { arrow_ = { from_ = p; to_ = p }; r_ = 1Z }
  | a :: rest -> ghost_ (parts_of_all c a rest); if i = 0Z then { arrow_ = a; r_ = c * all_below rest } else origin_of (c * below a) rest (i - 1Z) e
let rec (lifted_at @ total) (c : {c : t | 0Z < c}) (l : arrow list) (i : t) (a : {a : arrow | edge_at l i === Some a}) :
    {r : t | 0Z < r && c * all_below l = below a * r && item (lifted_all c l) i === Some (lifted a r)} =
  ghost_ (lifted_all_def c l; all_below_def l; edge_at_def l i; item_def (lifted_all c l) i);
  match l with [] -> 1Z | b :: rest -> ghost_ (parts_of_all c b rest); if i = 0Z then c * all_below rest else lifted_at (c * below b) rest (i - 1Z) a

(* {1 The edges of an outline} *)

let[@def] rec lifted_edges (n : t) (l : edge list) : edge list = match l with [] -> [] | e :: rest -> { a = corner_times n e.a; b = corner_times n e.b } :: lifted_edges n rest
let (one_lifted @ total) (n : {n : t | 0Z < n}) (e : edge) (m : t) (x : t) (y : t) : {u : unit | on { a = corner_times n e.a; b = corner_times n e.b } m x y === on e (n * m) x y} =
  let f = { a = corner_times n e.a; b = corner_times n e.b } in let nm = n * m in on_def f m x y; on_def e nm x y; beside_def f m x y; beside_def e nm x y;
  let s (v : t) : {u : unit | m * (n * v) = nm * v} = along_times n m v; along_times m n v in s e.a.x; s e.a.y; s e.b.x; s e.b.y;
  let v = wide e in let h = high e in let i = x - nm * e.a.x in let j = y - nm * e.a.y in less_times n e.b.x e.a.x; less_times n e.b.y e.a.y; side_told n v h i j (wide f) (high f) (x - m * f.a.x) (y - m * f.a.y);
  sign_times n (beside e nm x y) (beside f m x y)
let rec (on_lifted @ total) (n : {n : t | 0Z < n}) (l : edge list) (m : t) (x : t) (y : t) : {u : unit | some_on (lifted_edges n l) m x y === some_on l (n * m) x y} =
  let k = lifted_edges n l in lifted_edges_def n l; some_on_def k m x y; some_on_def l (n * m) x y;
  match l with [] -> () | e :: rest -> on_lifted n rest m x y; one_lifted n e m x y
let rec (on_both @ total) (k : edge list) (l : edge list) (n : t) (x : t) (y : t) : {u : unit | on_one (edges_and k l) x y === (on_one k x y || on_one l x y) && some_on (edges_and k l) n x y === (some_on k n x y || some_on l n x y)} =
  let r = edges_and k l in edges_and_def k l; on_one_def k x y; on_one_def r x y; some_on_def k n x y; some_on_def r n x y; match k with [] -> () | _ :: rest -> on_both rest l n x y
let (on_times @ total) (n : t) (x : t) (y : t) (p : corner) (q : corner) : {u : unit | on_edge { a = corner_times n p; b = corner_times n q } x y === on { a = p; b = q } n x y} =
  let e = { a = p; b = q } in let f = { a = corner_times n p; b = corner_times n q } in on_edge_def f x y; on_def e n x y; left_def f x y; beside_def e n x y; least_def f.a.x f.b.x; least_def f.a.y f.b.y; most_def f.a.x f.b.x; most_def f.a.y f.b.y;
  let v = wide e in let h = high e in let i = x - n * p.x in let j = y - n * p.y in less_times n q.x p.x; less_times n q.y p.y; side_told n v h i j (f.b.x - f.a.x) (f.b.y - f.a.y) (x - f.a.x) (y - f.a.y);
  let z = beside e n x y in let w = left f x y in let _ : {u : unit | w = n * z} = () in product n z;
  if n = 0Z then begin let _ : {u : unit | f.a.x = 0Z && f.a.y = 0Z && f.b.x = 0Z && f.b.y = 0Z} = () in if x = 0Z && y = 0Z then () else () end else ()
let rec (on_path @ total) (n : t) (x : t) (y : t) (first : corner) (from : corner) (later : ring) :
    {u : unit | on_one (path (corner_times n first) (corner_times n from) (ring_times n later)) x y === some_on (path first from later) n x y} =
  let f = corner_times n first in let g = corner_times n from in let r = ring_times n later in let k = path f g r in let l = path first from later in path_def f g r; path_def first from later; ring_times_def n later; on_one_def k x y; some_on_def l n x y;
  on_one_def [] x y; some_on_def [] n x y; match later with [] -> on_times n x y from first | c :: rest -> on_times n x y from c; on_path n x y first c rest
let (on_ring @ total) (n : t) (x : t) (y : t) (r : ring) : {u : unit | on_one (ring_edges (ring_times n r)) x y === some_on (ring_edges r) n x y} =
  ring_times_def n r; ring_edges_def r; ring_edges_def (ring_times n r); on_one_def [] x y; some_on_def [] n x y; match r with [] -> () | c :: rest -> on_path n x y c c rest
let rec (on_part @ total) (n : t) (x : t) (y : t) (p : part) : {u : unit | on_one (part_edges (part_times n p)) x y === some_on (part_edges p) n x y} =
  let q = part_times n p in part_times_def n p; part_edges_def p; part_edges_def q; on_one_def [] x y; some_on_def [] n x y;
  match p with [] -> () | r :: rest -> on_ring n x y r; on_part n x y rest; on_both (ring_edges r) (part_edges rest) n x y; on_both (ring_edges (ring_times n r)) (part_edges (part_times n rest)) n x y
let rec (on_outline_edges @ total) (n : t) (x : t) (y : t) (o : outline) : {u : unit | on_one (all_edges (outline_times n o)) x y === some_on (all_edges o) n x y} =
  let q = outline_times n o in outline_times_def n o; all_edges_def o; all_edges_def q; on_one_def [] x y; some_on_def [] n x y;
  match o with [] -> () | p :: rest -> on_part n x y p; on_outline_edges n x y rest; on_both (part_edges p) (all_edges rest) n x y; on_both (part_edges (part_times n p)) (all_edges (outline_times n rest)) n x y
