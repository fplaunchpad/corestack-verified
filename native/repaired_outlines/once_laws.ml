(* No edge stands twice in the list of edges: the point halfway along an edge would be one of both, and it is an end of neither. *)
open Bigint
open In_shapes
open Shape_spec
open Edge_spec
open Edge_plain
open Part_plain

(* The point halfway between the ends of an edge. *)
let (middle_of @ total) (a : arrow) : {w : location | let p = spot_of a.from_ in let q = spot_of a.to_ in w.Sort_laws.x_ = p.Sort_laws.x_ * q.Sort_laws.n_ + q.Sort_laws.x_ * p.Sort_laws.n_ && w.Sort_laws.y_ = p.Sort_laws.y_ * q.Sort_laws.n_ + q.Sort_laws.y_ * p.Sort_laws.n_ && w.Sort_laws.n_ = 2Z * (p.Sort_laws.n_ * q.Sort_laws.n_)} =
  let p = spot_of a.from_ in let q = spot_of a.to_ in let n = p.Sort_laws.n_ * q.Sort_laws.n_ in let _ : {u : unit | 0Z < n} = () in
  { Sort_laws.x_ = p.Sort_laws.x_ * q.Sort_laws.n_ + q.Sort_laws.x_ * p.Sort_laws.n_; y_ = p.Sort_laws.y_ * q.Sort_laws.n_ + q.Sort_laws.y_ * p.Sort_laws.n_; n_ = 2Z * n }
(* One number twice, as it is laid out. *)
let (twice @ total) (x : t) (y : t) (i : t) (j : t) : {u : unit | 2Z * ((x * j + y * i) * (i * j)) = x * (j * (2Z * (i * j))) + y * (i * (2Z * (i * j)))} =
  let m = i * j in let _ : {u : unit | (x * j + y * i) * m = x * (j * m) + y * (i * m) && x * (j * (2Z * m)) = 2Z * (x * (j * m)) && y * (i * (2Z * m)) = 2Z * (y * (i * m))} = () in ()
let (halfway_on @ total) (e : edge) (x : t) (y : {y : t | 2Z * x = e.a.x + e.b.x && 2Z * y = e.a.y + e.b.y}) : {u : unit | on_edge e x y} =
  on_edge_def e x y; left_def e x y; least_def e.a.x e.b.x; least_def e.a.y e.b.y; most_def e.a.x e.b.x; most_def e.a.y e.b.y;
  let u = x - e.a.x in let v = y - e.a.y in let _ : {u_ : unit | e.b.x - e.a.x = 2Z * u && e.b.y - e.a.y = 2Z * v} = () in let _ : {u_ : unit | (2Z * u) * v = 2Z * (u * v) && (2Z * v) * u = 2Z * (u * v)} = () in ()
(* It is a point of the edge. Where it is an end, both ends are one point. *)
let (inner_point @ total) (a : arrow) : {w : location | has_point a w && (not (begins_at a w || ends_at a w) || begins_at a w && ends_at a w)} =
  let w = middle_of a in
  ghost_ (let p = spot_of a.from_ in let q = spot_of a.to_ in laid_out_def a w; let l = laid_out a w in has_point_def a w; begins_at_def a w; ends_at_def a w; same_point_def l.edge_.a l.at_; same_point_def l.edge_.b l.at_;
    twice p.Sort_laws.x_ q.Sort_laws.x_ p.Sort_laws.n_ q.Sort_laws.n_; twice p.Sort_laws.y_ q.Sort_laws.y_ p.Sort_laws.n_ q.Sort_laws.n_; halfway_on l.edge_ l.at_.x l.at_.y); w
let (not_two @ total) (fill : fill) (o : outline) (i : t) (j : {j : t | i <> j}) (a : {a : arrow | edge_at (repaired fill o) i === Some a}) : {u : unit | not (edge_at (repaired fill o) j === Some a)} =
  match edge_at (repaired fill o) j with None -> () | Some b -> Part_laws.edge_same a b; if same_edge a b then begin let w = inner_point a in Edge_laws.two_apart fill o w i j a b; Edge_laws.has_length fill o w i a end else ()

(* The edges from the number [n] on. *)
let[@def] rec edges_past (l : arrow list) (n : t) : arrow list = if n <= 0Z then l else match l with [] -> [] | _ :: rest -> edges_past rest (n - 1Z)
let rec (past_head @ total) (l : arrow list) (n : {n : t | 0Z <= n}) : {u : unit | match edges_past l n with [] -> true | a :: rest -> edge_at l n === Some a && edges_past l (n + 1Z) === rest} =
  edges_past_def l n; edges_past_def l (n + 1Z); edge_at_def l n; match l with [] -> () | _ :: rest -> if n = 0Z then edges_past_def rest 0Z else past_head rest (n - 1Z)
let rec (none_later @ total) (fill : fill) (o : outline) (i : {i : t | 0Z <= i}) (a : {a : arrow | edge_at (repaired fill o) i === Some a}) (n : {n : t | i < n}) (k : {k : arrow list | k === edges_past (repaired fill o) n}) : {u : unit | often a k = 0Z} =
  often_def a k; past_head (repaired fill o) n; match k with [] -> () | b :: rest -> Part_laws.edge_same b a; not_two fill o i n a; none_later fill o i a (n + 1Z) rest
let rec (once_from @ total) (fill : fill) (o : outline) (n : {n : t | 0Z <= n}) (k : {k : arrow list | k === edges_past (repaired fill o) n}) (x : arrow) : {u : unit | often x k <= 1Z} =
  often_def x k; past_head (repaired fill o) n; match k with [] -> () | b :: rest -> Part_laws.edge_same b x; if same_edge b x then none_later fill o n b (n + 1Z) rest else once_from fill o (n + 1Z) rest x
let (each_edge_once @ total) (fill : fill) (o : outline) (x : arrow) : {u : unit | often x (repaired fill o) <= 1Z} = let l = repaired fill o in edges_past_def l 0Z; once_from fill o 0Z l x
