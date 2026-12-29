(* What a box around the corners says: which points are in no outline, which outlines do not touch, and which share no area. *)
open Form_spec
open Shape_spec

let (product @ total) (p : Bigint.t) (q : Bigint.t) : {u : unit | ((Bigint.( < ) 0Z p && Bigint.( < ) 0Z q) || (Bigint.( < ) p 0Z && Bigint.( < ) q 0Z)) = Bigint.( < ) 0Z (Bigint.mul p q) && (p = 0Z || q = 0Z) = (Bigint.mul p q = 0Z)} = ()

(* {1 One edge and the ray to the east} *)

(* The point of the edge at the height of the ray lies between its ends. *)
let (ray @ total) (l : Bigint.t) (h : Bigint.t) (rise : Bigint.t) (up : {u : Bigint.t | Bigint.( <= ) 0Z u && Bigint.( < ) u rise}) (x : Bigint.t) :
    {u : unit | (not (Bigint.( < ) x l && Bigint.( < ) x h) || Bigint.( < ) (Bigint.mul (Bigint.sub x l) rise) (Bigint.mul up (Bigint.sub h l)))
      && (not (Bigint.( <= ) l x && Bigint.( <= ) h x) || Bigint.( <= ) (Bigint.mul up (Bigint.sub h l)) (Bigint.mul (Bigint.sub x l) rise))} =
  let a = Bigint.sub x l in let w = Bigint.sub h l in
  product a rise; product up w; product (Bigint.sub rise up) w; product (Bigint.sub a w) rise;
  let _ : {u : unit | Bigint.mul (Bigint.sub rise up) w = Bigint.sub (Bigint.mul rise w) (Bigint.mul up w) && Bigint.mul (Bigint.sub a w) rise = Bigint.sub (Bigint.mul a rise) (Bigint.mul w rise)} = () in ()

(* An edge that has both ends on one side of the height of the point does not count, one with both ends in the east does when its ends are on two
   sides, and one with none in the east does not. *)
let (counts @ total) (a : corner) (b : corner) (p : corner) :
    {u : unit | let c = Outline_spec.crosses (point a) (point b) (big p.x) (big p.y) in
      if (p.y < a.y) = (p.y < b.y) then not c else if p.x < a.x && p.x < b.x then c else if a.x <= p.x && b.x <= p.x then not c else true} =
  point_def a; point_def b; big_def a.x; big_def a.y; big_def b.x; big_def b.y; big_def p.x; big_def p.y;
  let m = point a in let n = point b in let x = big p.x in let y = big p.y in
  Outline_spec.crosses_def m n x y; Outline_spec.east_of_def m n x y; Outline_spec.east_of_def n m x y;
  if (p.y < a.y) = (p.y < b.y) then ()
  else if a.y < b.y then ray (big a.x) (big b.x) (Bigint.sub (big b.y) (big a.y)) (Bigint.sub y (big a.y)) x
  else ray (big b.x) (big a.x) (Bigint.sub (big a.y) (big b.y)) (Bigint.sub y (big b.y)) x

(* {1 A box}  All corners are in it, its sides included. *)

type box = { w : int; e : int; s : int; n : int }
let[@def] corner_in (b : box) (p : corner) : bool = b.w <= p.x && p.x <= b.e && b.s <= p.y && p.y <= b.n
let[@def] rec corners_in (b : box) (l : corner list) : bool = match l with [] -> true | p :: later -> corner_in b p && corners_in b later
let[@def] rec rings_in (b : box) (l : corner list list) : bool = match l with [] -> true | r :: later -> corners_in b r && rings_in b later
let[@def] rec parts_in (b : box) (l : outline) : bool = match l with [] -> true | p :: later -> rings_in b p && parts_in b later
(* A point that is north, south, east or west of it. On the north or the east side is enough. *)
let[@def] beside (b : box) (p : corner) : bool = p.x < b.w || b.e <= p.x || p.y < b.s || b.n <= p.y

let[@def] rec last (p : corner) (l : corner list) : corner = match l with [] -> p | q :: later -> last q later
let rec (last_told @ total) (b : box) (p : {p : corner | corner_in b p}) (l : {l : corner list | corners_in b l}) : {u : unit | corner_in b (last p l) && point (last p l) === Outline_spec.last (point p) (points l)} =
  last_def p l; points_def l; Outline_spec.last_def (point p) (points l); corners_in_def b l; match l with [] -> () | q :: later -> last_told b q later
(* Along a path beside the box the ray meets an odd number of edges exactly when it is west of the box and the path ends on the other side of it. *)
let rec (beside_path @ total) (b : box) (a : {a : corner | corner_in b a}) (l : {l : corner list | corners_in b l}) (p : {p : corner | beside b p}) :
    {u : unit | Outline_spec.odd_path (point a) (points l) (big p.x) (big p.y) = (p.x < b.w && b.s <= p.y && p.y < b.n && (p.y < a.y) <> (p.y < (last a l).y))} =
  beside_def b p; corner_in_def b a; corners_in_def b l; last_def a l; points_def l; Outline_spec.odd_path_def (point a) (points l) (big p.x) (big p.y);
  match l with [] -> () | q :: later -> corner_in_def b q; counts a q p; last_told b q later; corner_in_def b (last q later); beside_path b q later p
let (beside_ring @ total) (b : box) (r : {r : corner list | corners_in b r}) (p : {p : corner | beside b p}) : {u : unit | not (Outline_spec.in_ring (points r) (big p.x) (big p.y))} =
  points_def r; corners_in_def b r; Outline_spec.in_ring_def (points r) (big p.x) (big p.y); beside_def b p;
  match r with [] -> () | a :: later -> beside_path b a later p; last_told b a later; corner_in_def b a; corner_in_def b (last a later); counts (last a later) a p
let rec (beside_part @ total) (b : box) (l : {l : corner list list | rings_in b l}) (p : {p : corner | beside b p}) : {u : unit | not (Outline_spec.in_part (point_rings l) (big p.x) (big p.y))} =
  point_rings_def l; rings_in_def b l; Outline_spec.in_part_def (point_rings l) (big p.x) (big p.y); match l with [] -> () | r :: later -> beside_ring b r p; beside_part b later p
let rec (beside_region @ total) (b : box) (l : {l : outline | parts_in b l}) (p : {p : corner | beside b p}) : {u : unit | not (Outline_spec.in_region (region l) (big p.x) (big p.y))} =
  region_def l; parts_in_def b l; Outline_spec.in_region_def (region l) (big p.x) (big p.y); match l with [] -> () | r :: later -> beside_part b r p; beside_region b later p
let (beside_told @ total) (b : box) (o : {o : outline | parts_in b o}) (p : {p : corner | beside b p}) : {u : unit | not (inside p o)} = inside_def p o; beside_region b o p

(* {1 Boxes of edges} *)

let[@def] least (a : int) (b : int) : int = if b < a then b else a
let[@def] most (a : int) (b : int) : int = if a < b then b else a
(* The two boxes have no point in common, not even a side. *)
let[@def] far (a : box) (b : box) : bool = a.e < b.w || b.e < a.w || a.n < b.s || b.n < a.s
let[@def] edge_box (e : edge) : box = { w = least e.from.x e.upto.x; e = most e.from.x e.upto.x; s = least e.from.y e.upto.y; n = most e.from.y e.upto.y }

(* Two edges that cross do so at one point: the same mean of the ends of each. [a], [b] and [c], [d] are one coordinate of the ends. *)
let (one_side @ total) (p : Bigint.t) (q : Bigint.t) (r : Bigint.t) (a : Bigint.t) (b : Bigint.t) (c : Bigint.t) (d : Bigint.t)
    (s : {s : Bigint.t | Number_spec.opposite p q && Number_spec.opposite r s && Bigint.sub p q = Bigint.sub s r
       && Bigint.sub (Bigint.mul p b) (Bigint.mul q a) = Bigint.sub (Bigint.mul s c) (Bigint.mul r d)
       && ((Bigint.( < ) a c && Bigint.( < ) a d && Bigint.( < ) b c && Bigint.( < ) b d) || (Bigint.( < ) c a && Bigint.( < ) d a && Bigint.( < ) c b && Bigint.( < ) d b))}) : {u : unit | false} =
  Number_spec.opposite_def p q; Number_spec.opposite_def r s; let m = Bigint.sub in
  product p (m c b); product q (m c a); product s (m c a); product r (m d a); product p (m a c); product q (m a c); product p (m d b); product r (m c d); product s (m c d);
  let _ : {u : unit | Bigint.mul p (m c b) = m (Bigint.mul p c) (Bigint.mul p b) && Bigint.mul q (m c a) = m (Bigint.mul q c) (Bigint.mul q a) && Bigint.mul r (m c d) = m (Bigint.mul r c) (Bigint.mul r d)
    && Bigint.mul (m p q) c = m (Bigint.mul p c) (Bigint.mul q c) && Bigint.mul (m s r) c = m (Bigint.mul s c) (Bigint.mul r c)} = () in ()
let (spread @ total) (a : Bigint.t) (b : Bigint.t) (c : Bigint.t) : {o : unit | Bigint.mul (Bigint.sub a b) c = Bigint.sub (Bigint.mul a c) (Bigint.mul b c)} = ()
(* The three factors in two other orders. *)
let (three @ total) (a : Bigint.t) (b : Bigint.t) (c : Bigint.t) : {o : unit | Bigint.mul (Bigint.mul a b) c = Bigint.mul (Bigint.mul c b) a && Bigint.mul (Bigint.mul a b) c = Bigint.mul (Bigint.mul a c) b && Bigint.mul (Bigint.mul a b) c = Bigint.mul (Bigint.mul c a) b} = ()
let (four @ total) (u : Bigint.t) (v : Bigint.t) (w : Bigint.t) (z : Bigint.t) (g : Bigint.t) (h : Bigint.t) :
    {o : unit | let p = Bigint.sub (Bigint.mul u h) (Bigint.mul v g) in let r = Bigint.sub (Bigint.mul z g) (Bigint.mul w h) in let t = Bigint.sub (Bigint.mul w v) (Bigint.mul z u) in
      Bigint.add (Bigint.mul p w) (Bigint.mul r u) = Bigint.neg (Bigint.mul t g) && Bigint.add (Bigint.mul p z) (Bigint.mul r v) = Bigint.neg (Bigint.mul t h)} =
  let x = Bigint.mul in
  spread (x u h) (x v g) w; spread (x z g) (x w h) u; spread (x w v) (x z u) g; three u h w; three v g w; three z g u;
  spread (x u h) (x v g) z; spread (x z g) (x w h) v; spread (x w v) (x z u) h; three u h z; three v g z; three w h v
let (mean @ total) (p : Bigint.t) (r : Bigint.t) (t : Bigint.t) (a : Bigint.t) (b : Bigint.t) (c : Bigint.t)
    (d : {d : Bigint.t | Bigint.add (Bigint.mul p (Bigint.sub b a)) (Bigint.mul r (Bigint.sub d c)) = Bigint.neg (Bigint.mul t (Bigint.sub a c))}) :
    {o : unit | Bigint.sub (Bigint.mul p b) (Bigint.mul (Bigint.sub p t) a) = Bigint.sub (Bigint.mul (Bigint.add r t) c) (Bigint.mul r d)} =
  spread b a p; spread d c r; spread a c t; spread p t a; spread r (Bigint.neg t) c; let _ : {u : unit | Bigint.sub r (Bigint.neg t) = Bigint.add r t && Bigint.mul (Bigint.neg t) c = Bigint.neg (Bigint.mul t c)} = () in ()
let (turned @ total) (ax : Bigint.t) (ay : Bigint.t) (bx : Bigint.t) (by_ : Bigint.t) (cx : Bigint.t) (cy : Bigint.t) (dx : Bigint.t) (dy : Bigint.t) :
    {o : unit | let m = Bigint.sub in let u = m dx cx in let v = m dy cy in let w = m bx ax in let z = m by_ ay in let g = m ax cx in let h = m ay cy in
      Number_spec.turn bx by_ cx cy dx dy = m (Number_spec.turn ax ay cx cy dx dy) (m (Bigint.mul w v) (Bigint.mul z u)) && Number_spec.turn ax ay cx cy dx dy = m (Bigint.mul u h) (Bigint.mul v g)} =
  Number_spec.turn_def ax ay cx cy dx dy; Number_spec.turn_def bx by_ cx cy dx dy
let (turns @ total) (ax : Bigint.t) (ay : Bigint.t) (bx : Bigint.t) (by_ : Bigint.t) (cx : Bigint.t) (cy : Bigint.t) (dx : Bigint.t) (dy : Bigint.t) :
    {t : Bigint.t | let p = Number_spec.turn ax ay cx cy dx dy in let r = Number_spec.turn cx cy ax ay bx by_ in let m = Bigint.sub in
      Number_spec.turn bx by_ cx cy dx dy = m p t && Number_spec.turn dx dy ax ay bx by_ = Bigint.add r t
      && Bigint.add (Bigint.mul p (m bx ax)) (Bigint.mul r (m dx cx)) = Bigint.neg (Bigint.mul t (m ax cx)) && Bigint.add (Bigint.mul p (m by_ ay)) (Bigint.mul r (m dy cy)) = Bigint.neg (Bigint.mul t (m ay cy))} =
  let m = Bigint.sub in let u = m dx cx in let v = m dy cy in let w = m bx ax in let z = m by_ ay in let g = m ax cx in let h = m ay cy in
  turned ax ay bx by_ cx cy dx dy; turned cx cy dx dy ax ay bx by_; four u v w z g h;
  let r = m (Bigint.mul z g) (Bigint.mul w h) in let t = m (Bigint.mul w v) (Bigint.mul z u) in
  let _ : {o : unit | m (Bigint.mul w (m cy ay)) (Bigint.mul z (m cx ax)) = r && m (Bigint.mul u z) (Bigint.mul v w) = Bigint.neg t} = () in t
(* One coordinate of the ends keeps the two edges apart. *)
let (no_cross @ total) (p : Bigint.t) (r : Bigint.t) (t : {t : Bigint.t | Number_spec.opposite p (Bigint.sub p t) && Number_spec.opposite r (Bigint.add r t)}) (a : Bigint.t) (b : Bigint.t) (c : Bigint.t)
    (d : {d : Bigint.t | Bigint.add (Bigint.mul p (Bigint.sub b a)) (Bigint.mul r (Bigint.sub d c)) = Bigint.neg (Bigint.mul t (Bigint.sub a c))
       && ((Bigint.( < ) a c && Bigint.( < ) a d && Bigint.( < ) b c && Bigint.( < ) b d) || (Bigint.( < ) c a && Bigint.( < ) d a && Bigint.( < ) c b && Bigint.( < ) d b))}) : {u : unit | false} =
  mean p r t a b c d; one_side p (Bigint.sub p t) r a b c d (Bigint.add r t)
let (far_cross @ total) (e : edge) (f : {f : edge | far (edge_box e) (edge_box f)}) : {u : unit | not (cross e f)} =
  cross_def e f; far_def (edge_box e) (edge_box f); edge_box_def e; edge_box_def f; let l = least_def in let m = most_def in
  let a = e.from in let b = e.upto in let c = f.from in let d = f.upto in
  l a.x b.x; m a.x b.x; l a.y b.y; m a.y b.y; l c.x d.x; m c.x d.x; l c.y d.y; m c.y d.y;
  let ax = big a.x in let ay = big a.y in let bx = big b.x in let by_ = big b.y in let cx = big c.x in let cy = big c.y in let dx = big d.x in let dy = big d.y in
  big_def a.x; big_def a.y; big_def b.x; big_def b.y; big_def c.x; big_def c.y; big_def d.x; big_def d.y;
  Number_spec.crossing_def ax ay bx by_ cx cy dx dy;
  if cross e f then begin
    let t = turns ax ay bx by_ cx cy dx dy in let p = Number_spec.turn ax ay cx cy dx dy in let r = Number_spec.turn cx cy ax ay bx by_ in
    if (edge_box e).e < (edge_box f).w || (edge_box f).e < (edge_box e).w then no_cross p r t ax bx cx dx else no_cross p r t ay by_ cy dy end else ()
let (on_box @ total) (p : corner) (e : edge) : {u : unit | not (on_edge p e) || corner_in (edge_box e) p} =
  on_edge_def p e; edge_box_def e; corner_in_def (edge_box e) p; least_def e.from.x e.upto.x; most_def e.from.x e.upto.x; least_def e.from.y e.upto.y; most_def e.from.y e.upto.y;
  big_def p.x; big_def p.y; big_def e.from.x; big_def e.from.y; big_def e.upto.x; big_def e.upto.y; let x = big p.x in let y = big p.y in
  Number_spec.on_side_def x y (big e.from.x) (big e.from.y) (big e.upto.x) (big e.upto.y); Number_spec.between_def (big e.from.x) x (big e.upto.x); Number_spec.between_def (big e.from.y) y (big e.upto.y)
let (far_meet @ total) (e : edge) (f : {f : edge | far (edge_box e) (edge_box f)}) : {u : unit | not (meet e f)} =
  meet_def e f; far_cross e f; on_box e.from f; on_box e.upto f; on_box f.from e; on_box f.upto e; far_def (edge_box e) (edge_box f); edge_box_def e; edge_box_def f;
  let i = corner_in_def in i (edge_box f) e.from; i (edge_box f) e.upto; i (edge_box e) f.from; i (edge_box e) f.upto;
  let l = least_def in let m = most_def in l e.from.x e.upto.x; m e.from.x e.upto.x; l e.from.y e.upto.y; m e.from.y e.upto.y; l f.from.x f.upto.x; m f.from.x f.upto.x; l f.from.y f.upto.y; m f.from.y f.upto.y

(* {1 Edges of an outline in a box} *)

let[@def] rec edges_in (b : box) (l : edge list) : bool = match l with [] -> true | e :: later -> corner_in b e.from && corner_in b e.upto && edges_in b later
let rec (path_edges @ total) (b : box) (first : {p : corner | corner_in b p}) (p : {p : corner | corner_in b p}) (l : {l : corner list | corners_in b l}) (rest : {r : edge list | edges_in b r}) : {u : unit | edges_in b (edges_on first p l rest)} =
  edges_on_def first p l rest; edges_in_def b (edges_on first p l rest); corners_in_def b l; match l with [] -> () | q :: later -> path_edges b first q later rest
let rec (part_in @ total) (b : box) (l : {l : corner list list | rings_in b l}) (rest : {r : edge list | edges_in b r}) : {u : unit | edges_in b (part_edges l rest)} =
  part_edges_def l rest; rings_in_def b l;
  match l with [] -> () | r :: later -> part_in b later rest; ring_edges_def r (part_edges later rest); corners_in_def b r; (match r with [] -> () | p :: more -> path_edges b p p more (part_edges later rest))
let rec (outline_in @ total) (b : box) (l : {l : outline | parts_in b l}) (rest : {r : edge list | edges_in b r}) : {u : unit | edges_in b (edges l rest)} =
  edges_def l rest; parts_in_def b l; match l with [] -> () | p :: later -> outline_in b later rest; part_in b p (edges later rest)

let (far_edges @ total) (a : box) (b : {b : box | far a b}) (e : {e : edge | corner_in a e.from && corner_in a e.upto}) (f : {f : edge | corner_in b f.from && corner_in b f.upto}) : {u : unit | far (edge_box e) (edge_box f)} =
  far_def a b; far_def (edge_box e) (edge_box f); edge_box_def e; edge_box_def f; let i = corner_in_def in i a e.from; i a e.upto; i b f.from; i b f.upto;
  let l = least_def in let m = most_def in l e.from.x e.upto.x; m e.from.x e.upto.x; l e.from.y e.upto.y; m e.from.y e.upto.y; l f.from.x f.upto.x; m f.from.x f.upto.x; l f.from.y f.upto.y; m f.from.y f.upto.y
let rec (far_one @ total) (a : box) (b : {b : box | far a b}) (e : {e : edge | corner_in a e.from && corner_in a e.upto}) (m : {m : edge list | edges_in b m}) : {u : unit | not (meets_some e m)} =
  meets_some_def e m; edges_in_def b m; match m with [] -> () | f :: later -> far_edges a b e f; far_meet e f; far_one a b e later
let rec (far_all @ total) (a : box) (b : {b : box | far a b}) (l : {l : edge list | edges_in a l}) (m : {m : edge list | edges_in b m}) : {u : unit | not (some_meet l m)} =
  some_meet_def l m; edges_in_def a l; match l with [] -> () | e :: later -> far_one a b e m; far_all a b later m
let rec (far_inside @ total) (a : box) (b : {b : box | far a b || far b a}) (l : {l : edge list | edges_in a l}) (o : {o : outline | parts_in b o}) : {u : unit | not (some_inside l o)} =
  some_inside_def l o; edges_in_def a l;
  match l with [] -> () | e :: later -> far_def a b; far_def b a; corner_in_def a e.from; beside_def b e.from; beside_told b o e.from; far_inside a b later o
let (far_touch @ total) (a : box) (b : {b : box | far a b}) (o : {o : outline | parts_in a o}) (r : {r : outline | parts_in b r}) : {u : unit | not (touch o r)} =
  touch_def o r; edges_in_def a []; edges_in_def b []; outline_in a o []; outline_in b r []; let l = edges o [] in let m = edges r [] in far_all a b l m; far_inside a b l r; far_inside b a m o

(* {1 No shared area} *)

(* The box of area_spec.ml is in this one. *)
let[@def] fits_in (b : box) (q : Area_spec.box) : bool =
  match q with Area_spec.Nothing -> true | Area_spec.Box (w, e, s, n) -> Bigint.( <= ) (big b.w) w && Bigint.( <= ) e (big b.e) && Bigint.( <= ) (big b.s) s && Bigint.( <= ) n (big b.n)
let rec (ring_fits @ total) (b : box) (l : {l : corner list | corners_in b l}) (q : {q : Area_spec.box | fits_in b q}) : {u : unit | fits_in b (Area_spec.ring_box (area_ring l) q)} =
  area_ring_def l; corners_in_def b l; Area_spec.ring_box_def (area_ring l) q;
  match l with [] -> () | p :: later ->
    ring_fits b later q; let r = Area_spec.ring_box (area_ring later) q in area_corner_def p; corner_in_def b p; Area_spec.with_corner_def (area_corner p) r; fits_in_def b r; fits_in_def b (Area_spec.with_corner (area_corner p) r);
    big_def b.w; big_def b.e; big_def b.s; big_def b.n; big_def p.x; big_def p.y;
    (match r with Area_spec.Nothing -> () | Area_spec.Box (w, e, s, n) -> Area_spec.least_def (big p.x) w; Area_spec.most_def (big p.x) e; Area_spec.least_def (big p.y) s; Area_spec.most_def (big p.y) n)
let rec (part_fits @ total) (b : box) (l : {l : corner list list | rings_in b l}) (q : {q : Area_spec.box | fits_in b q}) : {u : unit | fits_in b (Area_spec.part_box (area_part l) q)} =
  area_part_def l; rings_in_def b l; Area_spec.part_box_def (area_part l) q; match l with [] -> () | r :: later -> part_fits b later q; ring_fits b r (Area_spec.part_box (area_part later) q)
let rec (shape_fits @ total) (b : box) (l : {l : outline | parts_in b l}) (q : {q : Area_spec.box | fits_in b q}) : {u : unit | fits_in b (Area_spec.shape_box (area_shape l) q)} =
  area_shape_def l; parts_in_def b l; Area_spec.shape_box_def (area_shape l) q; match l with [] -> () | r :: later -> shape_fits b later q; part_fits b r (Area_spec.shape_box (area_shape later) q)
(* The two boxes share no area: they can have a side in common. *)
let[@def] parted (a : box) (b : box) : bool = a.e <= b.w || b.e <= a.w || a.n <= b.s || b.n <= a.s
let rec (none_near @ total) (a : box) (b : {b : box | parted a b}) (q : {q : Area_spec.box | fits_in a q}) (l : {l : outline | parts_in b l}) : {u : unit | Area_spec.near q (area_shape l) === []} =
  area_shape_def l; parts_in_def b l; Area_spec.near_def q (area_shape l);
  match l with [] -> () | p :: later ->
    none_near a b q later; fits_in_def b Area_spec.Nothing; part_fits b p Area_spec.Nothing; let r = Area_spec.part_box (area_part p) Area_spec.Nothing in
    Area_spec.apart_def q r; fits_in_def a q; fits_in_def b r; parted_def a b; big_def a.w; big_def a.e; big_def a.s; big_def a.n; big_def b.w; big_def b.e; big_def b.s; big_def b.n
let rec (none_near_nothing @ total) (l : Area_spec.corner list list list) : {u : unit | Area_spec.near Area_spec.Nothing l === []} =
  Area_spec.near_def Area_spec.Nothing l; match l with [] -> () | p :: later -> Area_spec.apart_def Area_spec.Nothing (Area_spec.part_box p Area_spec.Nothing); none_near_nothing later
let (parted_told @ total) (a : box) (b : {b : box | parted a b}) (o : {o : outline | parts_in a o}) (r : {r : outline | parts_in b r}) : {u : unit | shared o r === nothing ()} =
  let u = units () in let l = area_shape o in let m = area_shape r in shared_def o r; Area_spec.shared_def Area_spec.Degrees u l m; fits_in_def a Area_spec.Nothing; shape_fits a o Area_spec.Nothing;
  none_near a b (Area_spec.shape_box l Area_spec.Nothing) r; Area_spec.shape_box_def [] Area_spec.Nothing; none_near_nothing l; Area_spec.zero_def (); nothing_def (); fit_def (nothing ())
