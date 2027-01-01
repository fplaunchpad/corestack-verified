(* Touching and distance, section 2 of the rule, for the words `touches` and `distance` of shape_spec.ml and for scales above 0: touching is distance 0, and it is
   the same on the flat map as in degrees. Both words ask `overlap` first, so these laws do not say that `overlap` is right. That `touches` is having a point in
   common, and `distance` the smallest distance between two points, is not proved for whole shapes. *)
open Bigint
open Shape_spec
open Plain_shapes
open Shape_laws

(* {1 Two sides on the flat map} *)

let (sign_kept @ total) (m : {m : t | 0Z < m}) (t : t) : {u : unit | (m * t < 0Z) === (t < 0Z) && (0Z < m * t) === (0Z < t) && (m * t = 0Z) === (t = 0Z)} = ()
let (order_kept @ total) (m : {m : t | 0Z < m}) (a : t) (b : t) : {u : unit | (m * a <= m * b) === (a <= b)} = ()
let (turn_scaled @ total) (k : t) (l : t) (px : t) (py : t) (ax : t) (ay : t) (bx : t) (by_ : t) :
    {u : unit | Number_spec.turn (k * px) (l * py) (k * ax) (l * ay) (k * bx) (l * by_) = k * l * Number_spec.turn px py ax ay bx by_} =
  ghost_ (Number_spec.turn_def (k * px) (l * py) (k * ax) (l * ay) (k * bx) (l * by_); Number_spec.turn_def px py ax ay bx by_;
  (let d = bx - ax in let e = py - ay in let f = by_ - ay in let g = px - ax in
    let _ : {u : unit | (k * d) * (l * e) = k * l * (d * e)} = () in let _ : {u : unit | (l * f) * (k * g) = k * l * (f * g)} = () in ()))
let (between_scaled @ total) (k : {k : t | 0Z < k}) (a : t) (v : t) (b : t) : {u : unit | Number_spec.between (k * a) (k * v) (k * b) === Number_spec.between a v b} =
  ghost_ (Number_spec.between_def (k * a) (k * v) (k * b); Number_spec.between_def a v b; order_kept k a v; order_kept k v b; order_kept k b v; order_kept k v a)
let (opposite_scaled @ total) (m : {m : t | 0Z < m}) (p : t) (q : t) : {u : unit | Number_spec.opposite (m * p) (m * q) === Number_spec.opposite p q} =
  ghost_ (Number_spec.opposite_def (m * p) (m * q); Number_spec.opposite_def p q; sign_kept m p; sign_kept m q)
let (on_scaled @ total) (k : {k : scales | 0Z < k.east && 0Z < k.north}) (c : corner) (s : side) :
    {u : unit | lies_on { x = k.east * c.x; y = k.north * c.y } (on_the_map k s) === lies_on c s} =
  ghost_ (let d = { x = k.east * c.x; y = k.north * c.y } in let r = on_the_map k s in
  on_the_map_def k s; lies_on_def d r; lies_on_def c s; Number_spec.on_side_def d.x d.y r.a.x r.a.y r.b.x r.b.y; Number_spec.on_side_def c.x c.y s.a.x s.a.y s.b.x s.b.y;
  turn_scaled k.east k.north c.x c.y s.a.x s.a.y s.b.x s.b.y; sign_kept (k.east * k.north) (Number_spec.turn c.x c.y s.a.x s.a.y s.b.x s.b.y);
  between_scaled k.east s.a.x c.x s.b.x; between_scaled k.north s.a.y c.y s.b.y)
let (crosses_scaled @ total) (k : {k : scales | 0Z < k.east && 0Z < k.north}) (s : side) (r : side) : {u : unit | crosses (on_the_map k s) (on_the_map k r) === crosses s r} =
  ghost_ (let s' = on_the_map k s in let r' = on_the_map k r in let m = k.east * k.north in
  on_the_map_def k s; on_the_map_def k r; crosses_def s' r'; crosses_def s r;
  Number_spec.crossing_def s'.a.x s'.a.y s'.b.x s'.b.y r'.a.x r'.a.y r'.b.x r'.b.y; Number_spec.crossing_def s.a.x s.a.y s.b.x s.b.y r.a.x r.a.y r.b.x r.b.y;
  turn_scaled k.east k.north s.a.x s.a.y r.a.x r.a.y r.b.x r.b.y; turn_scaled k.east k.north s.b.x s.b.y r.a.x r.a.y r.b.x r.b.y;
  turn_scaled k.east k.north r.a.x r.a.y s.a.x s.a.y s.b.x s.b.y; turn_scaled k.east k.north r.b.x r.b.y s.a.x s.a.y s.b.x s.b.y;
  opposite_scaled m (Number_spec.turn s.a.x s.a.y r.a.x r.a.y r.b.x r.b.y) (Number_spec.turn s.b.x s.b.y r.a.x r.a.y r.b.x r.b.y);
  opposite_scaled m (Number_spec.turn r.a.x r.a.y s.a.x s.a.y s.b.x s.b.y) (Number_spec.turn r.b.x r.b.y s.a.x s.a.y s.b.x s.b.y))

(* Two sides have a point in common on the flat map exactly when they have one as they stand. *)
let (touch_scaled @ total) (k : {k : scales | 0Z < k.east && 0Z < k.north}) (s : side) (r : side) : {u : unit | shares_point (on_the_map k s) (on_the_map k r) === shares_point s r} =
  ghost_ (shares_point_def s r; shares_point_def (on_the_map k s) (on_the_map k r); crosses_scaled k s r; on_the_map_def k s; on_the_map_def k r;
  on_scaled k s.a r; on_scaled k s.b r; on_scaled k r.a s; on_scaled k r.b s)

(* {1 Two shapes on the flat map}  Each corner is put on the map, and the rest is done as it stands. *)

let[@def] rec run_map (k : scales) (r : run) : run = match r with [] -> [] | p :: rest -> flat_corner k p :: run_map k rest
let[@def] rec runs_map (k : scales) (l : runs) : runs = match l with [] -> [] | r :: rest -> run_map k r :: runs_map k rest
let[@def] rec outline_map (k : scales) (o : outline) : outline = match o with [] -> [] | l :: rest -> runs_map k l :: outline_map k rest
let[@def] shape_map (k : scales) (s : shape) : shape = match s with Line l -> Line (runs_map k l) | Outline o -> Outline (outline_map k o)

let[@def] side_map (k : scales) (s : side) : side = { a = flat_corner k s.a; b = flat_corner k s.b }
let (side_map_is @ total) (k : scales) (s : side) : {u : unit | side_map k s === on_the_map k s} =
  ghost_ (side_map_def k s; on_the_map_def k s; flat_corner_def k s.a; flat_corner_def k s.b)
let rec (flat_append @ total) (k : scales) (l : side list) (m : side list) : {u : unit | flat k (append l m) === append (flat k l) (flat k m)} =
  ghost_ (append_def l m; flat_def k l; append_def (flat k l) (flat k m); flat_def k (append l m); match l with [] -> () | _ :: rest -> flat_append k rest m)
let rec (around_map @ total) (k : scales) (first : corner) (p : corner) (rest : run) :
    {u : unit | around (flat_corner k first) (flat_corner k p) (run_map k rest) === flat k (around first p rest)} =
  ghost_ (around_def first p rest; run_map_def k rest; around_def (flat_corner k first) (flat_corner k p) (run_map k rest); flat_def k (around first p rest);
  match rest with [] -> flat_def k [] | q :: later -> around_map k first q later)
let (ring_map @ total) (k : scales) (r : run) : {u : unit | ring_sides (run_map k r) === flat k (ring_sides r)} =
  ghost_ (ring_sides_def r; run_map_def k r; ring_sides_def (run_map k r); flat_def k []; match r with [] -> () | p :: rest -> around_map k p p rest)
let rec (part_map @ total) (k : scales) (l : runs) : {u : unit | part_sides (runs_map k l) === flat k (part_sides l)} =
  ghost_ (part_sides_def l; runs_map_def k l; part_sides_def (runs_map k l); flat_def k []; match l with [] -> () | r :: rest -> ring_map k r; part_map k rest; flat_append k (ring_sides r) (part_sides rest))
let rec (outline_sides_map @ total) (k : scales) (o : outline) : {u : unit | outline_sides (outline_map k o) === flat k (outline_sides o)} =
  ghost_ (outline_sides_def o; outline_map_def k o; outline_sides_def (outline_map k o); flat_def k []; match o with [] -> () | l :: rest -> part_map k l; outline_sides_map k rest; flat_append k (part_sides l) (outline_sides rest))
let rec (along_map @ total) (k : scales) (p : corner) (rest : run) : {u : unit | along (flat_corner k p) (run_map k rest) === flat k (along p rest)} =
  ghost_ (along_def p rest; run_map_def k rest; along_def (flat_corner k p) (run_map k rest); flat_def k (along p rest); match rest with [] -> () | q :: later -> along_map k q later)
let (run_sides_map @ total) (k : scales) (r : run) : {u : unit | run_sides (run_map k r) === flat k (run_sides r)} =
  ghost_ (run_sides_def r; run_map_def k r; run_sides_def (run_map k r); flat_def k (run_sides r); flat_def k [];
  match r with [] -> () | p :: rest -> run_map_def k rest; along_map k p rest)
let rec (line_map @ total) (k : scales) (l : runs) : {u : unit | line_sides (runs_map k l) === flat k (line_sides l)} =
  ghost_ (line_sides_def l; runs_map_def k l; line_sides_def (runs_map k l); flat_def k []; match l with [] -> () | r :: rest -> run_sides_map k r; line_map k rest; flat_append k (run_sides r) (line_sides rest))
let (shape_sides_map @ total) (k : scales) (s : shape) : {u : unit | shape_sides (shape_map k s) === flat k (shape_sides s)} =
  ghost_ (shape_map_def k s; shape_sides_def s; shape_sides_def (shape_map k s); match s with Line l -> line_map k l | Outline o -> outline_sides_map k o)

(* A corner is in an outline on the map exactly when it is as they stand. *)
let (ray_scaled @ total) (k : {k : scales | 0Z < k.east && 0Z < k.north}) (p : corner) (s : side) : {u : unit | ray_meets (flat_corner k p) (side_map k s) === ray_meets p s} =
  ghost_ (let q = flat_corner k p in let r = side_map k s in side_map_def k s; flat_corner_def k p; flat_corner_def k s.a; flat_corner_def k s.b; ray_meets_def q r; ray_meets_def p s;
  Number_spec.ray_meets_def q.x q.y r.a.x r.a.y r.b.x r.b.y; Number_spec.ray_meets_def p.x p.y s.a.x s.a.y s.b.x s.b.y;
  turn_scaled k.east k.north p.x p.y s.a.x s.a.y s.b.x s.b.y; sign_kept (k.east * k.north) (Number_spec.turn p.x p.y s.a.x s.a.y s.b.x s.b.y);
  order_kept k.north s.b.y p.y; order_kept k.north s.a.y p.y)
let (border_scaled @ total) (k : {k : scales | 0Z < k.east && 0Z < k.north}) (p : corner) (s : side) : {u : unit | on_side (flat_corner k p) (side_map k s) === on_side p s} =
  ghost_ (let q = flat_corner k p in let r = side_map k s in flat_corner_def k p; side_map_is k s; on_scaled k p s;
  on_side_def q r; on_side_def p s; lies_on_def q r; lies_on_def p s)
let rec (odd_scaled @ total) (k : {k : scales | 0Z < k.east && 0Z < k.north}) (p : corner) (l : side list) :
    {u : unit | odd_crossings (flat_corner k p) (flat k l) === odd_crossings p l && on_border (flat_corner k p) (flat k l) === on_border p l} =
  ghost_ (let q = flat_corner k p in let m = flat k l in flat_def k l; odd_crossings_def q m; odd_crossings_def p l; on_border_def q m; on_border_def p l;
  match l with [] -> () | s :: rest -> side_map_def k s; ray_scaled k p s; border_scaled k p s; odd_scaled k p rest)
let rec (rings_scaled @ total) (k : {k : scales | 0Z < k.east && 0Z < k.north}) (p : corner) (l : runs) : {u : unit | in_odd_rings (flat_corner k p) (runs_map k l) === in_odd_rings p l} =
  ghost_ (let q = flat_corner k p in runs_map_def k l; in_odd_rings_def q (runs_map k l); in_odd_rings_def p l;
  match l with [] -> () | r :: rest -> in_ring_def q (run_map k r); in_ring_def p r; ring_map k r; odd_scaled k p (ring_sides r); rings_scaled k p rest)
let rec (inside_scaled @ total) (k : {k : scales | 0Z < k.east && 0Z < k.north}) (p : corner) (o : outline) : {u : unit | inside (flat_corner k p) (outline_map k o) === inside p o} =
  ghost_ (let q = flat_corner k p in outline_map_def k o; inside_def q (outline_map k o); inside_def p o;
  match o with [] -> () | l :: rest -> in_part_def q (runs_map k l); in_part_def p l; part_map k l; odd_scaled k p (part_sides l); rings_scaled k p l; inside_scaled k p rest)
let rec (run_inside_scaled @ total) (k : {k : scales | 0Z < k.east && 0Z < k.north}) (r : run) (o : outline) : {u : unit | run_inside (run_map k r) (outline_map k o) === run_inside r o} =
  ghost_ (run_map_def k r; run_inside_def (run_map k r) (outline_map k o); run_inside_def r o; match r with [] -> () | p :: rest -> inside_scaled k p o; run_inside_scaled k rest o)
let rec (runs_inside_scaled @ total) (k : {k : scales | 0Z < k.east && 0Z < k.north}) (l : runs) (o : outline) : {u : unit | runs_inside (runs_map k l) (outline_map k o) === runs_inside l o} =
  ghost_ (runs_map_def k l; runs_inside_def (runs_map k l) (outline_map k o); runs_inside_def l o; match l with [] -> () | r :: rest -> run_inside_scaled k r o; runs_inside_scaled k rest o)
let rec (outline_inside_scaled @ total) (k : {k : scales | 0Z < k.east && 0Z < k.north}) (l : outline) (o : outline) : {u : unit | outline_inside (outline_map k l) (outline_map k o) === outline_inside l o} =
  ghost_ (outline_map_def k l; outline_inside_def (outline_map k l) (outline_map k o); outline_inside_def l o; match l with [] -> () | p :: rest -> runs_inside_scaled k p o; outline_inside_scaled k rest o)
let (overlap_scaled @ total) (k : {k : scales | 0Z < k.east && 0Z < k.north}) (body : outline) (s : shape) : {u : unit | overlap (outline_map k body) (shape_map k s) === overlap body s} =
  ghost_ (shape_map_def k s; overlap_def (outline_map k body) (shape_map k s); overlap_def body s;
  match s with Line l -> runs_inside_scaled k l body | Outline o -> outline_inside_scaled k o body; outline_inside_scaled k body o)

let (touches_side_scaled @ total) (k : {k : scales | 0Z < k.east && 0Z < k.north}) (s : side) (r : side) : {u : unit | touches_side (side_map k s) (side_map k r) === touches_side s r} =
  ghost_ (side_map_is k s; side_map_is k r; touch_scaled k s r; sides_touch s r; sides_touch (side_map k s) (side_map k r))
let rec (touches_one_scaled @ total) (k : {k : scales | 0Z < k.east && 0Z < k.north}) (s : side) (m : side list) : {u : unit | touches_one (side_map k s) (flat k m) === touches_one s m} =
  ghost_ (flat_def k m; touches_one_def (side_map k s) (flat k m); touches_one_def s m; match m with [] -> () | r :: rest -> side_map_def k r; touches_side_scaled k s r; touches_one_scaled k s rest)
let rec (touches_any_scaled @ total) (k : {k : scales | 0Z < k.east && 0Z < k.north}) (l : side list) (m : side list) : {u : unit | touches_any (flat k l) (flat k m) === touches_any l m} =
  ghost_ (flat_def k l; touches_any_def (flat k l) (flat k m); touches_any_def l m; match l with [] -> () | s :: rest -> side_map_def k s; touches_one_scaled k s m; touches_any_scaled k rest m)
(* A body and a line or an outline touch on the flat map exactly when they touch as they stand. *)
let (shapes_scaled @ total) (k : {k : scales | 0Z < k.east && 0Z < k.north}) (body : outline) (s : shape) : {u : unit | touches (outline_map k body) (shape_map k s) === touches body s} =
  ghost_ (touches_def (outline_map k body) (shape_map k s); touches_def body s; overlap_scaled k body s; outline_sides_map k body; shape_sides_map k s;
  touches_any_scaled k (outline_sides body) (shape_sides s))

(* {1 Two sides at distance 0} *)

let (square_zero @ total) (x : t) (y : t) : {u : unit | (Number_spec.square x y = 0Z) === (x = 0Z && y = 0Z)} =
  ghost_ (Number_spec.square_def x y; (let _ : {u : unit | 0Z <= x * x && (x * x = 0Z) === (x = 0Z)} = () in let _ : {u : unit | 0Z <= y * y && (y * y = 0Z) === (y = 0Z)} = () in ()))
(* For a point on the line through both ends, where its foot is says whether it lies between them: [d], [e] is the way from the first end to the second, and
   [g], [h] the way to the point. *)
let (foot_between @ total) (d : t) (e : t) (g : t) (h : {h : t | d * h = e * g}) :
    {u : unit | let v = g * d + h * e in let l = d * d + e * e in
      (((0Z <= g && g <= d) || (d <= g && g <= 0Z)) && ((0Z <= h && h <= e) || (e <= h && h <= 0Z))) === (if v <= 0Z then g = 0Z && h = 0Z else if l <= v then g = d && h = e else true)} = ()
let (end_zero @ total) (c : corner) (s : side) : {u : unit | ((end_square c s).above = 0Z) === lies_on c s} =
  ghost_ (end_square_def c s; lies_on_def c s; Number_spec.off_above_def c.x c.y s.a.x s.a.y s.b.x s.b.y; Number_spec.on_side_def c.x c.y s.a.x s.a.y s.b.x s.b.y;
  Number_spec.between_def s.a.x c.x s.b.x; Number_spec.between_def s.a.y c.y s.b.y;
  let d = s.b.x - s.a.x in let e = s.b.y - s.a.y in let g = c.x - s.a.x in let h = c.y - s.a.y in
  Number_spec.along_def c.x c.y s.a.x s.a.y s.b.x s.b.y; Number_spec.turn_def c.x c.y s.a.x s.a.y s.b.x s.b.y; Number_spec.square_def d e;
  square_zero g h; square_zero (c.x - s.b.x) (c.y - s.b.y);
  let n = Number_spec.turn c.x c.y s.a.x s.a.y s.b.x s.b.y in
  (let _ : {u : unit | (n * n = 0Z) === (n = 0Z)} = () in ());
  if n = 0Z then foot_between d e g h else ())

(* One square is 0 exactly when the sides have a point in common. *)
let (apart_zero @ total) (s : side) (r : side) : {u : unit | ((apart s r).above = 0Z) === shares_point s r} =
  ghost_ (let d = apart s r in
  apart_is s r; apart_says_def s r d; shares_point_def s r; is_square_def d;
  end_zero s.a r; end_zero s.b r; end_zero r.a s; end_zero r.b s;
  to_side_is s.a r; to_side_is s.b r; to_side_is r.a s; to_side_is r.b s;
  let a = end_square s.a r in let b = end_square s.b r in let c = end_square r.a s in let e = end_square r.b s in
  is_square_def a; is_square_def b; is_square_def c; is_square_def e;
  at_least_def a d; at_least_def b d; at_least_def c d; at_least_def e d)

(* {1 Two shapes} *)

let (no_touch_any_or @ total) (l : side list) (m : side list) (i : t) (j : t) :
    {u : unit | touches_any l m || (match item l i, item m j with Some s, Some r -> not (shares_point s r) | _ -> true)} = if touches_any l m then () else no_touch_any l m i j

(* A body and a line or an outline touch exactly when their distance is 0. *)
let (touch_is_zero @ total) (k : {k : scales | 0Z < k.east && 0Z < k.north}) (body : outline) (s : shape) :
    {u : unit | touches body s === (match distance k body s with Some d -> d.above = 0Z | None -> false)} =
  ghost_ (touches_def body s; distance_def k body s;
  if overlap body s then ()
  else begin
    let l = outline_sides body in let m = shape_sides s in let none : square option = None in
    good_def none; let d = smallest (flat k l) (flat k m) None in good_def d;
    (* the pair that the distance is that of *)
    let w = smallest_is (flat k l) (flat k m) None in
    flat_item k l w.i1; flat_item k m w.i2; no_touch_any_or l m w.i1 w.i2;
    (match item l w.i1, item m w.i2 with Some a, Some b -> touch_scaled k a b; apart_zero (on_the_map k a) (on_the_map k b) | _ -> ());
    (* a pair that touches *)
    let z = touch_any l m in
    flat_item k l z.i1; flat_item k m z.i2; smallest_least (flat k l) (flat k m) None z.i1 z.i2;
    (match item l z.i1, item m z.i2, d with
     | Some a, Some b, Some d ->
       let e = apart (on_the_map k a) (on_the_map k b) in
       touch_scaled k a b; apart_zero (on_the_map k a) (on_the_map k b); apart_square (on_the_map k a) (on_the_map k b); is_square_def e; is_square_def d; at_least_def e d
     | _ -> ())
  end)

(* {1 What is given out}  Shapes that touch are given 0 mm. The converse is false: a distance below half a millimetre is given as 0 too. *)

let (zero_root @ total) (d : {d : t | 0Z < d}) : {u : unit | nearest_root 0Z d = 0Z} =
  ghost_ (nearest_root_def 0Z d; root_def 0Z; root_between_def 0Z 0Z 1Z)
let (touch_given @ total) (k : {k : scales | 0Z < k.east && 0Z < k.north}) (unit : {u : t | 0Z < u}) (body : outline) (s : {s : shape | touches body s}) :
    {u : unit | match distance k body s with Some d -> millimetres unit d = 0Z | None -> false} =
  ghost_ (touch_is_zero k body s; let _ = distance_told k body s in good_def (distance k body s);
  match distance k body s with
  | Some d -> is_square_def d; millimetres_def unit d; (let _ : {u : unit | 0Z < d.below * (unit * unit)} = () in ()); zero_root (d.below * (unit * unit))
  | None -> ())

(* The square that goes with a match is that of the distance from the body to its shape. *)
let[@def] is_far (k : scales) (body : outline) (m : Rule_spec.match_ option) : bool @ ghost = ghost_ (match m with Some m -> distance k body m.feature.shape === Some m.far | None -> true)
let rec (match_far @ total) (k : scales) (u : t) (limit : t) (pick : Rule_spec.pick) (unnamed : Rule_spec.unnamed) (body : outline) (i : t) (l : Rule_spec.feature list)
    (best : {m : Rule_spec.match_ option | is_far k body m}) : {v : unit | is_far k body (Rule_spec.match_from k u limit pick unnamed body i l best)} =
  ghost_ (Rule_spec.match_from_def k u limit pick unnamed body i l best;
  match l with
  | [] -> ()
  | f :: rest ->
    let next = (if not (Rule_spec.counts unnamed f) then best
      else match distance k body f.shape with None -> best | Some d -> if within limit u d && Rule_spec.better pick best d then Some { Rule_spec.index = i; feature = f; far = d } else best) in
    is_far_def k body next; is_far_def k body best; match_far k u limit pick unnamed body (i + 1Z) rest next)
(* Section 4: a river or canal that matches and touches the body has the distance 0. *)
let (match_given @ total) (k : {k : scales | 0Z < k.east && 0Z < k.north}) (u : {u : t | 0Z < u}) (limit : t) (partial : Rule_spec.partial) (pick : Rule_spec.pick) (unnamed : Rule_spec.unnamed)
    (rivers : Rule_spec.features) (canals : Rule_spec.features) (body : outline) :
    {v : unit | match Question_spec.type_of k u limit partial pick unnamed rivers canals body with River m | Canal m -> not (touches body m.feature.shape) || millimetres u m.far = 0Z | _ -> true} =
  ghost_ (Question_spec.type_of_def k u limit partial pick unnamed rivers canals body; is_far_def k body None;
  let r = Rule_spec.match_from k u limit pick unnamed body 0Z (Rule_spec.listed rivers) None in let c = Rule_spec.match_from k u limit pick unnamed body 0Z (Rule_spec.listed canals) None in
  match_far k u limit pick unnamed body 0Z (Rule_spec.listed rivers) None; match_far k u limit pick unnamed body 0Z (Rule_spec.listed canals) None;
  is_far_def k body r; is_far_def k body c; Rule_spec.kind_of_def partial rivers canals r c;
  (match r with Some m -> if touches body m.feature.shape then touch_given k u body m.feature.shape else () | None -> ());
  (match c with Some m -> if touches body m.feature.shape then touch_given k u body m.feature.shape else () | None -> ()))
(* Section 9: a watershed that is not refused and touches the point has an entry, with the distance 0. *)
let (watershed_given @ total) (k : {k : scales | 0Z < k.east && 0Z < k.north}) (u : {u : t | 0Z < u}) (p : corner) (limit : t) (i : t)
    (o : {o : outline | body_fault u o = 0Z && touches o (Line [ [ p ] ])}) (onto : t list) : {v : unit | Question_spec.watershed_entry k u p limit i o onto === i :: 0Z :: 0Z :: onto} =
  ghost_ (Question_spec.watershed_entry_def k u p limit i o onto; let s = Line [ [ p ] ] in touch_is_zero k o s; touch_given k u o s;
  let _ = distance_told k o s in good_def (distance k o s);
  match distance k o s with
  | Some d -> is_square_def d; within_def limit u d; Number_spec.within_def limit u d.above d.below;
    (let r = 1000Z * limit * u in let _ : {v : unit | 0Z <= r * r} = () in let _ : {v : unit | 0Z <= r * r * d.below} = () in ())
  | None -> ())
