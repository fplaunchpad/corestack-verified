(* What a piece counts for at a point is what its edge does there, seen from the numbers of its corners alone. *)
open Bigint
open In_shapes
open Shape_spec
open Cell_spec
open Point_laws
open Sort_laws
open Border_spec
open Count_laws
open Spot_laws
open Meet_laws
open Border_laws
open Edge_spec
open Edge_plain

(* {1 Corners}  A corner lies on its line, at its height. *)

let[@def] stands (e : side) (y : item) (s : location) : bool = s.x_ * e.rise = e.cut * s.n_ + s.y_ * e.lean && s.y_ * y.below = y.above * s.n_
let (shared_out @ total) (a : t) (b : t) (c : t) (d : t) : {u : unit | ((a + b) * c) * d = (a * c) * d + (b * c) * d} = let _ : {u : unit | (a + b) * c = a * c + b * c} = () in ()
let (first_in_front @ total) (a : t) (b : t) (c : t) (d : t) : {u : unit | ((a * b) * c) * d = b * (a * (c * d))} = let _ : {u : unit | (a * b) * c = b * (a * c) && (a * c) * d = a * (c * d)} = () in ()
let (last_in_front @ total) (a : t) (b : t) (c : t) (d : t) : {u : unit | ((a * b) * c) * d = ((a * d) * c) * b} = let _ : {u : unit | (a * b) * c = (a * c) * b && (a * d) * c = (a * c) * d} = () in ()
let (upper_side @ total) (pn : t) (qd : t) (rise : t) (below : t) : {u : unit | below * ((pn * qd) * rise) = (pn * (rise * below)) * qd} = let _ : {u : unit | (pn * qd) * rise = (pn * rise) * qd && pn * (rise * below) = (pn * rise) * below} = () in ()
let (both_shared @ total) (below : t) (v : t) (qn : t) (pd : t) (lean : t) : {u : unit | below * (v + (qn * pd) * lean) = below * v + ((qn * below) * pd) * lean} = let _ : {u : unit | (qn * below) * pd = below * (qn * pd)} = () in ()
let (lies_on @ total) (pn : t) (pd : t) (qn : t) (qd : t) (rise : t) (below : {b : t | 0Z < b}) (cut : t) (above : t) (lean : {l : t | pn * (rise * below) = (cut * below + above * l) * pd && qn * below = above * qd}) :
    {u : unit | (pn * qd) * rise = cut * (pd * qd) + (qn * pd) * lean} =
  upper_side pn qd rise below; shared_out (cut * below) (above * lean) pd qd; first_in_front cut below pd qd; last_in_front above lean pd qd; both_shared below (cut * (pd * qd)) qn pd lean;
  scaled below ((pn * qd) * rise) (cut * (pd * qd) + (qn * pd) * lean)
let (point_stands @ total) (e : {e : side | 0Z < e.rise}) (y : {y : item | 0Z < y.below}) : {u : unit | stands e y (spot_of (point_of e y)) && is_lowest (point_of e y).px && is_lowest (point_of e y).py} =
  let p = point_of e y in let s = spot_of p in let d = e.rise * y.below in product e.rise y.below; point_of_def e y; spot_of_def p; whole_of_def (p.px.Area_spec.d * p.py.Area_spec.d); stands_def e y s; place_def e y; is_lowest_def p.px; is_lowest_def p.py;
  Lowest_laws.reduced_told { Area_spec.n = place e y; d }; Lowest_laws.reduced_told { Area_spec.n = y.above; d = y.below }; product p.px.Area_spec.d p.py.Area_spec.d;
  lies_on p.px.Area_spec.n p.px.Area_spec.d p.py.Area_spec.n p.py.Area_spec.d e.rise y.below e.cut y.above e.lean;
  let _ : {u : unit | (p.py.Area_spec.n * p.px.Area_spec.d) * y.below = (p.py.Area_spec.n * y.below) * p.px.Area_spec.d && y.above * (p.px.Area_spec.d * p.py.Area_spec.d) = (y.above * p.py.Area_spec.d) * p.px.Area_spec.d} = () in ()

(* {1 In whole numbers}  A corner [s] taken [k] times, against the point [w] taken [m] times, with the same number [all] below the line. *)

let (height_whole @ total) (y : {y : item | 0Z < y.below}) (s : location) (w : location) (j : {j : t | 0Z < j}) (e : {e : side | stands e y s}) :
    {u : unit | let h = s.y_ * (j * w.n_) in let v = w.y_ * (s.n_ * j) in (h < v) === beneath y w && (h = v) === level y w} =
  stands_def e y s; beneath_def y w; level_def y w; let b = y.below in let n = w.n_ in
  scaled b (s.y_ * n) (w.y_ * s.n_); scaled s.n_ (y.above * n) (w.y_ * b); scaled j (s.y_ * n) (w.y_ * s.n_);
  let _ : {u : unit | b * (s.y_ * n) = (s.y_ * b) * n && s.n_ * (y.above * n) = (y.above * s.n_) * n && b * (w.y_ * s.n_) = s.n_ * (w.y_ * b)} = () in
  let _ : {u : unit | j * (s.y_ * n) = s.y_ * (j * n) && j * (w.y_ * s.n_) = w.y_ * (s.n_ * j)} = () in ()
let (line_whole @ total) (e : side) (y : item) (s : {s : location | stands e y s}) (k : t) : {u : unit | (s.x_ * k) * e.rise = e.cut * (s.n_ * k) + (s.y_ * k) * e.lean} =
  stands_def e y s; let _ : {u : unit | k * (s.x_ * e.rise) = (s.x_ * k) * e.rise && k * (e.cut * s.n_ + s.y_ * e.lean) = e.cut * (s.n_ * k) + (s.y_ * k) * e.lean} = () in ()
let (side_whole @ total) (e : side) (w : location) (k : {k : t | 0Z < k}) :
    {u : unit | let g = e.cut * (w.n_ * k) + (w.y_ * k) * e.lean - (w.x_ * k) * e.rise in (0Z < g) === west_of_side e w && (g < 0Z) === east_of_side e w && (g = 0Z) === on_line_of e w} =
  west_of_side_def e w; east_of_side_def e w; on_line_of_def e w; let v = lead e w in product k v; let _ : {u : unit | e.cut * (w.n_ * k) + (w.y_ * k) * e.lean - (w.x_ * k) * e.rise = k * v} = () in ()

(* {1 On one line}  The ends [a] and [b] of an edge lie on a line, with [m] below the line of all numbers, and the point is [c]. *)

type on_one_line = { cut_ : t; lean_ : t; rise_ : t; m_ : t }
let[@def transparent] apart (l : on_one_line) (c : corner) : t = l.cut_ * l.m_ + c.y * l.lean_ - c.x * l.rise_
let (cross_whole @ total) (dx : t) (dy : t) (r : t) (lean : {l : t | dx * r = dy * l}) (u : t) (v : t) (g : {g : t | u * r = v * lean - g}) : {u_ : unit | (dx * v - dy * u) * r = dy * g} =
  let _ : {u_ : unit | (dx * v - dy * u) * r = (dx * r) * v - dy * (u * r)} = () in
  let _ : {u_ : unit | (dy * lean) * v = dy * (v * lean) && dy * (v * lean - g) = dy * (v * lean) - dy * g} = () in ()
let (left_whole @ total) (l : {l : on_one_line | 0Z < l.rise_}) (a : {a : corner | apart l a = 0Z}) (b : {b : corner | apart l b = 0Z}) (c : corner) : {u : unit | left { a; b } c.x c.y * l.rise_ = (b.y - a.y) * apart l c} =
  left_def { a; b } c.x c.y; cross_whole (b.x - a.x) (b.y - a.y) l.rise_ l.lean_ (c.x - a.x) (c.y - a.y) (apart l c)
(* The edge goes from the lower end [a] to the higher one [b]. *)
let (slanted_whole @ total) (l : {l : on_one_line | 0Z < l.rise_}) (a : {a : corner | apart l a = 0Z}) (b : {b : corner | apart l b = 0Z && a.y < b.y}) (c : corner) :
    {u : unit | let e = { a; b } in let g = apart l c in let on = g = 0Z && a.y <= c.y && c.y <= b.y in
      crosses e c.x c.y === (a.y <= c.y && c.y < b.y && 0Z < g) && on_edge e c.x c.y === on && same_point a c === (g = 0Z && a.y = c.y) && same_point b c === (g = 0Z && b.y = c.y) && climb e = 1Z} =
  let e = { a; b } in let g = apart l c in let r = l.rise_ in crosses_def e c.x c.y; on_edge_def e c.x c.y; climb_def e; left_whole l a b c; let v = left e c.x c.y in product v r; product (b.y - a.y) g; least_def a.x b.x; most_def a.x b.x; least_def a.y b.y; most_def a.y b.y;
  let _ : {u : unit | (c.x - a.x) * r = (c.y - a.y) * l.lean_ - g && (b.x - c.x) * r = (b.y - c.y) * l.lean_ + g} = () in
  product (c.x - a.x) r; product (b.x - c.x) r; product (c.y - a.y) l.lean_; product (b.y - c.y) l.lean_;
  let back (p : t) (q : t) (k : t) : {u : unit | (0Z - p) * k = 0Z - p * k && (p - q) * k = p * k - q * k} = () in back (c.x - a.x) 0Z r; back (b.x - c.x) 0Z r
let (backwards @ total) (a : corner) (b : corner) (c : corner) :
    {u : unit | let e = { a; b } in let f = { a = b; b = a } in crosses f c.x c.y === crosses e c.x c.y && on_edge f c.x c.y === on_edge e c.x c.y && (a.y = b.y || climb f = 0Z - climb e)} =
  let e = { a; b } in let f = { a = b; b = a } in crosses_def e c.x c.y; crosses_def f c.x c.y; left_def e c.x c.y; left_def f c.x c.y; on_edge_def e c.x c.y; on_edge_def f c.x c.y; climb_def e; climb_def f;
  least_def a.x b.x; most_def a.x b.x; least_def a.y b.y; most_def a.y b.y; least_def b.x a.x; most_def b.x a.x; least_def b.y a.y; most_def b.y a.y
let (level_whole @ total) (a : corner) (b : {b : corner | a.y = b.y && a.x <> b.x}) (c : corner) :
    {u : unit | let e = { a; b } in not (crosses e c.x c.y) && on_edge e c.x c.y === (c.y = a.y && ((a.x <= c.x && c.x <= b.x) || (b.x <= c.x && c.x <= a.x)))} =
  let e = { a; b } in crosses_def e c.x c.y; left_def e c.x c.y; on_edge_def e c.x c.y; least_def a.x b.x; most_def a.x b.x; least_def a.y b.y; most_def a.y b.y; product (b.x - a.x) (c.y - a.y)

(* {1 A piece and its edge} *)

let[@def] is_along (a : arrow) (dx : t) (dy : t) : bool = let e = (laid_out a (spot_of a.from_)).edge_ in (e.b.x - e.a.x) * dy = (e.b.y - e.a.y) * dx
type way = { dx : t; dy : t }
let[@def] is_way (d : way) : bool = d.dx <> 0Z || d.dy <> 0Z
let (both_times @ total) (p : location) (q : location) (w : location) : {u : unit | (p.n_ * (q.n_ * w.n_)) = w.n_ * (p.n_ * q.n_) && q.n_ * (p.n_ * w.n_) = w.n_ * (p.n_ * q.n_) && 0Z < p.n_ * q.n_ && 0Z < q.n_ * w.n_ && 0Z < p.n_ * w.n_ && 0Z < w.n_ * (p.n_ * q.n_)} =
  product p.n_ q.n_; product q.n_ w.n_; product p.n_ w.n_; product w.n_ (p.n_ * q.n_)
let (higher @ total) (from : {from : item | 0Z < from.below}) (y : {y : item | 0Z < y.below && not (before y from)}) (w : location) (p : location) (q : location) (e : {e : side | stands e from p && stands e y q}) : {u : unit | p.y_ * (q.n_ * w.n_) < q.y_ * (p.n_ * w.n_)} =
  stands_def e from p; stands_def e y q; before_def y from; let i = p.n_ in let j = q.n_ in let n = w.n_ in let b = from.below in let d = y.below in
  product b d; scaled (b * d) (p.y_ * j) (q.y_ * i); product i j; scaled (i * j) (from.above * d) (y.above * b); scaled n (p.y_ * j) (q.y_ * i);
  let _ : {u : unit | (b * d) * (p.y_ * j) = ((p.y_ * b) * j) * d && (i * j) * (from.above * d) = ((from.above * i) * j) * d} = () in
  let _ : {u : unit | (b * d) * (q.y_ * i) = ((q.y_ * d) * i) * b && (i * j) * (y.above * b) = ((y.above * j) * i) * b} = () in
  let _ : {u : unit | n * (p.y_ * j) = p.y_ * (j * n) && n * (q.y_ * i) = q.y_ * (i * n)} = () in ()
let (one_place_of @ total) (e : side) (w : location) : {u : unit | on_line_of e w === (not (west_of_side e w) && not (east_of_side e w))} = on_line_of_def e w
(* The two ends of a slanted piece and the point: first for the edge that goes north, and then for either way. *)
let[@def] north_told (e : side) (from : item) (y : item) (w : location) (k : laid) : bool @ ghost = ghost_ (let c = k.at_ in
  crosses k.edge_ c.x c.y === ((beneath from w || level from w) && below_it y w && west_of_side e w) && on_edge k.edge_ c.x c.y === (on_line_of e w && (beneath from w || level from w) && not (beneath y w))
  && same_point k.edge_.a c === (on_line_of e w && level from w) && same_point k.edge_.b c === (on_line_of e w && level y w) && climb k.edge_ = 1Z)
let (slanted_north @ total) (e : {e : side | 0Z < e.rise}) (from : {from : item | 0Z < from.below}) (y : {y : item | 0Z < y.below && not (before y from)}) (w : location)
    (p : {p : location | stands e from p}) (q : {q : location | stands e y q}) :
    {u : unit | let i = p.n_ in let j = q.n_ in north_told e from y w { edge_ = { a = { x = p.x_ * (j * w.n_); y = p.y_ * (j * w.n_) }; b = { x = q.x_ * (i * w.n_); y = q.y_ * (i * w.n_) } }; at_ = { x = w.x_ * (i * j); y = w.y_ * (i * j) } }} =
  let i = p.n_ in let j = q.n_ in let k = i * j in both_times p q w;
  let u = { x = p.x_ * (j * w.n_); y = p.y_ * (j * w.n_) } in let v = { x = q.x_ * (i * w.n_); y = q.y_ * (i * w.n_) } in let c = { x = w.x_ * k; y = w.y_ * k } in
  north_told_def e from y w { edge_ = { a = u; b = v }; at_ = c }; let _ : {u : unit | j * i = i * j} = () in
  height_whole from p w j e; height_whole y q w i e; line_whole e from p (j * w.n_); line_whole e y q (i * w.n_); side_whole e w k; one_place_of e w; higher from y w p q e;
  slanted_whole { cut_ = e.cut; lean_ = e.lean; rise_ = e.rise; m_ = w.n_ * k } u v c; not_both from w; not_both y w
let (slanted_ends @ total) (e : {e : side | 0Z < e.rise}) (from : {from : item | 0Z < from.below}) (y : {y : item | 0Z < y.below && not (before y from)}) (w : location) (n : bool)
    (low : {p : point | stands e from (spot_of p)}) (high : {p : point | stands e y (spot_of p)}) :
    {u : unit | let a = if n then { from_ = low; to_ = high } else { from_ = high; to_ = low } in
      turn_at a w = (if (beneath from w || level from w) && below_it y w && west_of_side e w then sign n else 0Z)
      && begins_at a w === (on_line_of e w && level (if n then from else y) w) && ends_at a w === (on_line_of e w && level (if n then y else from) w)
      && has_point a w === (on_line_of e w && (beneath from w || level from w) && not (beneath y w))} =
  let a = if n then { from_ = low; to_ = high } else { from_ = high; to_ = low } in let p = spot_of low in let q = spot_of high in let i = p.n_ in let j = q.n_ in
  let north = { edge_ = { a = { x = p.x_ * (j * w.n_); y = p.y_ * (j * w.n_) }; b = { x = q.x_ * (i * w.n_); y = q.y_ * (i * w.n_) } }; at_ = { x = w.x_ * (i * j); y = w.y_ * (i * j) } } in
  slanted_north e from y w p q; north_told_def e from y w north; turn_at_def a w; begins_at_def a w; ends_at_def a w; has_point_def a w; laid_out_def a w; let _ : {u : unit | j * i = i * j} = () in
  let g = north.edge_ in backwards g.a g.b north.at_; crosses_def g north.at_.x north.at_.y; let back = { a = g.b; b = g.a } in crosses_def back north.at_.x north.at_.y
let (slanted_lies @ total) (e : {e : side | 0Z < e.rise}) (from : {from : item | 0Z < from.below}) (y : {y : item | 0Z < y.below && not (before y from)}) (w : location) (n : bool) :
    {u : unit | let low = point_of e from in let high = point_of e y in let a = if n then { from_ = low; to_ = high } else { from_ = high; to_ = low } in
      turn_at a w = (if (beneath from w || level from w) && below_it y w && west_of_side e w then sign n else 0Z)
      && begins_at a w === (on_line_of e w && level (if n then from else y) w) && ends_at a w === (on_line_of e w && level (if n then y else from) w)
      && has_point a w === (on_line_of e w && (beneath from w || level from w) && not (beneath y w))} = point_stands e from; point_stands e y; slanted_ends e from y w n (point_of e from) (point_of e y)
(* Two points at one height, the first on the line. *)
let (beside_line @ total) (l : {l : on_one_line | 0Z < l.rise_}) (a : {a : corner | apart l a = 0Z}) (c : {c : corner | c.y = a.y}) : {u : unit | (0Z < apart l c) === (c.x < a.x) && (apart l c = 0Z) === (c.x = a.x)} =
  let _ : {u : unit | apart l c = (a.x - c.x) * l.rise_} = () in product (a.x - c.x) l.rise_
let (one_level @ total) (y : {y : item | 0Z < y.below}) (p : location) (q : location) (w : location) (e : {e : side | stands e y p}) (f : {f : side | stands f y q}) : {u : unit | p.y_ * (q.n_ * w.n_) = q.y_ * (p.n_ * w.n_)} =
  stands_def e y p; stands_def f y q; let i = p.n_ in let j = q.n_ in let n = w.n_ in let b = y.below in let d = p.y_ * j - q.y_ * i in
  let _ : {u : unit | b * (p.y_ * j) = (p.y_ * b) * j && b * (q.y_ * i) = (q.y_ * b) * i && (y.above * i) * j = (y.above * j) * i} = () in product b d;
  let _ : {u : unit | p.y_ * (j * n) = (p.y_ * j) * n && q.y_ * (i * n) = (q.y_ * i) * n} = () in ()
let (is_west_at @ total) (e : {e : side | 0Z < e.rise}) (f : {f : side | 0Z < f.rise}) (y : {y : item | 0Z < y.below}) (p : {p : location | stands e y p}) : {u : unit | is_west e f y === west_of_side f p && is_west f e y === east_of_side f p} =
  stands_def e y p; level_def y p; west_led e f y p; west_led f e y p; west_of_side_def f p; east_of_side_def f p; product (lead f p) e.rise
(* The two ends are at one height, and at two places. *)
let (ends_differ @ total) (e : {e : side | 0Z < e.rise}) (f : {f : side | 0Z < f.rise}) (y : {y : item | 0Z < y.below && (is_west e f y || is_west f e y)}) (w : location) (p : {p : location | stands e y p}) (q : {q : location | stands f y q}) :
    {u : unit | p.x_ * (q.n_ * w.n_) <> q.x_ * (p.n_ * w.n_) && p.y_ * (q.n_ * w.n_) = q.y_ * (p.n_ * w.n_)} =
  let i = p.n_ in let j = q.n_ in let k = i * j in one_level y p q w e f; is_west_at e f y p; both_times p q w; side_whole f p (j * w.n_); line_whole f y q (i * w.n_);
  let u = { x = p.x_ * (j * w.n_); y = p.y_ * (j * w.n_) } in let v = { x = q.x_ * (i * w.n_); y = q.y_ * (i * w.n_) } in
  beside_line { cut_ = f.cut; lean_ = f.lean; rise_ = f.rise; m_ = w.n_ * k } v u
(* An end and the point, at one height. *)
let (end_beside @ total) (e : {e : side | 0Z < e.rise}) (y : {y : item | 0Z < y.below}) (w : location) (p : {p : location | stands e y p}) (j : {j : t | 0Z < j}) :
    {u : unit | let u = p.x_ * (j * w.n_) in let c = w.x_ * (p.n_ * j) in (p.y_ * (j * w.n_) = w.y_ * (p.n_ * j)) === level y w && (not (level y w) || (west_of_side e w === (c < u) && east_of_side e w === (u < c) && on_line_of e w === (c = u)))} =
  let k = p.n_ * j in product p.n_ j; height_whole y p w j e; line_whole e y p (j * w.n_); side_whole e w k; let _ : {u : unit | p.n_ * (j * w.n_) = w.n_ * k} = () in
  if level y w then beside_line { cut_ = e.cut; lean_ = e.lean; rise_ = e.rise; m_ = w.n_ * k } { x = p.x_ * (j * w.n_); y = p.y_ * (j * w.n_) } { x = w.x_ * k; y = w.y_ * k } else ()
let (level_lies @ total) (e : {e : side | 0Z < e.rise}) (f : {f : side | 0Z < f.rise}) (y : {y : item | 0Z < y.below && (is_west e f y || is_west f e y)}) (w : location) :
    {u : unit | let a = { from_ = point_of e y; to_ = point_of f y } in let l = level y w in
      turn_at a w = 0Z && begins_at a w === (l && on_line_of e w) && ends_at a w === (l && on_line_of f w)
      && has_point a w === (l && (on_line_of e w || on_line_of f w || (west_of_side e w && east_of_side f w) || (east_of_side e w && west_of_side f w)))
      && (let g = (laid_out a w).edge_ in g.a.y = g.b.y && g.a.x <> g.b.x) && not (begins_at a w && ends_at a w)} =
  let s = point_of e y in let t_ = point_of f y in let a = { from_ = s; to_ = t_ } in let p = spot_of s in let q = spot_of t_ in
  turn_at_def a w; begins_at_def a w; ends_at_def a w; has_point_def a w; laid_out_def a w; point_stands e y; point_stands f y; both_times p q w;
  let i = p.n_ in let j = q.n_ in let k = i * j in let c = { x = w.x_ * k; y = w.y_ * k } in
  let u = { x = p.x_ * (j * w.n_); y = p.y_ * (j * w.n_) } in let v = { x = q.x_ * (i * w.n_); y = q.y_ * (i * w.n_) } in
  end_beside e y w p j; end_beside f y w q i; let _ : {u : unit | j * i = i * j} = () in ends_differ e f y w p q; level_whole u v c
