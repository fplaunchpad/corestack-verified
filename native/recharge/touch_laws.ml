(* Section 3: an edge enters a pixel exactly when it has a point strictly within the square of the pixel. For an edge that enters there is such a
   point (point_in), and an edge that does not has none (no_point). *)
open Bigint
open Fraction_spec
open Region_spec
open Raster_spec
open Real_laws
module S = Stream_spec

(* The sides of the pixel. *)
type square = { w : t; s : t; e : t; n : t }
let[@def] square_of (g : grid) (r : t) (c : t) : square = let k : t = g.side in { w = g.left + c * k; e = g.left + (c + 1Z) * k; s = g.top - (r + 1Z) * k; n = g.top - r * k }
(* The place z is strictly within it. *)
let[@def] is_within (q : square) (z : spot) : bool = let k : t = z.size in q.w * k < z.sx && z.sx < q.e * k && q.s * k < z.sy && z.sy < q.n * k
(* The point of the edge at the share f of its way, from 0 at its first end to 1 at its second. *)
let[@def] is_share (f : fraction) : bool = let d : t = f.d in 0Z <= f.n && f.n <= d
let[@def] point_at (e : edge) (f : fraction) : spot = S.at_share e.a e.b f

(* {1 The same in real numbers, from the lower end to the upper one} *)

let[@def] low (e : edge) : point = if e.a.y <= e.b.y then e.a else e.b
let[@def] high (e : edge) : point = if e.a.y <= e.b.y then e.b else e.a
let[@def transparent] on_way (a : t) (b : t) (s : R.t) : R.t @ ghost = ghost_ (R.add (real a) (R.mul s (R.sub (real b) (real a))))
let[@def transparent] hits (q : square) (p : point) (h : point) (s : R.t) : bool @ ghost = ghost_ (
  R.lt (real q.w) (on_way p.x h.x s) && R.lt (on_way p.x h.x s) (real q.e) && R.lt (real q.s) (on_way p.y h.y s) && R.lt (on_way p.y h.y s) (real q.n))
let (differs @ total) (a : t) (b : t) : {u : unit | real (b - a) === R.sub (real b) (real a) && (a < b) === R.lt (real a) (real b)} @ ghost = ghost_ ()

let (one_side @ total) (a : t) (b : t) (z : t) (f : fraction) (l : {u : unit | let d : t = f.d in z = a * d + f.n * (b - a)}) (w : t) :
    {u : unit | let d : t = f.d in (w * d < z) === R.lt (real w) (on_way a b (value f)) && (z < w * d) === R.lt (on_way a b (value f)) (real w)} @ ghost = ghost_ (
  let d : t = f.d in let x = on_way a b (value f) in value_is f; times_is a d; times_is f.n (b - a); times_is w d;
  let _ : {u : unit | R.mul x (real d) === real z} = (let _ : {u : unit | R.mul (R.mul (value f) (real (b - a))) (real d) === R.mul (R.mul (value f) (real d)) (real (b - a))} = () in ()) in
  less_times (real w) x (real d); less_times x (real w) (real d))
let (within_is @ total) (q : square) (p : point) (h : point) (f : fraction) : {u : unit | is_within q (S.at_share p h f) === hits q p h (value f)} @ ghost = ghost_ (
  let z = S.at_share p h f in S.at_share_def p h f; S.way_def p h; is_within_def q z;
  one_side p.x h.x z.sx f () q.w; one_side p.x h.x z.sx f () q.e; one_side p.y h.y z.sy f () q.s; one_side p.y h.y z.sy f () q.n)
let[@def] back (f : fraction) : fraction = let d : t = f.d in { n = d - f.n; d = f.d }
let (other_way @ total) (p : point) (h : point) (f : fraction) : {u : unit | S.at_share p h f === S.at_share h p (back f) && is_share (back f) === is_share f} =
  back_def f; S.at_share_def p h f; S.at_share_def h p (back f); S.way_def p h; S.way_def h p; is_share_def f; is_share_def (back f);
  let d : t = f.d in let same (a : t) (b : t) : {u : unit | a * d + f.n * (b - a) = b * d + (d - f.n) * (a - b)} = () in same p.x h.x; same p.y h.y

(* {1 The stretch}  Its two ends lie at [from] and [upto] of the way up. *)

let (swap @ total) (a : R.t) (v : R.t) (k : R.t) (n : {n : R.t | R.mul v k === n}) (d : R.t) : {u : unit | R.mul (R.add a (R.mul v d)) k === R.add (R.mul a k) (R.mul n d)} @ ghost = ghost_ (
  let _ : {u : unit | R.mul (R.mul v d) k === R.mul (R.mul v k) d} = () in ())
let (at_height @ total) (p : point) (h : {h : point | p.y < h.y}) (y : t) :
    {f : fraction | R.mul (value f) (R.sub (real h.y) (real p.y)) === R.sub (real y) (real p.y) && value (x_at p h y) === on_way p.x h.x (value f)} @ ghost = ghost_ (
  let k = h.y - p.y in let f = { n = y - p.y; d = k } in let x = x_at p h y in x_at_def p h y; value_is f; value_is x; times_is p.x k; times_is (y - p.y) (h.x - p.x);
  let v = value f in let m = y - p.y in let j = h.x - p.x in differs p.x h.x; swap (real p.x) v (real k) (real m) (real j);
  let all = p.x * k + m * j in let _ : {u : unit | x.n = all} = () in let _ : {u : unit | real all === R.add (real (p.x * k)) (real (m * j))} = () in
  let w = on_way p.x h.x v in let _ : {u : unit | w === R.add (real p.x) (R.mul v (real j))} = () in
  by_times (value x) w (real k); f)
type two = { lower : fraction; upper : fraction }
let[@def transparent] ends_at (p : point) (h : point) (s : t) (n : t) (from : fraction) (upto : fraction) (t : two) : bool @ ghost = ghost_ (
  value from === on_way p.x h.x (value t.lower) && value upto === on_way p.x h.x (value t.upper) && R.lt (value t.lower) (value t.upper) && R.le (real 0Z) (value t.lower) && R.le (value t.upper) (real 1Z)
  && (let k = R.sub (real h.y) (real p.y) in
      (if s < p.y then value t.lower === real 0Z else p.y < h.y && R.mul (value t.lower) k === R.sub (real s) (real p.y))
      && (if h.y < n then value t.upper === real 1Z else p.y < h.y && R.mul (value t.upper) k === R.sub (real n) (real p.y))))
(* Strictly between the two ends the edge is in the strip, and nowhere outside them. *)
let[@def transparent] strip (p : point) (h : point) (s : t) (n : t) (t : two) (v : R.t) : bool @ ghost = ghost_ (
  (not (R.lt (value t.lower) v && R.lt v (value t.upper)) || (R.lt (real s) (on_way p.y h.y v) && R.lt (on_way p.y h.y v) (real n)))
  && (not (R.le (real 0Z) v && R.le v (real 1Z) && R.lt (real s) (on_way p.y h.y v) && R.lt (on_way p.y h.y v) (real n)) || (R.le (value t.lower) v && R.le v (value t.upper))))
let (up_more @ total) (k : {k : R.t | R.lt (real 0Z) k}) (a : R.t) (b : R.t) : {u : unit | R.lt a b === R.lt (R.mul a k) (R.mul b k)} @ ghost = ghost_ ()
let (ends_of @ total) (p : point) (h : {h : point | p.y <= h.y}) (s : t) (n : {n : t | s < n && p.y < n && s < h.y}) (from : {f : fraction | f === (if s < p.y then whole p.x else x_at p h s)}) (upto : {f : fraction | f === (if h.y < n then whole h.x else x_at p h n)}) :
    {t : two | ends_at p h s n from upto t} @ ghost = ghost_ (
  let z = whole 0Z in let o = whole 1Z in whole_is 0Z; whole_is 1Z; whole_is p.x; whole_is h.x;
  if p.y = h.y then { lower = z; upper = o }
  else begin
    let k = R.sub (real h.y) (real p.y) in differs p.y h.y; differs p.y s; differs p.y n; differs s h.y; differs p.y n; differs s n; differs h.y n;
    let a = if s < p.y then z else at_height p h s in let b = if h.y < n then o else at_height p h n in
    up_more k (value a) (value b); up_more k (value a) (real 0Z); up_more k (real 1Z) (value b); { lower = a; upper = b } end)

let (grows @ total) (k : {k : R.t | R.le (real 0Z) k}) (a : R.t) (b : {b : R.t | R.le a b}) : {u : unit | R.le (R.mul a k) (R.mul b k) && R.mul (real 0Z) k === real 0Z && R.mul (real 1Z) k === k} @ ghost = ghost_ ()
let (strip_is @ total) (p : point) (h : {h : point | p.y <= h.y}) (s : t) (n : {n : t | s < n && p.y < n && s < h.y}) (from : fraction) (upto : fraction) (t : {t : two | ends_at p h s n from upto t}) (v : R.t) :
    {u : unit | strip p h s n t v} @ ghost = ghost_ (
  let k = R.sub (real h.y) (real p.y) in let a = value t.lower in let b = value t.upper in let y = on_way p.y h.y v in
  let _ : {u : unit | R.le (real 0Z) k} = () in let _ : {u : unit | R.sub y (real p.y) === R.mul v k} = () in
  (if R.le (real 0Z) v then grows k (real 0Z) v else ()); (if R.le v (real 1Z) then grows k v (real 1Z) else ());
  (if s < p.y then () else up_more k a v); if h.y < n then () else up_more k v b)

(* {1 The two theorems} *)

let (between @ total) (a : R.t) (d : R.t) (x : R.t) (v : {v : R.t | R.le x v}) (y : {y : R.t | R.le v y}) :
    {u : unit | let g = R.add a (R.mul v d) in let f = R.add a (R.mul x d) in let h = R.add a (R.mul y d) in (R.le f g && R.le g h) || (R.le h g && R.le g f)} @ ghost = ghost_ (
  if R.le (real 0Z) d then begin grows d x v; grows d v y end else begin let m = R.neg d in grows m x v; grows m v y;
    let turned (w : R.t) : {u : unit | R.mul w m === R.neg (R.mul w d)} = () in turned x; turned v; turned y end)
let (enters_is @ total) (g : grid) (ed : edge) (r : t) (c : t) :
    {u : unit | let q = square_of g r c in let p = low ed in let h = high ed in p.y <= h.y && q.s < q.n && q.w < q.e
      && enters g ed r c === (p.y < q.n && q.s < h.y
           && (let from = if q.s < p.y then whole p.x else x_at p h q.s in let upto = if h.y < q.n then whole h.x else x_at p h q.n in
               (less (whole q.w) from || less (whole q.w) upto) && (less from (whole q.e) || less upto (whole q.e))))} =
  low_def ed; high_def ed; square_of_def g r c; enters_def g ed r c; stretch_def ed (g.top - (r + 1Z) * g.side) (g.top - r * g.side);
  let k : t = g.side in let _ : {u : unit | (r + 1Z) * k = r * k + k && (c + 1Z) * k = c * k + k} = () in ()

let (no_point @ total) (g : grid) (ed : edge) (r : t) (c : {c : t | not (enters g ed r c)}) (f : {f : fraction | is_share f}) : {u : unit | not (is_within (square_of g r c) (point_at ed f))} @ ghost = ghost_ (
  let q = square_of g r c in let p = low ed in let h = high ed in enters_is g ed r c;
  let none (f : {f : fraction | is_share f}) : {u : unit | not (is_within q (S.at_share p h f))} = begin
    within_is q p h f; let v = value f in is_share_def f; value_is f; whole_is 0Z; whole_is 1Z; less_def f (whole 0Z); less_is f (whole 0Z); whole_def 0Z; whole_def 1Z; less_def (whole 1Z) f; less_is (whole 1Z) f;
    whole_is p.y; whole_is h.y; whole_is q.s; whole_is q.n;
    (if hits q p h v then begin
      let y = on_way p.y h.y v in
      let _ : {u : unit | R.le (real p.y) y && R.le y (real h.y)} = (let k = R.sub (real h.y) (real p.y) in grows k (real 0Z) v; grows k v (real 1Z)) in
      let _ : {u : unit | R.lt (real p.y) (real q.n) && R.lt (real q.s) (real h.y)} = () in
      let from = if q.s < p.y then whole p.x else x_at p h q.s in let upto = if h.y < q.n then whole h.x else x_at p h q.n in
      let t = ends_of p h q.s q.n from upto in strip_is p h q.s q.n from upto t v;
      between (real p.x) (R.sub (real h.x) (real p.x)) (value t.lower) v (value t.upper);
      whole_is q.w; whole_is q.e; less_is (whole q.w) from; less_is (whole q.w) upto; less_is from (whole q.e); less_is upto (whole q.e) end else ()) end in
  point_at_def ed f; low_def ed; high_def ed; other_way ed.a ed.b f; if ed.a.y <= ed.b.y then none f else none (back f))

(* A share strictly between two others at which the number a + v d is strictly between w and e, when it is not so far off at the two ends. *)
let (half @ total) (a : fraction) (b : {b : fraction | R.lt (value a) (value b)}) : {m : fraction | m === middle a b && R.lt (value a) (value m) && R.lt (value m) (value b)} @ ghost = ghost_ (middle_is a b; middle a b)
let (same_point @ total) (d : {d : R.t | R.lt (real 0Z) d}) (a : R.t) (v : R.t) (x : R.t) (z : {z : R.t | R.mul v d === R.sub z a}) : {u : unit | R.lt (R.add a (R.mul x d)) z === R.lt x v && R.lt z (R.add a (R.mul x d)) === R.lt v x} @ ghost = ghost_ (up_more d x v; up_more d v x)
let (pick_up @ total) (a : t) (b : {b : t | a < b}) (l : fraction) (u : {u : fraction | R.lt (value l) (value u)}) (w : t) (e : {e : t | w < e && R.lt (real w) (on_way a b (value u)) && R.lt (on_way a b (value l)) (real e)}) :
    {f : fraction | R.lt (value l) (value f) && R.lt (value f) (value u) && R.lt (real w) (on_way a b (value f)) && R.lt (on_way a b (value f)) (real e)} @ ghost = ghost_ (
  let d = b - a in let k = R.sub (real b) (real a) in differs a b;
  let share_of (z : t) : {f : fraction | R.mul (value f) k === R.sub (real z) (real a)} = (let f = { n = z - a; d } in value_is f; differs a z; f) in
  let x = share_of w in let y = share_of e in let vx = value x in let vy = value y in differs w e;
  up_more k vx vy; same_point k (real a) vx (value u) (real w); same_point k (real a) vy (value l) (real e);
  let m = if R.lt vx (value l) then l else x in let n = if R.lt vy (value u) then y else u in
  let f = half m n in same_point k (real a) vx (value f) (real w); same_point k (real a) vy (value f) (real e); f)
let (pick @ total) (a : t) (b : t) (l : fraction) (u : {u : fraction | R.lt (value l) (value u)}) (w : t)
    (e : {e : t | w < e && (R.lt (real w) (on_way a b (value u)) || R.lt (real w) (on_way a b (value l))) && (R.lt (on_way a b (value l)) (real e) || R.lt (on_way a b (value u)) (real e))}) :
    {f : fraction | R.lt (value l) (value f) && R.lt (value f) (value u) && R.lt (real w) (on_way a b (value f)) && R.lt (on_way a b (value f)) (real e)} @ ghost = ghost_ (
  let k = R.sub (real b) (real a) in
  if a = b then half l u
  else if a < b then begin grows k (value l) (value u); pick_up a b l u w e end
  else begin
    (* The numbers with the other sign go up. *)
    let c = - a in let d = - b in let m = R.neg k in grows m (value l) (value u);
    let turned (v : R.t) : {x : unit | on_way c d v === R.neg (on_way a b v)} = (let _ : {x : unit | real c === R.neg (real a) && real d === R.neg (real b)} = () in ()) in
    turned (value l); turned (value u); let _ : {x : unit | real (- w) === R.neg (real w) && real (- e) === R.neg (real e)} = () in
    let _ : {x : unit | R.mul (value l) m === R.neg (R.mul (value l) k) && R.mul (value u) m === R.neg (R.mul (value u) k)} = () in
    let f = pick_up c d l u (- e) (- w) in turned (value f); f end)
let (point_in @ total) (g : grid) (ed : edge) (r : t) (c : {c : t | enters g ed r c}) : {f : fraction | is_share f && is_within (square_of g r c) (point_at ed f)} @ ghost = ghost_ (
  let q = square_of g r c in let p = low ed in let h = high ed in enters_is g ed r c;
  let from = if q.s < p.y then whole p.x else x_at p h q.s in let upto = if h.y < q.n then whole h.x else x_at p h q.n in
  let t = ends_of p h q.s q.n from upto in whole_is q.w; whole_is q.e; less_is (whole q.w) from; less_is (whole q.w) upto; less_is from (whole q.e); less_is upto (whole q.e);
  let f = pick p.x h.x t.lower t.upper q.w q.e in strip_is p h q.s q.n from upto t (value f); within_is q p h f;
  whole_is 0Z; whole_is 1Z; whole_def 0Z; whole_def 1Z; less_def f (whole 0Z); less_is f (whole 0Z); less_def (whole 1Z) f; less_is (whole 1Z) f; is_share_def f;
  low_def ed; high_def ed; let b = back f in point_at_def ed f; point_at_def ed b; other_way p h f; if ed.a.y <= ed.b.y then f else b)
