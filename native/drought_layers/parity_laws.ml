(* What "in an outline" means: a point is in it by counting the edges that a ray to the east crosses, and on the straight way from a point that is in it
   to one that is not there is always a point of an edge. So the ray is only a way to count, and what is in and out is parted by the edges alone. *)
open Bigint
open Geometry_spec
open Point_laws

(* [g] is the way from one point to another. The point (x, y) is swept by a ray to the east that is moved along the way: exactly one end is strictly
   south of it, and the way passes strictly west of it. *)
let[@def] swept (g : edge) (v : corner) : bool =
  let x = v.Area_spec.x in let y = v.Area_spec.y in
  if g.a.y < y then (if g.b.y < y then false else left g x y < 0Z) else if g.b.y < y then 0Z < left g x y else false

(* The same share of both edges, over one [n]. *)
type meeting = { on_g : t; on_e : t; over : t }
let[@def] is_meeting (g : edge) (e : edge) (m : meeting) : bool =
  on_way m.on_g m.over && on_way m.on_e m.over && x_at g m.on_g m.over = x_at e m.on_e m.over && y_at g m.on_g m.over = y_at e m.on_e m.over

(* {1 Four cross products}  of the ends of each edge with the line of the other. *)

(* h c = u p + v q for p and q that are not below 0 and not both 0. *)
let (both_below @ total) (h : t) (u : {u : t | 0Z < u && h <= u}) (v : {v : t | 0Z < v && h <= v}) (p : {p : t | 0Z <= p}) (q : {q : t | 0Z <= q && (0Z < p || 0Z < q)}) (c : {c : t | 0Z <= h && h * c = u * p + v * q}) : {w : unit | p <= c && q <= c && 0Z < c} =
  product u p; product v q; product h c; product (u - h) p; product (v - h) q; product h (c - p); product h (c - q);
  let _ : {w : unit | h * (c - p) = (u - h) * p + v * q && h * (c - q) = u * p + (v - h) * q} = () in ()

let[@def transparent] turn_of (e : edge) (g : edge) : t = (e.b.x - e.a.x) * (g.b.y - g.a.y) - (e.b.y - e.a.y) * (g.b.x - g.a.x)
(* [u] and [v] are the ways of the edges, and [w] goes from the first end of the one to that of the other. *)
let[@def transparent] cross (ux : t) (uy : t) (vx : t) (vy : t) : t = ux * vy - uy * vx
let (first_height @ total) (ux : t) (uy : t) (vx : t) (vy : t) (wx : t) (wy : t) :
    {r : unit | (uy - wy) * (0Z - cross ux uy vx vy) = uy * cross vx vy (ux - wx) (uy - wy) + vy * cross ux uy wx wy} = ()
let (second_height @ total) (ux : t) (uy : t) (vx : t) (vy : t) (wx : t) (wy : t) :
    {r : unit | (vy + wy) * cross ux uy vx vy = uy * cross vx vy (0Z - wx) (0Z - wy) + vy * cross ux uy (vx + wx) (vy + wy)} = ()
let (third_height @ total) (ux : t) (uy : t) (vx : t) (vy : t) (wx : t) (wy : t) :
    {r : unit | uy * (0Z - cross vx vy (0Z - wx) (0Z - wy)) = vy * cross ux uy wx wy + wy * (0Z - cross ux uy vx vy)
      && cross ux uy (vx + wx) (vy + wy) = cross ux uy wx wy + cross ux uy vx vy && cross vx vy (ux - wx) (uy - wy) = cross vx vy (0Z - wx) (0Z - wy) - cross ux uy vx vy} = ()
(* The four cross products and the heights of two edges: [up] of the first, [vp] of the second, and [wp] from the first end of the first to that of the
   second. Where one is the sum of two products of heights and others, their signs settle where the edges meet. *)
type ends = { o1 : t; o2 : t; o3 : t; o4 : t; c : t; up : t; vp : t; wp : t }
let[@def] balanced (m : ends) : bool =
  m.o2 = m.o1 + m.c && m.o4 = m.o3 - m.c && (m.up - m.wp) * (0Z - m.c) = m.up * m.o4 + m.vp * m.o1 && (m.vp + m.wp) * m.c = m.up * m.o3 + m.vp * m.o2 && m.up * (0Z - m.o3) = m.vp * m.o1 + m.wp * (0Z - m.c)
let (balance @ total) (ux : t) (uy : t) (vx : t) (vy : t) (wx : t) (wy : t) :
    {m : ends | balanced m && m.o1 = cross ux uy wx wy && m.o2 = cross ux uy (vx + wx) (vy + wy) && m.o3 = cross vx vy (0Z - wx) (0Z - wy) && m.o4 = cross vx vy (ux - wx) (uy - wy) && m.c = cross ux uy vx vy && m.up = uy && m.vp = vy && m.wp = wy} =
  let m = { o1 = cross ux uy wx wy; o2 = cross ux uy (vx + wx) (vy + wy); o3 = cross vx vy (0Z - wx) (0Z - wy); o4 = cross vx vy (ux - wx) (uy - wy); c = cross ux uy vx vy; up = uy; vp = vy; wp = wy } in
  ghost_ (first_height ux uy vx vy wx wy; second_height ux uy vx vy wx wy; third_height ux uy vx vy wx wy; balanced_def m); m
let (ends_of @ total) (e : edge) (g : edge) : {m : ends | balanced m && m.o1 = left e g.a.x g.a.y && m.o2 = left e g.b.x g.b.y && m.o3 = left g e.a.x e.a.y && m.o4 = left g e.b.x e.b.y && m.c = turn_of e g
    && m.up = e.b.y - e.a.y && m.vp = g.b.y - g.a.y && m.wp = g.a.y - e.a.y} =
  ghost_ (left_def e g.a.x g.a.y; left_def e g.b.x g.b.y; left_def g e.a.x e.a.y; left_def g e.b.x e.b.y);
  balance (e.b.x - e.a.x) (e.b.y - e.a.y) (g.b.x - g.a.x) (g.b.y - g.a.y) (g.a.x - e.a.x) (g.a.y - e.a.y)

(* Both edges go north or are level. The points of the way are counted differently by the ray, and the ends of the edge do not make up for it: then the
   edges meet. *)
let[@def transparent] unlike (p : bool) (q : bool) : bool = if p then not q else q
let[@def] uneven (m : ends) : bool =
  let p = 0Z <= m.wp && m.wp < m.up && 0Z < m.o1 in let q = 0Z <= m.vp + m.wp && m.vp + m.wp < m.up && 0Z < m.o2 in
  let a = m.wp < 0Z && 0Z <= m.vp + m.wp && m.o3 < 0Z in let b = m.wp < m.up && m.up <= m.vp + m.wp && m.o4 < 0Z in unlike (unlike p q) (unlike a b)
let[@def] shares (m : ends) : bool = (m.c < 0Z && 0Z <= m.o1 && m.o1 <= 0Z - m.c && 0Z <= 0Z - m.o3 && 0Z - m.o3 <= 0Z - m.c) || (0Z < m.c && 0Z <= 0Z - m.o1 && 0Z - m.o1 <= m.c && 0Z <= m.o3 && m.o3 <= m.c)
let (crossing_shares @ total) (m : {m : ends | balanced m && 0Z <= m.up && 0Z <= m.vp && uneven m}) : {u : unit | shares m} =
  balanced_def m; uneven_def m; shares_def m;
  let minus (p : t) (q : t) : {u : unit | p * (0Z - q) = 0Z - p * q} = () in
  let h = m.vp + m.wp in let i = m.up - m.wp in
  minus h m.c; minus m.up m.o3; minus m.vp m.o2; minus i m.c; minus m.up m.o4; minus m.vp m.o1;
  if 0Z <= m.wp then begin
    if m.wp < m.up then begin
      if m.up <= h then (if 0Z < m.o1 then both_below i m.up m.vp m.o4 m.o1 (0Z - m.c) else both_below i m.up m.vp (0Z - m.o4) (0Z - m.o1) m.c)
      else ()
    end else ()
  end else ()
let (cramer_x @ total) (ux : t) (uy : t) (vx : t) (vy : t) (wx : t) (wy : t) : {r : unit | (uy * vx - ux * vy) * wx + (ux * wy - uy * wx) * vx = (vx * wy - vy * wx) * ux} = ()
let (cramer_y @ total) (ux : t) (uy : t) (vx : t) (vy : t) (wx : t) (wy : t) : {r : unit | (uy * vx - ux * vy) * wy + (ux * wy - uy * wx) * vy = (vx * wy - vy * wx) * uy} = ()
let (cramer @ total) (ux : t) (uy : t) (vx : t) (vy : t) (wx : t) (wy : t) (c : {c : t | c = 0Z - cross ux uy vx vy}) (p : {p : t | p = cross ux uy wx wy}) (q : {q : t | q = 0Z - cross vx vy (0Z - wx) (0Z - wy)}) :
    {r : unit | c * wx + p * vx = q * ux && c * wy + p * vy = q * uy} =
  cramer_x ux uy vx vy wx wy; cramer_y ux uy vx vy wx wy; let _ : {r : unit | c = uy * vx - ux * vy && p = ux * wy - uy * wx && q = vx * wy - vy * wx} = () in ()
let (moved @ total) (c : t) (p : t) (q : t) (a : t) (b : t) (from : t) (upto : {t_ : t | c * (from - a) + p * (t_ - from) = q * (b - a)}) : {u : unit | c * from + p * (upto - from) = c * a + q * (b - a)} = ()
let (meet @ total) (e : edge) (g : edge) (m : {m : ends | m.o1 = left e g.a.x g.a.y && m.o3 = left g e.a.x e.a.y && m.c = turn_of e g && shares m}) : {r : meeting | is_meeting g e r} =
  let r = if m.c < 0Z then { on_g = m.o1; on_e = 0Z - m.o3; over = 0Z - m.c } else { on_g = 0Z - m.o1; on_e = m.o3; over = m.c } in
  ghost_ (shares_def m; is_meeting_def g e r;
    let ux = e.b.x - e.a.x in let uy = e.b.y - e.a.y in let vx = g.b.x - g.a.x in let vy = g.b.y - g.a.y in let wx = g.a.x - e.a.x in let wy = g.a.y - e.a.y in
    left_def e g.a.x g.a.y; left_def g e.a.x e.a.y; let c = 0Z - m.c in let p = m.o1 in let q = 0Z - m.o3 in
    let _ : {u : unit | c * wx + p * vx = q * ux && c * wy + p * vy = q * uy} = cramer ux uy vx vy wx wy c p q in
    moved c p q e.a.x e.b.x g.a.x g.b.x; moved c p q e.a.y e.b.y g.a.y g.b.y;
    let turned (k : t) (a : t) : {u : unit | (0Z - k) * a = 0Z - k * a} = () in
    turned c g.a.x; turned p vx; turned c e.a.x; turned q ux; turned c g.a.y; turned p vy; turned c e.a.y; turned q uy);
  r

(* {1 One edge} *)

let[@def] turned (e : edge) : edge = { a = e.b; b = e.a }
let (turned_same @ total) (e : edge) (x : t) (y : t) : {u : unit | crosses (turned e) x y === crosses e x y && left (turned e) x y = 0Z - left e x y} =
  turned_def e; crosses_def e x y; crosses_def (turned e) x y; left_def e x y; left_def (turned e) x y
let (turned_swept @ total) (g : edge) (v : corner) : {u : unit | swept (turned g) v === swept g v} = swept_def g v; swept_def (turned g) v; turned_same g v.Area_spec.x v.Area_spec.y; turned_def g
(* How the ends of the way and the ends of the edge are counted. *)
let[@def] changes (e : edge) (g : edge) : bool = unlike (unlike (crosses e g.a.x g.a.y) (crosses e g.b.x g.b.y)) (unlike (swept g e.a) (swept g e.b))
let (turned_changes @ total) (e : edge) (g : edge) : {u : unit | changes (turned e) g === changes e g && changes e (turned g) === changes e g} =
  changes_def e g; changes_def (turned e) g; changes_def e (turned g); turned_def e; turned_def g; turned_same e g.a.x g.a.y; turned_same e g.b.x g.b.y; turned_swept g e.a; turned_swept g e.b
let (north @ total) (e : {e : edge | e.a.y <= e.b.y}) (g : {g : edge | g.a.y <= g.b.y && changes e g}) : {m : meeting | is_meeting g e m} =
  let m = ends_of e g in
  ghost_ (changes_def e g; crosses_def e g.a.x g.a.y; crosses_def e g.b.x g.b.y; swept_def g e.a; swept_def g e.b; uneven_def m; crossing_shares m); meet e g m
let (back_on_e @ total) (e : edge) (g : edge) (m : {m : meeting | is_meeting g (turned e) m}) : {r : meeting | is_meeting g e r} =
  let r = { m with on_e = m.over - m.on_e } in
  ghost_ (turned_def e; is_meeting_def g (turned e) m; is_meeting_def g e r;
    let same (a : t) (b : t) : {u : unit | m.over * b + m.on_e * (a - b) = m.over * a + (m.over - m.on_e) * (b - a)} = () in same e.a.x e.b.x; same e.a.y e.b.y); r
let (back_on_g @ total) (e : edge) (g : edge) (m : {m : meeting | is_meeting (turned g) e m}) : {r : meeting | is_meeting g e r} =
  let r = { m with on_g = m.over - m.on_g } in
  ghost_ (turned_def g; is_meeting_def (turned g) e m; is_meeting_def g e r;
    let same (a : t) (b : t) : {u : unit | m.over * b + m.on_g * (a - b) = m.over * a + (m.over - m.on_g) * (b - a)} = () in same g.a.x g.b.x; same g.a.y g.b.y); r
let (either @ total) (e : edge) (g : {g : edge | changes e g}) : {m : meeting | is_meeting g e m} =
  ghost_ (turned_def e; turned_def g; turned_changes e g; turned_changes (turned e) g);
  if e.a.y <= e.b.y then (if g.a.y <= g.b.y then north e g else back_on_g e g (north e (turned g)))
  else if g.a.y <= g.b.y then back_on_e e g (north (turned e) g) else back_on_e e g (back_on_g (turned e) g (north (turned e) (turned g)))

(* {1 A point that is a fraction}  (x, y) over n is in an outline when the whole numbers x and y are in it with all its corners taken n times. *)

let[@def] times (n : t) (e : edge) : edge = { a = { Area_spec.x = n * e.a.x; y = n * e.a.y }; b = { Area_spec.x = n * e.b.x; y = n * e.b.y } }
let[@def] rec odd_at (n : t) (l : edge list) (x : t) (y : t) : bool = match l with [] -> false | e :: rest -> unlike (crosses (times n e) x y) (odd_at n rest x y)
let[@def] rec part_at (n : t) (p : part) (x : t) (y : t) : bool = match p with [] -> false | r :: rest -> unlike (odd_at n (ring_edges r) x y) (part_at n rest x y)
let[@def] rec outline_at (n : t) (o : outline) (x : t) (y : t) : bool = match o with [] -> false | p :: rest -> part_at n p x y || outline_at n rest x y

(* The same whole point over any [n]. *)
let (crosses_at @ total) (n : above_0) (e : edge) (x : t) (y : t) : {u : unit | crosses (times n e) (n * x) (n * y) === crosses e x y} =
  let f = times n e in times_def n e; crosses_def f (n * x) (n * y); crosses_def e x y; scaled n y e.a.y; scaled n y e.b.y; left_def f (n * x) (n * y); left_def e x y; product n n; product (n * n) (left e x y);
  let same (dx : t) (dy : t) (u : t) (v : t) : {w : unit | (n * dx) * (n * v) - (n * dy) * (n * u) = n * n * (dx * v - dy * u)} = () in same (e.b.x - e.a.x) (e.b.y - e.a.y) (x - e.a.x) (y - e.a.y);
  let _ : {w : unit | n * e.b.x - n * e.a.x = n * (e.b.x - e.a.x) && n * e.b.y - n * e.a.y = n * (e.b.y - e.a.y) && n * x - n * e.a.x = n * (x - e.a.x) && n * y - n * e.a.y = n * (y - e.a.y)} = () in ()
let rec (odd_whole @ total) (n : above_0) (l : edge list) (x : t) (y : t) : {u : unit | odd_at n l (n * x) (n * y) === odd_crossed l x y} =
  odd_at_def n l (n * x) (n * y); odd_crossed_def l x y; match l with [] -> () | e :: rest -> crosses_at n e x y; odd_whole n rest x y
let rec (part_whole @ total) (n : above_0) (p : part) (x : t) (y : t) : {u : unit | part_at n p (n * x) (n * y) === in_part p x y} =
  part_at_def n p (n * x) (n * y); in_part_def p x y; match p with [] -> () | r :: rest -> odd_whole n (ring_edges r) x y; part_whole n rest x y
let rec (outline_whole @ total) (n : above_0) (o : outline) (x : t) (y : t) : {u : unit | outline_at n o (n * x) (n * y) === in_outline o x y} =
  outline_at_def n o (n * x) (n * y); in_outline_def o x y; match o with [] -> () | p :: rest -> part_whole n p x y; outline_whole n rest x y

(* {1 A way from inside to outside meets an edge} *)

let[@def transparent] same_edge (f : edge) (e : edge) : bool = f.a.x = e.a.x && f.a.y = e.a.y && f.b.x = e.b.x && f.b.y = e.b.y
let[@def] rec has_edge (l : edge list) (e : edge) : bool = match l with [] -> false | f :: rest -> same_edge f e || has_edge rest e
let[@def] rec part_has (p : part) (e : edge) : bool = match p with [] -> false | r :: rest -> has_edge (ring_edges r) e || part_has rest e
let[@def] rec outline_has (o : outline) (e : edge) : bool = match o with [] -> false | p :: rest -> part_has p e || outline_has rest e

type hit = { of_ : edge; at_ : meeting }
let[@def transparent] corner_times (n : t) (c : corner) : corner = { Area_spec.x = n * c.Area_spec.x; y = n * c.Area_spec.y }
let[@def transparent] odd_changes (n : t) (l : edge list) (g : edge) : bool = unlike (odd_at n l g.a.x g.a.y) (odd_at n l g.b.x g.b.y)
let rec (path_hit @ total) (n : t) (g : edge) (first : corner) (from : corner) (later : {l : ring | unlike (odd_changes n (path first from l) g) (unlike (swept g (corner_times n from)) (swept g (corner_times n first)))}) :
    {h : hit | has_edge (path first from later) h.of_ && is_meeting g (times n h.of_) h.at_} =
  let l = ghost_ (path first from later) in
  ghost_ (path_def first from later; odd_at_def n l g.a.x g.a.y; odd_at_def n l g.b.x g.b.y);
  match later with
  | [] -> let e = { a = from; b = first } in let f = times n e in ghost_ (times_def n e; odd_at_def n [] g.a.x g.a.y; odd_at_def n [] g.b.x g.b.y; changes_def f g; has_edge_def l e); { of_ = e; at_ = either f g }
  | c :: rest ->
    let e = { a = from; b = c } in let f = times n e in ghost_ (times_def n e; changes_def f g);
    if changes f g then begin ghost_ (has_edge_def l e); { of_ = e; at_ = either f g } end
    else begin let h = path_hit n g first c rest in ghost_ (has_edge_def l h.of_); h end
let rec (part_hit @ total) (n : t) (g : edge) (p : {p : part | unlike (part_at n p g.a.x g.a.y) (part_at n p g.b.x g.b.y)}) : {h : hit | part_has p h.of_ && is_meeting g (times n h.of_) h.at_} =
  ghost_ (part_at_def n p g.a.x g.a.y; part_at_def n p g.b.x g.b.y);
  match p with
  | [] -> let c = g.a in { of_ = { a = c; b = c }; at_ = { on_g = 0Z; on_e = 0Z; over = 1Z } }
  | r :: rest ->
    if unlike (odd_at n (ring_edges r) g.a.x g.a.y) (odd_at n (ring_edges r) g.b.x g.b.y) then begin
      ghost_ (ring_edges_def r; odd_at_def n [] g.a.x g.a.y; odd_at_def n [] g.b.x g.b.y);
      match r with [] -> let c = g.a in { of_ = { a = c; b = c }; at_ = { on_g = 0Z; on_e = 0Z; over = 1Z } } | c :: later -> let h = path_hit n g c c later in ghost_ (part_has_def p h.of_); h
    end else begin let h = part_hit n g rest in ghost_ (part_has_def p h.of_); h end
let rec (outline_hit @ total) (n : t) (g : edge) (o : {o : outline | unlike (outline_at n o g.a.x g.a.y) (outline_at n o g.b.x g.b.y)}) : {h : hit | outline_has o h.of_ && is_meeting g (times n h.of_) h.at_} =
  ghost_ (outline_at_def n o g.a.x g.a.y; outline_at_def n o g.b.x g.b.y);
  match o with
  | [] -> let c = g.a in { of_ = { a = c; b = c }; at_ = { on_g = 0Z; on_e = 0Z; over = 1Z } }
  | p :: rest ->
    if unlike (part_at n p g.a.x g.a.y) (part_at n p g.b.x g.b.y) then begin let h = part_hit n g p in ghost_ (outline_has_def o h.of_); h end
    else begin let h = outline_hit n g rest in ghost_ (outline_has_def o h.of_); h end
let (not_0 @ total) (p : {p : t | 0Z < p}) (q : {q : t | 0Z < q}) : {u : unit | 0Z < p * q} = ()
