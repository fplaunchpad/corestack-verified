(* The four conditions leave one set of edges, and in lowest terms and in order one list. *)
open Bigint
open In_shapes
open Shape_spec
open Point_laws
open Edge_spec
open Edge_plain
open Near_laws
open Alike_laws
open Neat_laws
open Scale_laws
open One_spec

(* {1 The conditions} *)

(* A list of edges with the four conditions for an outline, for the proofs alone: told_laws.ml has the results with each condition as a premise. A condition that holds at each point of the plane is a
   total function: it takes any location, and what it gives back carries the condition for this one. A location stands for the point (x_ / n_, y_ / n_), and its type says that n_ is above 0. *)
type meets = {
  way_ : fill;
  shape : outline;
  list_ : arrow list;
  (* 1. The edges turn once around each point of the shape, and not at all around the others. Asked only at the points that are on no edge of the outline and on none of the list. *)
  turns_told : ((w : {w : location | not (on_outline shape w) && have_point list_ w = 0Z}) -> {u : unit | turns_at list_ w = counted_if (is_in_shape way_ shape w)}) @@ total;
  (* 2. At each point as many begin as end. *)
  begin_and_end : ((w : location) -> {u : unit | begin_at list_ w = end_at list_ w}) @@ total;
  (* 3. A point of two edges is an end of both. *)
  two_apart : ((w : location) -> (i : t) -> (j : {j : t | i <> j}) -> (a : {a : arrow | edge_at list_ i === Some a && has_point a w}) -> (b : {b : arrow | edge_at list_ j === Some b && has_point b w}) ->
    {u : unit | (begins_at a w || ends_at a w) && (begins_at b w || ends_at b w)}) @@ total;
  (* 3. No edge begins where it ends. *)
  has_length : ((w : location) -> (i : t) -> (a : {a : arrow | edge_at list_ i === Some a}) -> {u : unit | not (begins_at a w && ends_at a w)}) @@ total;
  (* 4. Where one edge ends and one begins, they are not in one line. *)
  bent_ : ((w : {w : location | begin_at list_ w = 1Z && end_at list_ w = 1Z}) -> (i : t) -> (j : t) -> (a : {a : arrow | edge_at list_ i === Some a && ends_at a w}) -> (b : {b : arrow | edge_at list_ j === Some b && begins_at b w}) ->
    {u : unit | not (one_direction a b)}) @@ total;
}

(* {1 The conditions in whole numbers} *)

let[@def transparent] spot (x : t) (y : t) (n : {n : t | 0Z < n}) : location = { Sort_laws.x_ = x; y_ = y; n_ = n }
type slope = { times_i : t; times_r : t; v_ : t; h_ : t }
(* The arrow seen in its two ways of being whole: [g] as [one_direction] takes it, and [e]. *)
let (spread @ total) (a : arrow) (r : {r : t | 0Z < r}) (g : {g : edge | g === (laid_out a (spot_of a.from_)).edge_}) (e : {e : edge | e === lifted a r}) :
    {s : slope | 0Z < s.times_i && s.times_r = r && wide g = s.times_i * s.v_ && high g = s.times_i * s.h_ && wide e = s.times_r * s.v_ && high e = s.times_r * s.h_} =
  let p = spot_of a.from_ in let q = spot_of a.to_ in ghost_ (laid_out_def a p); let i = p.Sort_laws.n_ in let j = q.Sort_laws.n_ in
  ghost_ (let one (s : t) (z : t) (n : t) : {u : unit | z * (i * n) - s * (j * n) = n * (z * i - s * j)} = () in
    one p.Sort_laws.x_ q.Sort_laws.x_ i; one p.Sort_laws.y_ q.Sort_laws.y_ i; one p.Sort_laws.x_ q.Sort_laws.x_ r; one p.Sort_laws.y_ q.Sort_laws.y_ r);
  { times_i = i; times_r = r; v_ = q.Sort_laws.x_ * i - p.Sort_laws.x_ * j; h_ = q.Sort_laws.y_ * i - p.Sort_laws.y_ * j }
let (in_line @ total) (r : {r : t | 0Z < r}) (s : {s : t | 0Z < s}) (v : t) (h : t) (x : t) (y : t) (rv : {n : t | n = r * v}) (rh : {n : t | n = r * h}) (sx : {n : t | n = s * x}) (sy : {n : t | n = s * y}) : {u : unit | (rv * sy = rh * sx) === (v * y = h * x)} =
  let k = r * s in product r s; product k (v * y - h * x); let _ : {u : unit | (r * v) * (s * y) = k * (v * y) && (r * h) * (s * x) = k * (h * x) && k * (v * y - h * x) = k * (v * y) - k * (h * x)} = () in ()
let (one_line_word @ total) (a : arrow) (b : arrow) (r : {r : t | 0Z < r}) (s : {s : t | 0Z < s}) (e : {e : edge | e === lifted a r}) (f : {f : edge | f === lifted b s}) : {u : unit | one_direction a b === (wide e * high f = high e * wide f)} =
  one_direction_def a b; let g = (laid_out a (spot_of a.from_)).edge_ in let l = (laid_out b (spot_of b.from_)).edge_ in let m = spread a r g e in let n = spread b s l f in
  in_line m.times_i n.times_i m.v_ m.h_ n.v_ n.h_ (wide g) (high g) (wide l) (high l); in_line m.times_r n.times_r m.v_ m.h_ n.v_ n.h_ (wide e) (high e) (wide f) (high f)
let (neat_of @ total) (k : meets) (c : {c : t | 0Z < c}) : {n : neat | n.edges === lifted_all c k.list_} =
  let l = k.list_ in let lifts = lifted_all c l in let all = c * all_below l in ghost_ (product c (all_below l));
  let even (p : corner) : {u : unit | starts lifts p = stops lifts p} = let w = spot p.x p.y all in all_ends c l p w; k.begin_and_end w in
  let apart (i : t) (j : {j : t | i <> j}) (e : {e : edge | item lifts i === Some e}) (f : {f : edge | item lifts j === Some f}) (m : {m : t | 0Z < m}) (x : t) (y : {y : t | on e m x y && on f m x y}) : {u : unit | at_end e m x y && at_end f m x y} =
    let o = origin_of c l i e in let s = origin_of c l j f in let a = o.arrow_ in let b = s.arrow_ in product all m; let n = all * m in let w = spot x y n in
    one_arrow a o.r_ m x y w; one_arrow b s.r_ m x y w; k.two_apart w i j a b; at_end_def e m x y; at_end_def f m x y in
  let long (i : t) (e : {e : edge | item lifts i === Some e}) : {u : unit | not (same_corner e.a e.b)} =
    let o = origin_of c l i e in let a = o.arrow_ in let x = e.a.x in let y = e.a.y in let w = spot x y all in one_arrow a o.r_ 1Z x y w; k.has_length w i a in
  let bent (i : t) (j : t) (e : {e : edge | item lifts i === Some e}) (f : {f : edge | item lifts j === Some f && same_corner e.b f.a && starts lifts f.a = 1Z && stops lifts f.a = 1Z}) : {u : unit | wide e * high f <> high e * wide f} =
    let o = origin_of c l i e in let s = origin_of c l j f in let a = o.arrow_ in let b = s.arrow_ in let p = f.a in let x = p.x in let y = p.y in let w = spot x y all in
    one_arrow a o.r_ 1Z x y w; one_arrow b s.r_ 1Z x y w; all_ends c l p w; k.bent_ w i j a b; one_line_word a b o.r_ s.r_ e f in
  { edges = lifts; even = (fun c -> even c; ()); apart = (fun i j e f m x y -> apart i j e f m x y; ()); long = (fun i e -> long i e; ()); bent = (fun i j e f -> bent i j e f; ()) }

(* {1 Back to the arrows} *)

let (one_place @ total) (x : t) (n : {n : t | 0Z < n}) (f : t) (z : t) (m : {m : t | 0Z < m}) (g : {g : t | n * f = m * g && 0Z < n * f && x * f = z * g}) : {u : unit | x * m = z * n} =
  let all = n * f in let _ : {u : unit | all * (x * m) = (x * f) * (n * m) && all * (z * n) = (z * (m * g)) * n && (z * (m * g)) * n = (z * g) * (n * m)} = () in
  product all (x * m - z * n); let _ : {u : unit | all * (x * m - z * n) = all * (x * m) - all * (z * n)} = () in ()
let (same_told @ total) (a : arrow) (b : arrow) (r : {r : t | 0Z < r}) (s : {s : t | 0Z < s && below a * r = below b * s && lifted a r === lifted b s}) : {u : unit | same_edge a b} =
  same_edge_def a b; below_def a; below_def b; let p = spot_of a.from_ in let q = spot_of a.to_ in let v = spot_of b.from_ in let w = spot_of b.to_ in let i = p.Sort_laws.n_ in let j = q.Sort_laws.n_ in let g = v.Sort_laws.n_ in let h = w.Sort_laws.n_ in
  begins_at_def a v; ends_at_def a w; laid_out_def a v; laid_out_def a w; product (below a) r; let jr = j * r in let ir = i * r in let hs = h * s in let gs = g * s in
  let _ : {u : unit | i * jr = below a * r && j * ir = below a * r && g * hs = below b * s && h * gs = below b * s} = () in
  one_place p.Sort_laws.x_ i jr v.Sort_laws.x_ g hs; one_place p.Sort_laws.y_ i jr v.Sort_laws.y_ g hs; one_place q.Sort_laws.x_ j ir w.Sort_laws.x_ h gs; one_place q.Sort_laws.y_ j ir w.Sort_laws.y_ h gs;
  let over (x : t) (z : t) (o : {o : location | x * o.Sort_laws.n_ = z}) (f : t) : {u : unit | x * (f * o.Sort_laws.n_) = f * z} = () in
  over p.Sort_laws.x_ (v.Sort_laws.x_ * i) v j; over p.Sort_laws.y_ (v.Sort_laws.y_ * i) v j; over q.Sort_laws.x_ (w.Sort_laws.x_ * j) w i; over q.Sort_laws.y_ (w.Sort_laws.y_ * j) w i;
  let turn_ (z : t) : {u : unit | z * (i * j) = j * (z * i) && z * (i * j) = i * (z * j)} = () in turn_ v.Sort_laws.x_; turn_ v.Sort_laws.y_; turn_ w.Sort_laws.x_; turn_ w.Sort_laws.y_

(* {1 One set of edges} *)

type partner = { no_ : t; other : arrow }
(* Two lists that meet the conditions for one outline, in whole numbers: the same edges leave each corner in each direction. *)
let (same_leave @ total) (k : meets) (l : {l : meets | l.way_ === k.way_ && l.shape === k.shape}) (s : {s : neat | s.edges === lifted_all (all_below l.list_) k.list_}) (z : {z : neat | z.edges === lifted_all (all_below k.list_) l.list_})
    (p : corner) (d : {d : corner | is_way d}) : {u : unit | leave s.edges p d = leave z.edges p d} =
  let a = all_below k.list_ in let b = all_below l.list_ in product a b; let n = b * a in let _ : {u : unit | n = a * b} = () in let sides = all_edges k.shape in let g = lifted_edges n sides in let e = s.edges in let f = z.edges in
  let turns (m : t) (x : t) (y : {y : t | 0Z < m && not (some_on g m x y) && not (some_on e m x y) && not (some_on f m x y)}) : {u : unit | turns_of e m x y = turns_of f m x y} =
    product n m; let nm = n * m in let w = spot x y nm in all_arrows b k.list_ m x y w; all_arrows a l.list_ m x y w; on_lifted n sides m x y; on_outline_edges nm x y k.shape; on_outline_def k.shape w; k.turns_told w; l.turns_told w in
  let even_e (c : corner) : {u : unit | starts e c = stops e c} = s.even c in let even_f (c : corner) : {u : unit | starts f c = stops f c} = z.even c in
  alike e f g turns even_e even_f p d
(* The edge of the other list that begins and ends where this one does. *)
let (partner_of @ total) (k : meets) (l : {l : meets | l.way_ === k.way_ && l.shape === k.shape}) (i : t) (a : {a : arrow | edge_at k.list_ i === Some a}) :
    {r : partner | edge_at l.list_ r.no_ === Some r.other && same_edge a r.other && same_edge r.other a} =
  let s = neat_of k (all_below l.list_) in let z = neat_of l (all_below k.list_) in let same (p : corner) (d : {d : corner | is_way d}) : {u : unit | leave s.edges p d = leave z.edges p d} = same_leave k l s z p d in
  let r = lifted_at (all_below l.list_) k.list_ i a in let e = lifted a r in let q = in_other s z same i e in let o = origin_of (all_below k.list_) l.list_ q.no q.edge_ in let b = o.arrow_ in
  ghost_ (let _ : {u : unit | all_below l.list_ * all_below k.list_ = all_below k.list_ * all_below l.list_} = () in same_told a b r o.r_; same_told b a o.r_ r); { no_ = q.no; other = b }
let rec (is_second @ total) (a : arrow) (l : arrow list) (j : t) (b : {b : arrow | edge_at l j === Some b && same_edge a b}) : {u : unit | has_second a l} =
  has_second_def a l; edge_at_def l j; match l with [] -> () | _ :: rest -> if j = 0Z then () else is_second a rest (j - 1Z) b
let rec (is_first @ total) (k : arrow list) (b : arrow) (i : t) (a : {a : arrow | edge_at k i === Some a && same_edge a b}) : {u : unit | has_first k b} =
  has_first_def k b; edge_at_def k i; match k with [] -> () | _ :: rest -> if i = 0Z then () else is_first rest b (i - 1Z) a
let rec (place_up @ total) (l : arrow list) (i : t) (a : {a : arrow | edge_at l i === Some a}) : {u : unit | 0Z <= i} = edge_at_def l i; match l with [] -> () | _ :: rest -> if i = 0Z then () else place_up rest (i - 1Z) a
let rec (all_second @ total) (k : arrow list) (l : arrow list) (each : ((i : t) -> (a : {a : arrow | edge_at k i === Some a}) -> {u : unit | has_second a l}) @ total) : {u : unit | each_second k l} =
  each_second_def k l; match k with [] -> () | a :: rest -> edge_at_def k 0Z; each 0Z a;
    let later (i : t) (b : {b : arrow | edge_at rest i === Some b}) : {u : unit | has_second b l} = place_up rest i b; let j = i + 1Z in edge_at_def k j; each j b in all_second rest l later
let rec (all_first @ total) (k : arrow list) (l : arrow list) (each : ((i : t) -> (b : {b : arrow | edge_at l i === Some b}) -> {u : unit | has_first k b}) @ total) : {u : unit | each_first k l} =
  each_first_def k l; match l with [] -> () | b :: rest -> edge_at_def l 0Z; each 0Z b;
    let later (i : t) (a : {a : arrow | edge_at rest i === Some a}) : {u : unit | has_first k a} = place_up rest i a; let j = i + 1Z in edge_at_def l j; each j a in all_first k rest later
(* The four conditions leave one set of edges. *)
let (one_set @ total) (k : meets) (l : {l : meets | l.way_ === k.way_ && l.shape === k.shape}) : {u : unit | same_edges k.list_ l.list_} =
  let kl = k.list_ in let ll = l.list_ in same_edges_def kl ll;
  let second (i : t) (a : {a : arrow | edge_at kl i === Some a}) : {u : unit | has_second a ll} = let r = partner_of k l i a in is_second a ll r.no_ r.other in
  let first (i : t) (b : {b : arrow | edge_at ll i === Some b}) : {u : unit | has_first kl b} = let r = partner_of l k i b in is_first kl b r.no_ r.other in
  all_second kl ll second; all_first kl ll first

(* {1 Lowest terms} *)

let (same_fraction @ total) (f : {f : Area_spec.fraction | is_lowest f}) (g : {g : Area_spec.fraction | is_lowest g && f.Area_spec.n * g.Area_spec.d = g.Area_spec.n * f.Area_spec.d}) : {u : unit | f === g} =
  is_lowest_def f; is_lowest_def g; let size (n : t) : {m : t | 0Z <= m && m = (if n < 0Z then 0Z - n else n)} = if n < 0Z then 0Z - n else n in
  let a = f.Area_spec.n in let b = f.Area_spec.d in let c = g.Area_spec.n in let d = g.Area_spec.d in let i = size a in let j = size c in
  product a d; product c b; Lowest_laws.scaled_divisor d i b; Lowest_laws.scaled_divisor b j d; let _ : {u : unit | d * i = b * j && d * b = b * d} = () in
  let _ : {u : unit | b = d} = () in let _ : {u : unit | d * (a - c) = 0Z} = () in product d (a - c)
let[@def transparent] lowest_point (p : point) : bool = is_lowest p.px && is_lowest p.py
let (cancel @ total) (x : t) (b : t) (z : t) (d : t) (k : {k : t | 0Z < k && (x * b) * k = (z * d) * k}) : {u : unit | x * b = z * d} = product (x * b - z * d) k; let _ : {u : unit | (x * b - z * d) * k = (x * b) * k - (z * d) * k} = () in ()
let (same_point_of @ total) (p : {p : point | lowest_point p}) (q : {q : point | lowest_point q}) (r : {r : t | 0Z < r && (let v = spot_of p in let w = spot_of q in v.Sort_laws.x_ * (r * w.Sort_laws.n_) = w.Sort_laws.x_ * (v.Sort_laws.n_ * r) && v.Sort_laws.y_ * (r * w.Sort_laws.n_) = w.Sort_laws.y_ * (v.Sort_laws.n_ * r))}) : {u : unit | p === q} =
  is_lowest_def p.px; is_lowest_def p.py; is_lowest_def q.px; is_lowest_def q.py; spot_of_def p; spot_of_def q;
  let a = p.px.Area_spec.n in let b = p.px.Area_spec.d in let c = p.py.Area_spec.n in let d = p.py.Area_spec.d in let e = q.px.Area_spec.n in let f = q.px.Area_spec.d in let g = q.py.Area_spec.n in let h = q.py.Area_spec.d in
  product b d; product f h; whole_of_def (b * d); whole_of_def (f * h); product d h; let dh = d * h in product dh r; product b f; let bf = b * f in product bf r;
  let five (x : t) (d : t) (r : t) (f : t) (h : t) : {u : unit | (x * d) * (r * (f * h)) = (x * f) * ((d * h) * r) && (x * d) * ((f * h) * r) = (x * f) * ((d * h) * r)} =
    let _ : {u : unit | (x * d) * (f * h) = (x * f) * (d * h)} = () in let s = f * h in let y = x * d in let _ : {u : unit | y * (r * s) = (y * s) * r && y * (s * r) = (y * s) * r} = () in let z = x * f in let w = d * h in let _ : {u : unit | z * (w * r) = (z * w) * r} = () in () in
  five a d r f h; five e h r b d; cancel a f e b (dh * r); five c b r h f; five g f r d b; cancel c h g d (bf * r); same_fraction p.px q.px; same_fraction p.py q.py
let[@def transparent] lowest_arrow (a : arrow) : bool = lowest_point a.from_ && lowest_point a.to_
let (same_arrow @ total) (a : {a : arrow | lowest_arrow a}) (b : {b : arrow | lowest_arrow b && same_edge a b}) : {u : unit | a === b} =
  same_edge_def a b; let v = spot_of b.from_ in let w = spot_of b.to_ in begins_at_def a v; ends_at_def a w; laid_out_def a v; laid_out_def a w; let i = (spot_of a.from_).Sort_laws.n_ in let j = (spot_of a.to_).Sort_laws.n_ in
  same_point_of a.from_ b.from_ j; let _ : {u : unit | i * j = j * i} = () in same_point_of a.to_ b.to_ i

(* {1 In order} *)

let (less_told @ total) (p : {p : Area_spec.fraction | is_lowest p}) (q : {q : Area_spec.fraction | is_lowest q}) (r : {r : Area_spec.fraction | is_lowest r}) :
    {u : unit | not (is_less p q && is_less q r) || is_less p r} =
  is_lowest_def p; is_lowest_def q; is_lowest_def r; is_less_def p q; is_less_def q r; is_less_def p r; let a = p.Area_spec.n in let b = p.Area_spec.d in let c = q.Area_spec.n in let d = q.Area_spec.d in let e = r.Area_spec.n in let f = r.Area_spec.d in
  scaled f (a * d) (c * b); scaled b (c * f) (e * d); scaled d (a * f) (e * b); let _ : {u : unit | f * (a * d) = d * (a * f) && f * (c * b) = b * (c * f) && b * (e * d) = d * (e * b)} = () in ()
let (either_less @ total) (p : {p : Area_spec.fraction | is_lowest p}) (q : {q : Area_spec.fraction | is_lowest q}) : {u : unit | not (is_less p q && is_less q p) && (is_less p q || is_less q p || p === q)} =
  is_less_def p q; is_less_def q p; if is_less p q || is_less q p then () else same_fraction p q
let (none_between @ total) (a : {a : arrow | lowest_arrow a}) (b : {b : arrow | lowest_arrow b && not_after a b && not_after b a}) : {u : unit | a === b} =
  not_after_def a b; not_after_def b a; either_less a.from_.px b.from_.px; either_less a.from_.py b.from_.py; either_less a.to_.px b.to_.px; either_less a.to_.py b.to_.py
let (after_that @ total) (a : {a : arrow | lowest_arrow a}) (b : {b : arrow | lowest_arrow b && not_after a b}) (c : {c : arrow | lowest_arrow c && not_after b c}) : {u : unit | not_after a c} =
  not_after_def a b; not_after_def b c; not_after_def a c;
  let all (p : {p : Area_spec.fraction | is_lowest p}) (q : {q : Area_spec.fraction | is_lowest q}) (r : {r : Area_spec.fraction | is_lowest r}) :
      {u : unit | (not (is_less p q && is_less q r) || is_less p r) && not (is_less p q && is_less q p) && (is_less p q || is_less q p || p === q) && not (is_less q r && is_less r q) && (is_less q r || is_less r q || q === r) && not (is_less p r && is_less r p) && (is_less p r || is_less r p || p === r)} =
    less_told p q r; either_less p q; either_less q r; either_less p r in
  all a.from_.py b.from_.py c.from_.py; all a.from_.px b.from_.px c.from_.px; all a.to_.py b.to_.py c.to_.py; all a.to_.px b.to_.px c.to_.px

(* {1 One list} *)

let[@def transparent] same_number (p : Area_spec.fraction) (q : Area_spec.fraction) : bool = p.Area_spec.n = q.Area_spec.n && p.Area_spec.d = q.Area_spec.d
let[@def] is_same (a : arrow) (b : arrow) : bool = same_number a.from_.px b.from_.px && same_number a.from_.py b.from_.py && same_number a.to_.px b.to_.px && same_number a.to_.py b.to_.py
let (is_same_told @ total) (a : arrow) (b : arrow) : {u : unit | is_same a b === (a === b)} = is_same_def a b
let[@def] rec many (l : arrow list) (x : arrow) : t = match l with [] -> 0Z | a :: rest -> one_if (is_same a x) + many rest x
let rec (many_up @ total) (l : arrow list) (x : arrow) : {u : unit | 0Z <= many l x} = many_def l x; match l with [] -> () | _ :: rest -> many_up rest x
let rec (lowest_there @ total) (l : {l : arrow list | all_lowest l}) (x : {x : arrow | 1Z <= many l x}) : {u : unit | lowest_arrow x} =
  many_def l x; all_lowest_def l; match l with [] -> () | b :: rest -> is_same_told b x; if is_same b x then () else lowest_there rest x
let rec (first_is_first @ total) (a : {a : arrow | lowest_arrow a}) (l : {l : arrow list | all_lowest l && (match l with [] -> true | b :: _ -> not_after a b) && all_in_order l}) (x : {x : arrow | 1Z <= many l x}) : {u : unit | not_after a x} =
  many_def l x; all_lowest_def l; all_in_order_def l; match l with [] -> () | b :: rest -> is_same_told b x; if is_same b x then () else begin first_is_first b rest x; lowest_there rest x; after_that a b x end
let rec (same_list @ total) (k : {k : arrow list | all_lowest k && all_in_order k}) (l : {l : arrow list | all_lowest l && all_in_order l}) (even : ((x : arrow) -> {u : unit | many k x = many l x}) @ total) : {u : unit | k === l} =
  all_lowest_def k; all_lowest_def l; all_in_order_def k; all_in_order_def l;
  match k with
  | [] -> (match l with [] -> () | b :: rest -> even b; many_def k b; many_def l b; many_up rest b; is_same_told b b)
  | a :: k_later -> even a; many_def k a; many_def l a; many_up k_later a; is_same_told a a;
    (match l with [] -> () | b :: l_later -> even b; many_def k b; many_def l b; many_up l_later b; is_same_told b b; is_same_told a b; is_same_told b a;
      (if is_same a b then () else begin first_is_first a k_later b; first_is_first b l_later a; none_between a b end);
      let later (x : arrow) : {u : unit | many k_later x = many l_later x} = even x; many_def k x; many_def l x in same_list k_later l_later later)

(* {1 Each edge once} *)

let rec (where @ total) (l : arrow list) (x : {x : arrow | 1Z <= many l x}) : {r : t | edge_at l r === Some x} =
  ghost_ (many_def l x);
  match l with [] -> 0Z | a :: rest -> ghost_ (is_same_told a x); if is_same a x then begin ghost_ (edge_at_def l 0Z); 0Z end else begin let r = where rest x in ghost_ (place_up rest r x; edge_at_def l (r + 1Z)); r + 1Z end
let rec (there @ total) (l : arrow list) (i : t) (x : {x : arrow | edge_at l i === Some x}) : {u : unit | 1Z <= many l x} =
  edge_at_def l i; many_def l x; match l with [] -> () | a :: rest -> is_same_told a x; many_up rest x; if i = 0Z then () else there rest (i - 1Z) x
let rec (at_most_once @ total) (l : arrow list) (x : arrow) (twice : ((i : {i : t | edge_at l i === Some x}) -> (j : {j : t | i <> j && edge_at l j === Some x}) -> {u : unit | false}) @ total) : {u : unit | many l x <= 1Z} =
  many_def l x; match l with [] -> () | a :: rest -> is_same_told a x;
    let later (i : {i : t | edge_at rest i === Some x}) (j : {j : t | i <> j && edge_at rest j === Some x}) : {u : unit | false} = place_up rest i x; place_up rest j x; let s = i + 1Z in let t_ = j + 1Z in edge_at_def l s; edge_at_def l t_; twice s t_ in
    at_most_once rest x later; if is_same a x && 1Z <= many rest x then begin let r = where rest x in place_up rest r x; let s = r + 1Z in edge_at_def l 0Z; edge_at_def l s; twice 0Z s end else ()
let (once_each @ total) (k : meets) (x : arrow) : {u : unit | many k.list_ x <= 1Z} =
  let l = k.list_ in
  let twice (i : {i : t | edge_at l i === Some x}) (j : {j : t | i <> j && edge_at l j === Some x}) : {u : unit | false} =
    let s = neat_of k 1Z in let r = lifted_at 1Z l i x in let q = lifted_at 1Z l j x in let e = lifted x r in let f = lifted x q in product (below x) (r - q); let _ : {u : unit | below x * (r - q) = below x * r - below x * q} = () in
    s.long i e; from_its_ends e; let d = way e in let p = e.a in two_leave s i j e f p d in
  at_most_once l x twice
(* In lowest terms and in order they leave one list. *)
let (one_list @ total) (k : {k : meets | written k.list_}) (l : {l : meets | l.way_ === k.way_ && l.shape === k.shape && written l.list_}) : {u : unit | k.list_ === l.list_} =
  let kl = k.list_ in let ll = l.list_ in written_def kl; written_def ll;
  let into (a : {a : meets | written a.list_}) (b : {b : meets | b.way_ === a.way_ && b.shape === a.shape && written b.list_}) (x : {x : arrow | 1Z <= many a.list_ x}) : {u : unit | 1Z <= many b.list_ x} =
    let al = a.list_ in let bl = b.list_ in written_def al; written_def bl; let i = where al x in let r = partner_of a b i x in let y = r.other in there bl r.no_ y; lowest_there al x; lowest_there bl y; same_arrow x y in
  let even (x : arrow) : {u : unit | many kl x = many ll x} =
    once_each k x; once_each l x; many_up kl x; many_up ll x; (if 1Z <= many kl x then into k l x else ()); if 1Z <= many ll x then into l k x else () in
  same_list kl ll even

(* {1 A point inside}  A list with an edge is that of an outline with a point inside that is on none of its sides: on one of the two sides of the edge there is one. *)

let (point_inside @ total) (k : {k : meets | match k.list_ with [] -> false | _ -> true}) : {w : location | not (on_outline k.shape w) && is_in_shape k.way_ k.shape w} =
  let l = k.list_ in let s = neat_of k 1Z in let e = (match s.edges with [] -> let z = { x = 0Z; y = 0Z } in { a = z; b = z } | e :: _ -> e) in let edges = s.edges in
  ghost_ (lifted_all_def 1Z l; item_def edges 0Z; s.long 0Z e; from_its_ends e);
  let n = all_below l in let sides = all_edges k.shape in let g = lifted_edges n sides in let p = e.a in let d = way e in let m = 2Z + size d.x + size d.y + bulk edges d + bulk g d in
  ghost_ (only_one s p 0Z e d; bulk_up edges d; bulk_up g d; product m m; product n (m * m));
  let q = step m p d in let level = d.y = 0Z in let mm = m * m in let nm = n * mm in
  let one = if level then spot (m * q.x) (m * q.y + 1Z) nm else spot (m * q.x - 1Z) (m * q.y) nm in let two = if level then spot (m * q.x) (m * q.y - 1Z) nm else spot (m * q.x + 1Z) (m * q.y) nm in
  ghost_ (let at (w : {w : location | w.Sort_laws.n_ = nm && not (some_on edges mm w.Sort_laws.x_ w.Sort_laws.y_) && not (some_on g mm w.Sort_laws.x_ w.Sort_laws.y_)}) :
        {u : unit | not (on_outline k.shape w) && turns_of edges mm w.Sort_laws.x_ w.Sort_laws.y_ = counted_if (is_in_shape k.way_ k.shape w)} =
      let x = w.Sort_laws.x_ in let y = w.Sort_laws.y_ in all_arrows 1Z l mm x y w; on_lifted n sides mm x y; on_outline_edges nm x y k.shape; on_outline_def k.shape w; k.turns_told w in
    if level then begin level_sum edges p d m; level_sum g p d m;
      let first = firsts edges in let last = lasts edges in let even (c : corner) : {u : unit | tally first c = tally last c} = ends_told edges c; s.even c in as_many_past p d m first last even end
    else begin slanted_sum edges p d m; slanted_sum g p d m end; at one; at two);
  if is_in_shape k.way_ k.shape one then one else two
