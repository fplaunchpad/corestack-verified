(* What the sides of an outline add up to for a point is what the outline says of it: parity of its parts, turns of its rings, and the sum of `side`. *)
open Bigint
open Shape_spec
open Cell_spec
open Point_laws
open Parity_laws
open Sort_laws

(* {1 One edge}  The point is (x_ / n_, y_ / n_), and the edge is taken n_ times. *)

let[@def transparent] point_crosses (e : edge) (w : height_spot) : bool = crosses (times w.n_ e) w.x_ w.y_
let (grouped @ total) (a : t) (b : t) (c : t) : {u : unit | (a * b) * c = a * (b * c)} = ()
let (spread @ total) (k : t) (v : t) (n : t) (a : t) : {u : unit | k * (v - n * a) = v * k - (a * k) * n} = ()
let (shared @ total) (n : t) (p : t) (q : t) : {u : unit | n * p - n * q = n * (p - q)} = ()
let (taken_out @ total) (n : t) (ax : t) (ay : t) (lean : t) (rise : t) (x : t) (y : t) :
    {u : unit | (n * lean) * (y - n * ay) - (n * rise) * (x - n * ax) = n * (((ax * rise - ay * lean) * n + y * lean) - x * rise)} =
  let p = lean * (y - n * ay) in let q = rise * (x - n * ax) in let v = ((ax * rise - ay * lean) * n + y * lean) - x * rise in
  grouped n lean (y - n * ay); grouped n rise (x - n * ax); shared n p q; spread lean y n ay; spread rise x n ax;
  let _ : {u : unit | (ax * rise - ay * lean) * n = (ax * rise) * n - (ay * lean) * n} = () in
  let _ : {u : unit | p - q = v} = () in Distance_laws.same_product n (p - q) n v
let (left_is @ total) (a : corner) (b : corner) (n : t) (x : t) (y : t) (v : {v : t | v = ((a.x * (b.y - a.y) - a.y * (b.x - a.x)) * n + y * (b.x - a.x)) - x * (b.y - a.y)}) : {u : unit | left (times n { a; b }) x y = n * v} =
  let g = times n { a; b } in let rise = b.y - a.y in let lean = b.x - a.x in times_def n { a; b }; left_def g x y; taken_out n a.x a.y lean rise x y;
  Distance_laws.same_product (g.b.x - g.a.x) (y - g.a.y) (n * lean) (y - n * a.y); Distance_laws.same_product (g.b.y - g.a.y) (x - g.a.x) (n * rise) (x - n * a.x)
let (upright_counts @ total) (p : t) (r : t) (wt : t) (c : t) (a : corner) (b : {b : corner | a.y < b.y}) (w : height_spot) : {u : unit | let e = upright p r wt c a b in counts e w === point_crosses { a; b } w && right_side e} =
  let e = upright p r wt c a b in let n = w.n_ in let g = times n { a; b } in let v = (e.cut * n + w.y_ * e.lean) - w.x_ * e.rise in
  upright_def p r wt c a b; left_is a b n w.x_ w.y_ v; product n v; let _ : {u : unit | (0Z < left g w.x_ w.y_) === (0Z < v)} = () in
  counts_def e w; spans_def e w; west_of_side_def e w; right_side_def e; crosses_def g w.x_ w.y_; scaled n a.y b.y; times_def n { a; b }
let (reversed @ total) (e : edge) (w : height_spot) : {u : unit | point_crosses { a = e.b; b = e.a } w === point_crosses e w} =
  let f = times w.n_ e in times_def w.n_ e; times_def w.n_ { a = e.b; b = e.a }; turned_def f; turned_same f w.x_ w.y_
let (level_never @ total) (e : {e : edge | e.a.y = e.b.y}) (w : height_spot) : {u : unit | not (point_crosses e w)} = times_def w.n_ e; crosses_def (times w.n_ e) w.x_ w.y_

let[@def] rec turns_at (l : edge list) (w : height_spot) : t = match l with [] -> 0Z | e :: rest -> turns_at rest w + (if point_crosses e w then climb e else 0Z)
let[@def transparent] alike_ (p : bool) (q : bool) : bool = if p then q else not q
let[@def] odd (v : t) : bool = v mod 2Z = 1Z
let (odd_sum @ total) (a : t) (b : t) : {u : unit | odd (a + b) === unlike (odd a) (odd b)} = odd_def a; odd_def b; odd_def (a + b)

(* What a list of edges of ring [r] of part [p] adds. *)
let[@def] adds (q : sum) (p : t) (r : t) (wt : t) (l : edge list) (w : height_spot) (m : t) : bool =
  match q with Of_part k -> if k = p then alike_ (odd m) (odd_at w.n_ l w.x_ w.y_) else m = 0Z | Of_ring (k, s) -> m = (if k = p && s = r then turns_at l w else 0Z) | Weighted -> m = wt * turns_at l w
let rec (sides_add @ total) (q : sum) (p : t) (r : t) (wt : t) (l : edge list) (more : side list) (w : height_spot) :
    {u : unit | adds q p r wt l w (tally q (sides_of p r wt l more) w - tally q more w) && (not (Slab_laws.right_sides more) || Slab_laws.right_sides (sides_of p r wt l more))} =
  let all = sides_of p r wt l more in sides_of_def p r wt l more; adds_def q p r wt l w (tally q all w - tally q more w); turns_at_def l w; odd_at_def w.n_ l w.x_ w.y_; odd_def 0Z; odd_def 1Z; Slab_laws.right_sides_def all;
  match l with
  | [] -> ()
  | e :: rest ->
    let later = sides_of p r wt rest more in let m = tally q later w - tally q more w in
    sides_add q p r wt rest more w; adds_def q p r wt rest w m; climb_def e; odd_sum m 1Z;
    if e.a.y < e.b.y then begin
      let s = upright p r wt 1Z e.a e.b in upright_counts p r wt 1Z e.a e.b w; upright_def p r wt 1Z e.a e.b; tally_def q all w; weight_at_def q s;
      let _ : {u : unit | wt * (turns_at rest w + 1Z) = wt * turns_at rest w + wt} = () in () end
    else if e.b.y < e.a.y then begin
      let s = upright p r wt (-1Z) e.b e.a in upright_counts p r wt (-1Z) e.b e.a w; upright_def p r wt (-1Z) e.b e.a; tally_def q all w; weight_at_def q s; reversed e w;
      let _ : {u : unit | wt * (turns_at rest w - 1Z) = wt * turns_at rest w - wt} = () in () end
    else level_never e w

(* {1 One part}  Its rings are numbered from [r] on. *)

let[@def] ring_weight (r : t) (g : ring) : t = if r = 0Z then direction g else 0Z - direction g
(* The turns of the ring with the number [s], and the sum of all turns times weight. *)
let[@def] rec turns_of_ring (g : part) (r : t) (s : t) (w : height_spot) : t = match g with [] -> 0Z | h :: rest -> if s = r then turns_at (ring_edges h) w else turns_of_ring rest (r + 1Z) s w
let[@def] rec weighted_of (g : part) (r : t) (w : height_spot) : t = match g with [] -> 0Z | h :: rest -> ring_weight r h * turns_at (ring_edges h) w + weighted_of rest (r + 1Z) w
let[@def] part_adds (q : sum) (p : t) (g : part) (r : t) (w : height_spot) (m : t) : bool =
  match q with Of_part k -> if k = p then alike_ (odd m) (part_at w.n_ g w.x_ w.y_) else m = 0Z | Of_ring (k, s) -> m = (if k = p then turns_of_ring g r s w else 0Z) | Weighted -> m = weighted_of g r w
let rec (no_ring @ total) (g : part) (r : t) (s : {s : t | s < r}) (w : height_spot) : {u : unit | turns_of_ring g r s w = 0Z} = turns_of_ring_def g r s w; match g with [] -> () | _ :: rest -> no_ring rest (r + 1Z) s w
let rec (part_sides_told @ total) (q : sum) (p : t) (g : part) (r : t) (more : side list) (w : height_spot) :
    {u : unit | part_adds q p g r w (tally q (part_sides p r g more) w - tally q more w) && (not (Slab_laws.right_sides more) || Slab_laws.right_sides (part_sides p r g more))} =
  let all = part_sides p r g more in part_sides_def p r g more; part_adds_def q p g r w (tally q all w - tally q more w); part_at_def w.n_ g w.x_ w.y_; odd_def 0Z; weighted_of_def g r w;
  (match q with Of_ring (_, s) -> turns_of_ring_def g r s w | _ -> ());
  match g with
  | [] -> ()
  | h :: rest ->
    let later = part_sides p (r + 1Z) rest more in let wt = ring_weight r h in let l = ring_edges h in ring_weight_def r h;
    part_sides_told q p rest (r + 1Z) more w; sides_add q p r wt l later w; let m = tally q all w - tally q later w in let k = tally q later w - tally q more w in adds_def q p r wt l w m; part_adds_def q p rest (r + 1Z) w k; odd_sum m k;
    (match q with Of_ring (_, s) -> if s = r then no_ring rest (r + 1Z) s w else () | _ -> ())

(* {1 One outline}  Its parts are numbered from [p] on, up or down. *)

type side_step = {s : t | s = 1Z || s = -1Z}
let[@def] rec odd_part (o : outline) (p : t) (side_step : t) (k : t) (w : height_spot) : bool = match o with [] -> false | g :: rest -> if k = p then part_at w.n_ g w.x_ w.y_ else odd_part rest (p + side_step) side_step k w
let[@def] rec ring_of_part (o : outline) (p : t) (side_step : t) (k : t) (s : t) (w : height_spot) : t = match o with [] -> 0Z | g :: rest -> if k = p then turns_of_ring g 0Z s w else ring_of_part rest (p + side_step) side_step k s w
let[@def] rec weighted_all (o : outline) (w : height_spot) : t = match o with [] -> 0Z | g :: rest -> weighted_of g 0Z w + weighted_all rest w
let[@def] outline_adds (q : sum) (p : t) (side_step : t) (o : outline) (w : height_spot) (m : t) : bool =
  match q with Of_part k -> alike_ (odd m) (odd_part o p side_step k w) && (not (0Z < (p - k) * side_step) || m = 0Z) | Of_ring (k, s) -> m = ring_of_part o p side_step k s w && (not (0Z < (p - k) * side_step) || m = 0Z) | Weighted -> m = weighted_all o w
let rec (outline_sides_told @ total) (q : sum) (p : t) (side_step : side_step) (o : outline) (more : side list) (w : height_spot) :
    {u : unit | outline_adds q p side_step o w (tally q (outline_sides p side_step o more) w - tally q more w) && (not (Slab_laws.right_sides more) || Slab_laws.right_sides (outline_sides p side_step o more))} =
  let all = outline_sides p side_step o more in outline_sides_def p side_step o more; outline_adds_def q p side_step o w (tally q all w - tally q more w); odd_def 0Z; weighted_all_def o w;
  (match q with Of_part k -> odd_part_def o p side_step k w | Of_ring (k, s) -> ring_of_part_def o p side_step k s w | Weighted -> ());
  match o with
  | [] -> ()
  | g :: rest ->
    let later = outline_sides (p + side_step) side_step rest more in outline_sides_told q (p + side_step) side_step rest more w; part_sides_told q p g 0Z later w;
    let m = tally q all w - tally q later w in let k = tally q later w - tally q more w in part_adds_def q p g 0Z w m; outline_adds_def q (p + side_step) side_step rest w k; odd_sum m k
