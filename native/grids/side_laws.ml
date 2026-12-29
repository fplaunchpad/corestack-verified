(* The number of sides of an outline that count for a point, part by part, is odd exactly when the point is in the part. *)
open Bigint
open Outline_spec
open Cell_spec
open Point_laws
open Parity_laws
open Sort_laws

(* {1 One edge}  The point is (x_ / n_, y_ / n_), and the edge is taken n_ times. *)

let[@def transparent] point_crosses (e : edge) (w : height_spot) : bool = crosses (times w.n_ e) w.x_ w.y_
let (taken_out @ total) (n : t) (ax : t) (ay : t) (lean : t) (rise : t) (x : t) (y : t) :
    {u : unit | (n * lean) * (y - n * ay) - (n * rise) * (x - n * ax) = n * (((ax * rise - ay * lean) * n + y * lean) - x * rise)} = ()
let (same_product @ total) (p : t) (q : t) (r : {r : t | r = p}) (s : {s : t | s = q}) : {u : unit | p * q = r * s} = ()
let (left_is @ total) (a : corner) (b : corner) (n : t) (x : t) (y : t) (v : {v : t | v = ((a.x * (b.y - a.y) - a.y * (b.x - a.x)) * n + y * (b.x - a.x)) - x * (b.y - a.y)}) : {u : unit | left (times n { a; b }) x y = n * v} =
  let g = times n { a; b } in let rise = b.y - a.y in let lean = b.x - a.x in times_def n { a; b }; left_def g x y; taken_out n a.x a.y lean rise x y;
  same_product (g.b.x - g.a.x) (y - g.a.y) (n * lean) (y - n * a.y); same_product (g.b.y - g.a.y) (x - g.a.x) (n * rise) (x - n * a.x)
let (upright_counts @ total) (p : t) (a : corner) (b : {b : corner | a.y < b.y}) (w : height_spot) : {u : unit | let e = upright p a b in counts e w === point_crosses { a; b } w && right_side e} =
  let e = upright p a b in let n = w.n_ in let g = times n { a; b } in let v = (e.cut * n + w.y_ * e.lean) - w.x_ * e.rise in
  upright_def p a b; left_is a b n w.x_ w.y_ v; product n v; let _ : {u : unit | (0Z < left g w.x_ w.y_) === (0Z < v)} = () in
  counts_def e w; spans_def e w; west_of_side_def e w; right_side_def e; crosses_def g w.x_ w.y_; scaled n a.y b.y; times_def n { a; b }
let (reversed @ total) (e : edge) (w : height_spot) : {u : unit | point_crosses { a = e.b; b = e.a } w === point_crosses e w} =
  let f = times w.n_ e in times_def w.n_ e; times_def w.n_ { a = e.b; b = e.a }; turned_def f; turned_same f w.x_ w.y_
let (level_never @ total) (e : {e : edge | e.a.y = e.b.y}) (w : height_spot) : {u : unit | not (point_crosses e w)} = times_def w.n_ e; crosses_def (times w.n_ e) w.x_ w.y_

let[@def transparent] alike_ (p : bool) (q : bool) : bool = if p then q else not q
let[@def] odd (v : t) : bool = v mod 2Z = 1Z
let (odd_sum @ total) (a : t) (b : t) : {u : unit | odd (a + b) === unlike (odd a) (odd b)} = odd_def a; odd_def b; odd_def (a + b)

(* What a list of edges of part [p] adds. *)
let[@def] adds (q : t) (p : t) (l : edge list) (w : height_spot) (m : t) : bool = if q = p then alike_ (odd m) (odd_at w.n_ l w.x_ w.y_) else m = 0Z
let rec (sides_add @ total) (q : t) (p : t) (l : edge list) (more : side list) (w : height_spot) :
    {u : unit | adds q p l w (tally q (sides_of p l more) w - tally q more w) && (not (Slab_laws.right_sides more) || Slab_laws.right_sides (sides_of p l more))} =
  let all = sides_of p l more in sides_of_def p l more; adds_def q p l w (tally q all w - tally q more w); odd_at_def w.n_ l w.x_ w.y_; odd_def 0Z; odd_def 1Z; Slab_laws.right_sides_def all;
  match l with
  | [] -> ()
  | e :: rest ->
    let later = sides_of p rest more in let m = tally q later w - tally q more w in
    sides_add q p rest more w; adds_def q p rest w m; odd_sum m 1Z;
    if e.a.y < e.b.y then begin let s = upright p e.a e.b in upright_counts p e.a e.b w; upright_def p e.a e.b; tally_def q all w; weight_at_def q s end
    else if e.b.y < e.a.y then begin let s = upright p e.b e.a in upright_counts p e.b e.a w; upright_def p e.b e.a; tally_def q all w; weight_at_def q s; reversed e w end
    else level_never e w

(* {1 One part} *)

let[@def] part_adds (q : t) (p : t) (g : part) (w : height_spot) (m : t) : bool = if q = p then alike_ (odd m) (part_at w.n_ g w.x_ w.y_) else m = 0Z
let rec (part_sides_told @ total) (q : t) (p : t) (g : part) (more : side list) (w : height_spot) :
    {u : unit | part_adds q p g w (tally q (part_sides p g more) w - tally q more w) && (not (Slab_laws.right_sides more) || Slab_laws.right_sides (part_sides p g more))} =
  let all = part_sides p g more in part_sides_def p g more; part_adds_def q p g w (tally q all w - tally q more w); part_at_def w.n_ g w.x_ w.y_; odd_def 0Z;
  match g with
  | [] -> ()
  | h :: rest ->
    let later = part_sides p rest more in let l = ring_edges h in part_sides_told q p rest more w; sides_add q p l later w;
    let m = tally q all w - tally q later w in let k = tally q later w - tally q more w in adds_def q p l w m; part_adds_def q p rest w k; odd_sum m k

(* {1 One outline}  Its parts are numbered from [p] on, up or down. *)

type side_step = {s : t | s = 1Z || s = -1Z}
let[@def] rec odd_part (o : outline) (p : t) (side_step : t) (k : t) (w : height_spot) : bool = match o with [] -> false | g :: rest -> if k = p then part_at w.n_ g w.x_ w.y_ else odd_part rest (p + side_step) side_step k w
let[@def] outline_adds (q : t) (p : t) (side_step : t) (o : outline) (w : height_spot) (m : t) : bool = alike_ (odd m) (odd_part o p side_step q w) && (not (0Z < (p - q) * side_step) || m = 0Z)
let rec (outline_sides_told @ total) (q : t) (p : t) (side_step : side_step) (o : outline) (more : side list) (w : height_spot) :
    {u : unit | outline_adds q p side_step o w (tally q (outline_sides p side_step o more) w - tally q more w) && (not (Slab_laws.right_sides more) || Slab_laws.right_sides (outline_sides p side_step o more))} =
  let all = outline_sides p side_step o more in outline_sides_def p side_step o more; outline_adds_def q p side_step o w (tally q all w - tally q more w); odd_def 0Z; odd_part_def o p side_step q w;
  match o with
  | [] -> ()
  | g :: rest ->
    let later = outline_sides (p + side_step) side_step rest more in outline_sides_told q (p + side_step) side_step rest more w; part_sides_told q p g later w;
    let m = tally q all w - tally q later w in let k = tally q later w - tally q more w in part_adds_def q p g w m; outline_adds_def q (p + side_step) side_step rest w k; odd_sum m k
