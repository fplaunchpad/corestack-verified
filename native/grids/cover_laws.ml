(* Section 2: which points a square of the grid has, and that each point of a shape is in exactly one of the squares of its grid. *)
open Bigint
open Outline_spec
open Cell_spec
open Grid_spec
open Point_laws
open Parity_laws
open Sort_laws
open Cell_laws
open Side_laws
open Held_laws
open In_laws
open Area_laws

(* {1 The frame has all corners} *)

let[@def] within (f : box) (c : corner) : bool = f.west <= c.x && c.x <= f.east && f.south <= c.y && c.y <= f.north
let[@def] rec ring_within (f : box) (r : ring) : bool = match r with [] -> true | c :: rest -> within f c && ring_within f rest
let[@def] rec part_within (f : box) (p : part) : bool = match p with [] -> true | r :: rest -> ring_within f r && part_within f rest
let[@def] rec outline_within (f : box) (o : outline) : bool = match o with [] -> true | p :: rest -> part_within f p && outline_within f rest
let[@def transparent] wider (f : box) (g : box option) : bool = match g with None -> true | Some g -> f.west <= g.west && g.east <= f.east && f.south <= g.south && g.north <= f.north
let[@def transparent] ring_ok (f : box option) (r : ring) : bool = match f with None -> true | Some f -> ring_within f r
let rec (ring_in_it @ total) (f : box) (r : ring) (g : {g : box option | wider f (ring_frame r g)}) : {u : unit | ring_within f r && wider f g} =
  ring_frame_def r g; ring_within_def f r; match r with [] -> () | c :: rest ->
    let h = ring_frame rest g in with_corner_def c h; within_def f c; (match h with None -> () | Some h -> least_def c.x h.west; most_def c.x h.east; least_def c.y h.south; most_def c.y h.north); ring_in_it f rest g
let rec (part_in_it @ total) (f : box) (p : part) (g : {g : box option | wider f (part_frame p g)}) : {u : unit | part_within f p && wider f g} =
  part_frame_def p g; part_within_def f p; match p with [] -> () | r :: rest -> ring_in_it f r (part_frame rest g); part_in_it f rest g
let rec (outline_in_it @ total) (f : box) (o : {o : outline | wider f (frame o)}) : {u : unit | outline_within f o} =
  frame_def o; outline_within_def f o; match o with [] -> () | p :: rest -> part_in_it f p (frame rest); outline_in_it f rest
(* Without a corner there is no frame. *)
let rec (no_ring_corner @ total) (r : ring) (g : {g : box option | match ring_frame r g with None -> true | Some _ -> false}) : {u : unit | r === [] && (match g with None -> true | Some _ -> false)} =
  ring_frame_def r g; match r with [] -> () | c :: rest -> with_corner_def c (ring_frame rest g)
let rec (no_corner @ total) (f : box) (p : part) (g : {g : box option | match part_frame p g with None -> true | Some _ -> false}) : {u : unit | part_within f p && (match g with None -> true | Some _ -> false)} =
  part_frame_def p g; part_within_def f p; match p with [] -> () | r :: rest -> no_ring_corner r (part_frame rest g); ring_within_def f r; no_corner f rest g
let rec (no_corner_at_all @ total) (f : box) (o : {o : outline | match frame o with None -> true | Some _ -> false}) : {u : unit | outline_within f o} =
  frame_def o; outline_within_def f o; match o with [] -> () | p :: rest -> no_corner f p (frame rest); no_corner_at_all f rest

(* {1 Sides}  West of the frame all sides are east of the point; east of it, or north or south, none counts. *)

(* The line of a side at a height between its ends is between the x of its ends. *)
let (side_between @ total) (p : t) (a : corner) (b : {b : corner | a.y < b.y}) (w : {w : height_spot | a.y * w.n_ <= w.y_ && w.y_ <= b.y * w.n_}) :
    {u : unit | let s = upright p a b in let v = s.cut * w.n_ + w.y_ * s.lean in least a.x b.x * w.n_ * s.rise <= v && v <= most a.x b.x * w.n_ * s.rise} =
  upright_def p a b; let n = w.n_ in let up = w.y_ - a.y * n in let lean = b.x - a.x in let rise = b.y - a.y in
  least_def a.x b.x; most_def a.x b.x; product up lean; product (rise * n - up) lean; product n rise;
  let _ : {u : unit | (upright p a b).cut * n + w.y_ * lean = a.x * n * rise + up * lean && b.x * n * rise = a.x * n * rise + up * lean + (rise * n - up) * lean} = () in ()
let[@def transparent] is_west (f : box) (w : height_spot) : bool = w.x_ < f.west * w.n_
let[@def transparent] is_beside (f : box) (w : height_spot) : bool = f.east * w.n_ <= w.x_ || w.y_ < f.south * w.n_ || f.north * w.n_ <= w.y_
let (one_framed @ total) (p : t) (a : corner) (b : {b : corner | a.y < b.y}) (f : {f : box | within f a && within f b}) (w : height_spot) :
    {u : unit | let s = upright p a b in (not (is_west f w) || not (spans s w) || west_of_side s w) && (not (is_beside f w) || not (counts s w))} =
  let s = upright p a b in upright_def p a b; within_def f a; within_def f b; counts_def s w; spans_def s w; west_of_side_def s w; let n = w.n_ in let rise = b.y - a.y in
  scaled n f.south a.y; scaled n b.y f.north; product n rise;
  if spans s w then begin
    side_between p a b w; least_def a.x b.x; most_def a.x b.x; let l = least a.x b.x in let m = most a.x b.x in
    scaled n f.west l; scaled n m f.east; scaled rise w.x_ (l * n); scaled rise (m * n) w.x_ end else ()
let[@def transparent] framed_told (q : t) (f : box) (k : side list) (more : side list) (w : height_spot) : bool = (not (is_west f w && all_east more w) || all_east k w) && (not (is_beside f w) || tally q k w = tally q more w)
let rec (path_framed @ total) (q : t) (p : t) (first : corner) (from : corner) (later : ring) (more : side list) (f : {f : box | within f first && within f from && ring_within f later}) (w : height_spot) :
    {u : unit | framed_told q f (sides_of p (path first from later) more) more w} =
  let l = path first from later in let k = sides_of p l more in path_def first from later; sides_of_def p l more; ring_within_def f later; all_east_def k w; tally_def q k w; sides_of_def p [] more;
  let one (b : {b : corner | within f b}) : {u : unit | (not (from.y < b.y) || (let s = upright p from b in (not (is_west f w) || not (spans s w) || west_of_side s w) && (not (is_beside f w) || not (counts s w))))
      && (not (b.y < from.y) || (let s = upright p b from in (not (is_west f w) || not (spans s w) || west_of_side s w) && (not (is_beside f w) || not (counts s w))))} =
    if from.y < b.y then one_framed p from b f w else if b.y < from.y then one_framed p b from f w else () in
  match later with [] -> one first | c :: rest -> one c; path_framed q p first c rest more f w
let rec (part_framed_ @ total) (q : t) (p : t) (g : part) (more : side list) (f : {f : box | part_within f g}) (w : height_spot) : {u : unit | framed_told q f (part_sides p g more) more w} =
  part_sides_def p g more; part_within_def f g;
  match g with [] -> () | h :: rest -> part_framed_ q p rest more f w; let next = part_sides p rest more in ring_edges_def h; ring_within_def f h; sides_of_def p [] next; (match h with [] -> () | c :: later -> path_framed q p c c later next f w)
let rec (sides_framed @ total) (q : t) (p : t) (side_step : t) (o : outline) (more : side list) (f : {f : box | outline_within f o}) (w : height_spot) : {u : unit | framed_told q f (outline_sides p side_step o more) more w} =
  outline_sides_def p side_step o more; outline_within_def f o;
  match o with [] -> () | g :: rest -> sides_framed q (p + side_step) side_step rest more f w; part_framed_ q p g (outline_sides (p + side_step) side_step rest more) f w
let (is_in_frame @ total) (o : outline) (f : {f : box | outline_within f o}) (w : {w : height_spot | holds o w}) : {u : unit | f.west * w.n_ <= w.x_ && w.x_ < f.east * w.n_ && f.south * w.n_ <= w.y_ && w.y_ < f.north * w.n_} =
  outline_in w o; let two = { one = o; two = [] } in let q = part_odd o 0Z 1Z w in odd_is_in o 0Z 1Z q w; odd_of_both two q w; let l = sides_of_both two in
  sides_of_both_def two; outline_sides_def (-1Z) (-1Z) [] []; sides_framed q 0Z 1Z o [] f w; all_east_def [] w; tally_def q [] w; odd_def 0Z;
  if is_west f w then begin west_of_both_outlines q two w; is_nothing_def (tally q l w) end else ()

(* {1 Squares} *)

(* A box has the points from its west side on and up to its east side, and from its south side on and up to its north side. *)
let[@def] in_box (q : box) (w : height_spot) : bool = q.west * w.n_ <= w.x_ && w.x_ < q.east * w.n_ && q.south * w.n_ <= w.y_ && w.y_ < q.north * w.n_
let (upright_edge @ total) (x : t) (a : t) (b : t) (w : height_spot) :
    {u : unit | crosses { a = { x = w.n_ * x; y = w.n_ * a }; b = { x = w.n_ * x; y = w.n_ * b } } w.x_ w.y_ === (w.x_ < w.n_ * x && ((w.n_ * a <= w.y_ && w.y_ < w.n_ * b) || (w.n_ * b <= w.y_ && w.y_ < w.n_ * a)))} =
  let e = { a = { x = w.n_ * x; y = w.n_ * a }; b = { x = w.n_ * x; y = w.n_ * b } } in crosses_def e w.x_ w.y_; left_def e w.x_ w.y_; let rise = w.n_ * b - w.n_ * a in
  product rise (w.x_ - w.n_ * x); let _ : {u : unit | left e w.x_ w.y_ = 0Z - rise * (w.x_ - w.n_ * x)} = () in ()
let (level_edge @ total) (a : t) (b : t) (y : t) (w : height_spot) : {u : unit | not (crosses { a = { x = w.n_ * a; y = w.n_ * y }; b = { x = w.n_ * b; y = w.n_ * y } } w.x_ w.y_)} = crosses_def { a = { x = w.n_ * a; y = w.n_ * y }; b = { x = w.n_ * b; y = w.n_ * y } } w.x_ w.y_
let (box_is @ total) (q : {q : box | q.west <= q.east && q.south <= q.north}) (w : height_spot) : {u : unit | holds (box_outline q) w === in_box q w} =
  let n = w.n_ in let x = w.x_ in let y = w.y_ in in_box_def q w; box_outline_def q;
  let c1 = { x = q.west; y = q.south } in let c2 = { x = q.east; y = q.south } in let c3 = { x = q.east; y = q.north } in let c4 = { x = q.west; y = q.north } in
  let d1 = { x = n * q.west; y = n * q.south } in let d2 = { x = n * q.east; y = n * q.south } in let d3 = { x = n * q.east; y = n * q.north } in let d4 = { x = n * q.west; y = n * q.north } in
  outline_times_def n [ [ [ c1; c2; c3; c4 ] ] ]; outline_times_def n []; part_times_def n [ [ c1; c2; c3; c4 ] ]; part_times_def n []; ring_times_def n [ c1; c2; c3; c4 ]; ring_times_def n [ c2; c3; c4 ]; ring_times_def n [ c3; c4 ]; ring_times_def n [ c4 ]; ring_times_def n [];
  in_outline_def [ [ [ d1; d2; d3; d4 ] ] ] x y; in_outline_def [] x y; in_part_def [ [ d1; d2; d3; d4 ] ] x y; in_part_def [] x y; ring_edges_def [ d1; d2; d3; d4 ];
  path_def d1 d1 [ d2; d3; d4 ]; path_def d1 d2 [ d3; d4 ]; path_def d1 d3 [ d4 ]; path_def d1 d4 [];
  let e1 = { a = d1; b = d2 } in let e2 = { a = d2; b = d3 } in let e3 = { a = d3; b = d4 } in let e4 = { a = d4; b = d1 } in
  odd_crossed_def [ e1; e2; e3; e4 ] x y; odd_crossed_def [ e2; e3; e4 ] x y; odd_crossed_def [ e3; e4 ] x y; odd_crossed_def [ e4 ] x y; odd_crossed_def [] x y;
  level_edge q.west q.east q.south w; level_edge q.east q.west q.north w; upright_edge q.east q.south q.north w; upright_edge q.west q.north q.south w; scaled n q.west q.east; scaled n q.south q.north

type square_no = { i_no : t; j_no : t }
let[@def transparent] in_square (f : box) (side : t) (i : t) (j : t) (w : height_spot) : bool = in_box (grid_square f side i j) w
(* The number of the square of a direction that has the number v / n: from [low] + k side on and up to [low] + (k + 1) side. *)
let (which_one @ total) (low : t) (high : t) (side : {s : t | 0Z < s}) (v : t) (n : {n : t | 0Z < n && low * n <= v && v < high * n}) :
    {k : t | 0Z <= k && k <= (high - low) / side && (low + k * side) * n <= v && v < (low + (k + 1Z) * side) * n} =
  let d = side * n in ghost_ (product side n); let k = (v - low * n) / d in
  ghost_ (let r = v - low * n in let _ : {u : unit | r = d * k + r mod d && 0Z <= r mod d && r mod d < d} = () in
    let _ : {u : unit | (low + k * side) * n = low * n + d * k && (low + (k + 1Z) * side) * n = low * n + d * k + d} = () in
    (if k < 0Z then product d (0Z - k - 1Z) else ());
    let _ : {u : unit | d * (0Z - k - 1Z) = 0Z - d * k - d} = () in
    let m = (high - low) / side in let _ : {u : unit | high - low = side * m + (high - low) mod side && (high - low) mod side < side} = () in
    if m < k then begin product side (k - m - 1Z); let _ : {u : unit | side * (k - m - 1Z) = side * k - side * m - side} = () in scaled n (high - low) (side * k); let _ : {u : unit | n * (side * k) = d * k && n * (high - low) = high * n - low * n} = () in () end else ()); k
let (square_of @ total) (o : outline) (f : {f : box | outline_within f o}) (side : {s : t | 0Z < s}) (w : {w : height_spot | holds o w}) :
    {s : square_no | 0Z <= s.i_no && s.i_no <= last_i f side && 0Z <= s.j_no && s.j_no <= last_j f side && in_square f side s.i_no s.j_no w} =
  ghost_ (is_in_frame o f w); let i_no = which_one f.west f.east side w.x_ w.n_ in let j_no = which_one f.south f.north side w.y_ w.n_ in
  ghost_ (last_i_def f side; last_j_def f side; grid_square_def f side i_no j_no; in_box_def (grid_square f side i_no j_no) w); { i_no; j_no }
let (one_number @ total) (low : t) (side : {s : t | 0Z < s}) (v : t) (n : {n : t | 0Z < n}) (k : {k : t | (low + k * side) * n <= v && v < (low + (k + 1Z) * side) * n}) (m : {m : t | (low + m * side) * n <= v && v < (low + (m + 1Z) * side) * n}) : {u : unit | k = m} =
  let d = side * n in product side n; let _ : {u : unit | (low + k * side) * n = low * n + d * k && (low + (k + 1Z) * side) * n = low * n + d * k + d && (low + m * side) * n = low * n + d * m && (low + (m + 1Z) * side) * n = low * n + d * m + d} = () in
  if k < m then begin product d (m - k - 1Z); let _ : {u : unit | d * (m - k - 1Z) = d * m - d * k - d} = () in () end else if m < k then begin product d (k - m - 1Z); let _ : {u : unit | d * (k - m - 1Z) = d * k - d * m - d} = () in () end else ()
let (one_square @ total) (f : box) (side : {s : t | 0Z < s}) (w : height_spot) (i : t) (j : {j : t | in_square f side i j w}) (k : t) (m : {m : t | in_square f side k m w}) : {u : unit | i = k && j = m} =
  grid_square_def f side i j; grid_square_def f side k m; in_box_def (grid_square f side i j) w; in_box_def (grid_square f side k m) w; one_number f.west side w.x_ w.n_ i k; one_number f.south side w.y_ w.n_ j m
