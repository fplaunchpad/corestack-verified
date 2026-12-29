(* What was passed east of a point says the same as the words of shape_spec.ml do for the point: in the outline, by turns, and by the sum. *)
open Bigint
open Shape_spec
open Cell_spec
open Point_laws
open Parity_laws
open Sort_laws
open Row_laws
open Side_laws
open Held_laws

(* {1 An outline taken n times} *)

let[@def transparent] ends_times (n : t) (c : corner) : corner = { x = n * c.x; y = n * c.y }
let rec (path_times @ total) (w : height_spot) (first : corner) (p : corner) (r : ring) :
    {u : unit | let l = path first p r in let m = path (ends_times w.n_ first) (ends_times w.n_ p) (ring_times w.n_ r) in odd_at w.n_ l w.x_ w.y_ === odd_crossed m w.x_ w.y_ && turns_at l w = turns m w.x_ w.y_ && circling m = w.n_ * w.n_ * circling l} =
  let n = w.n_ in let x = w.x_ in let y = w.y_ in let f = ends_times n first in let q = ends_times n p in let l = path first p r in let m = path f q (ring_times n r) in
  path_def first p r; ring_times_def n r; path_def f q (ring_times n r); odd_at_def n l x y; odd_crossed_def m x y; turns_at_def l w; turns_def m x y; circling_def l; circling_def m;
  odd_at_def n [] x y; odd_crossed_def [] x y; turns_at_def [] w; turns_def [] x y; circling_def [];
  let one (c : corner) : {u : unit | climb (times n { a = p; b = c }) = climb { a = p; b = c } && times n { a = p; b = c } === { a = ends_times n p; b = ends_times n c }
      && (n * p.x) * (n * c.y) - (n * c.x) * (n * p.y) = n * n * (p.x * c.y - c.x * p.y)} = times_def n { a = p; b = c }; climb_def { a = p; b = c }; climb_def (times n { a = p; b = c }); scaled n p.y c.y in
  match r with [] -> one first | c :: rest -> one c; path_times w first c rest; let _ : {u : unit | let k = circling (path first c rest) in n * n * (k + (p.x * c.y - c.x * p.y)) = n * n * k + n * n * (p.x * c.y - c.x * p.y)} = () in ()
let (ring_filled_told @ total) (w : height_spot) (r : ring) :
    {u : unit | let l = ring_edges r in let m = ring_edges (ring_times w.n_ r) in odd_at w.n_ l w.x_ w.y_ === odd_crossed m w.x_ w.y_ && turns_at l w = turns m w.x_ w.y_ && direction (ring_times w.n_ r) = direction r} =
  let n = w.n_ in ring_edges_def r; ring_times_def n r; ring_edges_def (ring_times n r); direction_def r; direction_def (ring_times n r); odd_at_def n [] w.x_ w.y_; odd_crossed_def [] w.x_ w.y_; turns_at_def [] w; turns_def [] w.x_ w.y_; circling_def [];
  match r with [] -> () | c :: rest -> path_times w c c rest; product n n; product (n * n) (circling (path c c rest))
let rec (part_in @ total) (w : height_spot) (g : part) : {u : unit | part_at w.n_ g w.x_ w.y_ === in_part (part_times w.n_ g) w.x_ w.y_} =
  part_at_def w.n_ g w.x_ w.y_; part_times_def w.n_ g; in_part_def (part_times w.n_ g) w.x_ w.y_; match g with [] -> () | r :: rest -> ring_filled_told w r; part_in w rest
let rec (outline_in @ total) (w : height_spot) (o : outline) : {u : unit | outline_at w.n_ o w.x_ w.y_ === in_outline (outline_times w.n_ o) w.x_ w.y_} =
  outline_at_def w.n_ o w.x_ w.y_; outline_times_def w.n_ o; in_outline_def (outline_times w.n_ o) w.x_ w.y_; match o with [] -> () | g :: rest -> part_in w g; outline_in w rest

(* {1 By the number of sides} *)

(* The part whose number of sides is odd. *)
let rec (part_odd @ total) (o : outline) (p : t) (side_step : side_step) (w : {w : height_spot | outline_at w.n_ o w.x_ w.y_}) : {k : t | odd_part o p side_step k w && 0Z <= (k - p) * side_step} =
  ghost_ (outline_at_def w.n_ o w.x_ w.y_);
  match o with [] -> p | g :: rest -> if part_at w.n_ g w.x_ w.y_ then begin ghost_ (odd_part_def o p side_step p w); p end else begin let k = part_odd rest (p + side_step) side_step w in ghost_ (odd_part_def o p side_step k w); k end
let rec (odd_is_in @ total) (o : outline) (p : t) (side_step : side_step) (k : t) (w : {w : height_spot | odd_part o p side_step k w}) : {u : unit | outline_at w.n_ o w.x_ w.y_ && 0Z <= (k - p) * side_step} =
  odd_part_def o p side_step k w; outline_at_def w.n_ o w.x_ w.y_; match o with [] -> () | g :: rest -> if k = p then () else odd_is_in rest (p + side_step) side_step k w
let rec (first_one @ total) (l : {l : t list | one_of_first l}) : {k : t | 0Z <= k && has_number l k} =
  ghost_ (one_of_first_def l); match l with [] -> 0Z | p :: rest -> if 0Z <= p then begin ghost_ (has_number_def l p); p end else begin let k = first_one rest in ghost_ (has_number_def l k); k end
let rec (second_one @ total) (l : {l : t list | one_of_second l}) : {k : t | k < 0Z && has_number l k} =
  ghost_ (one_of_second_def l); match l with [] -> -1Z | p :: rest -> if p < 0Z then begin ghost_ (has_number_def l p); p end else begin let k = second_one rest in ghost_ (has_number_def l k); k end
let rec (has_first @ total) (l : t list) (k : {k : t | has_number l k}) : {u : unit | if k < 0Z then one_of_second l else one_of_first l} =
  has_number_def l k; one_of_first_def l; one_of_second_def l; match l with [] -> () | p :: rest -> if p = k then () else has_first rest k

(* The sum over the sides of both, for part [k]: from 0 up it is one of the first outline, and below 0 one of the second. *)
let (odd_of_both @ total) (o : pair_of) (k : t) (w : height_spot) : {u : unit | odd (tally (Of_part k) (sides_of_both o) w) === (if 0Z <= k then odd_part o.one 0Z 1Z k w else odd_part o.two (-1Z) (-1Z) k w)} =
  let q = Of_part k in let l = outline_sides (-1Z) (-1Z) o.two [] in sides_of_both_def o; outline_sides_told q 0Z 1Z o.one l w; outline_sides_told q (-1Z) (-1Z) o.two [] w; tally_def q [] w;
  let m = tally q (sides_of_both o) w - tally q l w in outline_adds_def q 0Z 1Z o.one w m; outline_adds_def q (-1Z) (-1Z) o.two w (tally q l w); odd_def 0Z; odd_sum m (tally q l w);
  if 0Z <= k then (if odd_part o.two (-1Z) (-1Z) k w then odd_is_in o.two (-1Z) (-1Z) k w else ()) else (if odd_part o.one 0Z 1Z k w then odd_is_in o.one 0Z 1Z k w else ())
let (has_odd @ total) (g : range) (w : height_spot) (h : {h : held_by | fits g h w}) (k : t) : {u : unit | has_number (held_of g h).odd k === (if 0Z <= k then odd_part g.pair.one 0Z 1Z k w else odd_part g.pair.two (-1Z) (-1Z) k w)} =
  let q = Of_part k in agreed g w h q; agrees_def (held_of g h) q (tally q (sides_of_both g.pair) w); odd_of_both g.pair k w; odd_def (tally q (sides_of_both g.pair) w)
let (first_filled_told @ total) (g : range) (w : height_spot) (h : {h : held_by | fits g h w}) : {u : unit | one_of_first (held_of g h).odd === in_outline (outline_times w.n_ g.pair.one) w.x_ w.y_} =
  let l = (held_of g h).odd in let o = g.pair.one in outline_in w o;
  if one_of_first l then begin let k = first_one l in has_odd g w h k; odd_is_in o 0Z 1Z k w end
  else if outline_at w.n_ o w.x_ w.y_ then begin let k = part_odd o 0Z 1Z w in has_odd g w h k; has_first l k end else ()
let (second_told @ total) (g : range) (w : height_spot) (h : {h : held_by | fits g h w}) : {u : unit | one_of_second (held_of g h).odd === in_outline (outline_times w.n_ g.pair.two) w.x_ w.y_} =
  let l = (held_of g h).odd in let o = g.pair.two in outline_in w o;
  if one_of_second l then begin let k = second_one l in has_odd g w h k; odd_is_in o (-1Z) (-1Z) k w end
  else if outline_at w.n_ o w.x_ w.y_ then begin let k = part_odd o (-1Z) (-1Z) w in has_odd g w h k; has_first l k end else ()

(* {1 By turns}  of one outline alone. *)

let (ring_agrees @ total) (g : range) (w : height_spot) (h : {h : held_by | fits g h w && g.pair.two === []}) (k : t) (s : t) : {u : unit | turns_of (held_of g h).wound k s = ring_of_part g.pair.one 0Z 1Z k s w} =
  let q = Of_ring (k, s) in agreed g w h q; agrees_def (held_of g h) q (tally q (sides_of_both g.pair) w); sides_of_both_def g.pair; outline_sides_def (-1Z) (-1Z) [] []; outline_sides_told q 0Z 1Z g.pair.one [] w; tally_def q [] w;
  outline_adds_def q 0Z 1Z g.pair.one w (tally q (sides_of_both g.pair) w)
(* An entry stands for a ring whose turns are asked for and not 0. *)
let rec (has_entry @ total) (all : wound list) (l : wound list) (p : t) (s : {s : t | turns_of l p s <> 0Z}) : {u : unit | (not (s <> 0Z && turns_of all p s <> 0Z) || hole_wound all l p) && (s <> 0Z || turns_of all p 0Z = 0Z || hole_wound all all p || one_round all l)} =
  turns_of_def l p s; hole_wound_def all l p; one_round_def all l; match l with [] -> () | e :: rest -> if e.p = p && e.r = s then () else has_entry all rest p s
let rec (wound_hole @ total) (all : wound list) (l : wound list) (p : {p : t | hole_wound all l p}) : {s : t | s <> 0Z && turns_of all p s <> 0Z} =
  ghost_ (hole_wound_def all l p); match l with [] -> 1Z | e :: rest -> if e.p = p && e.r <> 0Z && turns_of all p e.r <> 0Z then e.r else wound_hole all rest p
let rec (round_entry @ total) (all : wound list) (l : {l : wound list | one_round all l}) : {p : t | turns_of all p 0Z <> 0Z && not (hole_wound all all p)} =
  ghost_ (one_round_def all l); match l with [] -> 0Z | e :: rest -> if turns_of all e.p 0Z <> 0Z && not (hole_wound all all e.p) then e.p else round_entry all rest

(* The part [k] is wound by its first ring, and its holes stand still. *)
let[@def] rec holes_still (g : part) (w : height_spot) : bool = match g with [] -> true | h :: rest -> turns_at (ring_edges h) w = 0Z && holes_still rest w
let[@def] round_part (g : part) (w : height_spot) : bool = match g with [] -> false | h :: holes -> turns_at (ring_edges h) w <> 0Z && holes_still holes w
let[@def] rec round_at (o : outline) (p : t) (k : t) (w : height_spot) : bool = match o with [] -> false | g :: rest -> if k = p then round_part g w else round_at rest (p + 1Z) k w
let rec (still_filled_told @ total) (g : part) (w : height_spot) : {u : unit | holes_still g w === still (part_times w.n_ g) w.x_ w.y_} =
  holes_still_def g w; part_times_def w.n_ g; still_def (part_times w.n_ g) w.x_ w.y_; match g with [] -> () | h :: rest -> ring_filled_told w h; still_filled_told rest w
let (round_part_told @ total) (g : part) (w : height_spot) : {u : unit | round_part g w === (match part_times w.n_ g with [] -> false | r :: holes -> turns (ring_edges r) w.x_ w.y_ <> 0Z && still holes w.x_ w.y_)} =
  round_part_def g w; part_times_def w.n_ g; match g with [] -> () | h :: holes -> ring_filled_told w h; still_filled_told holes w
let rec (round_above @ total) (o : outline) (p : t) (k : t) (w : {w : height_spot | round_at o p k w}) : {u : unit | p <= k} = round_at_def o p k w; match o with [] -> () | _ :: rest -> if k = p then () else round_above rest (p + 1Z) k w
let rec (round_found @ total) (o : outline) (p : t) (w : {w : height_spot | in_round (outline_times w.n_ o) w.x_ w.y_}) : {k : t | round_at o p k w} =
  ghost_ (outline_times_def w.n_ o; in_round_def (outline_times w.n_ o) w.x_ w.y_);
  match o with [] -> p | g :: rest -> ghost_ (round_part_told g w); if round_part g w then begin ghost_ (round_at_def o p p w); p end
    else begin let k = round_found rest (p + 1Z) w in ghost_ (round_at_def o p k w; round_above rest (p + 1Z) k w); k end
let rec (round_is @ total) (o : outline) (p : t) (k : t) (w : {w : height_spot | round_at o p k w}) : {u : unit | in_round (outline_times w.n_ o) w.x_ w.y_} =
  round_at_def o p k w; outline_times_def w.n_ o; in_round_def (outline_times w.n_ o) w.x_ w.y_; match o with [] -> () | g :: rest -> round_part_told g w; if k = p then () else round_is rest (p + 1Z) k w
let rec (holes_0 @ total) (g : part) (r : t) (s : t) (w : {w : height_spot | holes_still g w}) : {u : unit | turns_of_ring g r s w = 0Z} =
  holes_still_def g w; turns_of_ring_def g r s w; match g with [] -> () | _ :: rest -> holes_0 rest (r + 1Z) s w
let rec (round_rings @ total) (o : outline) (p : t) (k : t) (s : t) (w : {w : height_spot | round_at o p k w}) : {u : unit | (ring_of_part o p 1Z k s w = 0Z) === (s <> 0Z)} =
  round_at_def o p k w; ring_of_part_def o p 1Z k s w;
  match o with [] -> () | g :: rest -> if k = p then begin round_part_def g w; turns_of_ring_def g 0Z s w; match g with [] -> () | _ :: holes -> holes_0 holes 1Z s w end else round_rings rest (p + 1Z) k s w
let rec (hole_moves @ total) (g : part) (r : t) (w : {w : height_spot | not (holes_still g w)}) : {s : t | r <= s && turns_of_ring g r s w <> 0Z} =
  ghost_ (holes_still_def g w); match g with [] -> r | h :: rest -> if turns_at (ring_edges h) w <> 0Z then begin ghost_ (turns_of_ring_def g r r w); r end else begin let s = hole_moves rest (r + 1Z) w in ghost_ (turns_of_ring_def g r s w); s end
let rec (hole_found @ total) (o : outline) (p : t) (k : t) (w : {w : height_spot | ring_of_part o p 1Z k 0Z w <> 0Z && not (round_at o p k w)}) : {s : t | s <> 0Z && ring_of_part o p 1Z k s w <> 0Z} =
  ghost_ (ring_of_part_def o p 1Z k 0Z w; round_at_def o p k w);
  match o with [] -> 1Z | g :: rest ->
    if k = p then begin ghost_ (round_part_def g w; turns_of_ring_def g 0Z 0Z w); match g with [] -> 1Z | _ :: holes -> let s = hole_moves holes 1Z w in ghost_ (turns_of_ring_def g 0Z s w; ring_of_part_def o p 1Z k s w); s end
    else begin let s = hole_found rest (p + 1Z) k w in ghost_ (ring_of_part_def o p 1Z k s w); s end
let (round_filled_told @ total) (g : range) (w : height_spot) (h : {h : held_by | fits g h w && g.pair.two === []}) : {u : unit | let l = (held_of g h).wound in one_round l l === in_round (outline_times w.n_ g.pair.one) w.x_ w.y_} =
  let l = (held_of g h).wound in let o = g.pair.one in
  if one_round l l then begin
    let k = round_entry l l in ring_agrees g w h k 0Z;
    if round_at o 0Z k w then round_is o 0Z k w else begin let s = hole_found o 0Z k w in ring_agrees g w h k s; has_entry l l k s end end
  else if in_round (outline_times w.n_ o) w.x_ w.y_ then begin
    let k = round_found o 0Z w in ring_agrees g w h k 0Z; round_rings o 0Z k 0Z w; has_entry l l k 0Z;
    if hole_wound l l k then begin let s = wound_hole l l k in ring_agrees g w h k s; round_rings o 0Z k s w end else () end
  else ()

(* {1 By the sum} *)

let rec (holes_filled_told @ total) (g : part) (r : {r : t | 1Z <= r}) (w : height_spot) : {u : unit | weighted_of g r w = 0Z - holes_sum (part_times w.n_ g) w.x_ w.y_} =
  weighted_of_def g r w; part_times_def w.n_ g; holes_sum_def (part_times w.n_ g) w.x_ w.y_;
  match g with [] -> () | h :: rest -> ring_filled_told w h; ring_weight_def r h; holes_filled_told rest (r + 1Z) w; let _ : {u : unit | (0Z - direction h) * turns_at (ring_edges h) w = 0Z - direction h * turns_at (ring_edges h) w} = () in ()
let rec (sum_filled_told @ total) (o : outline) (w : height_spot) : {u : unit | weighted_all o w = side_sum (outline_times w.n_ o) w.x_ w.y_} =
  weighted_all_def o w; outline_times_def w.n_ o; side_sum_def (outline_times w.n_ o) w.x_ w.y_;
  match o with [] -> () | g :: rest -> sum_filled_told rest w; weighted_of_def g 0Z w; part_times_def w.n_ g; (match g with [] -> () | h :: holes -> ring_filled_told w h; ring_weight_def 0Z h; holes_filled_told holes 1Z w)
let (side_told @ total) (g : range) (w : height_spot) (h : {h : held_by | fits g h w && g.pair.two === []}) : {u : unit | (held_of g h).sum = side_sum (outline_times w.n_ g.pair.one) w.x_ w.y_} =
  let q = Weighted in agreed g w h q; agrees_def (held_of g h) q (tally q (sides_of_both g.pair) w); sides_of_both_def g.pair; outline_sides_def (-1Z) (-1Z) [] []; outline_sides_told q 0Z 1Z g.pair.one [] w; tally_def q [] w;
  outline_adds_def q 0Z 1Z g.pair.one w (tally q (sides_of_both g.pair) w); sum_filled_told g.pair.one w

(* {1 The three ways}  The point (x_ / n_, y_ / n_) is in the shape in the way [fill] exactly when what was passed says so. *)
let (filled_told @ total) (fill : fill) (g : range) (w : height_spot) (h : {h : held_by | fits g h w && g.pair.two === []}) : {u : unit | is_in fill (held_of g h) === is_filled fill (outline_times w.n_ g.pair.one) w.x_ w.y_} =
  is_in_def fill (held_of g h); is_filled_def fill (outline_times w.n_ g.pair.one) w.x_ w.y_; match fill with Odd -> first_filled_told g w h | Round -> round_filled_told g w h | Side -> side_told g w h
