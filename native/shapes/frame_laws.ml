(* The frame of an outline: the box from its lowest to its highest corner in each direction. A point in the outline is within it, not at its east side or
   its north side. *)
open Bigint
open Shape_spec
open Cell_spec
open Point_laws
open Parity_laws
open Sort_laws
open Cell_laws
open Side_laws
open Held_laws
open In_laws

let[@def] frames (f : box) (e : edge) : bool =
  f.west <= e.a.x && e.a.x <= f.east && f.west <= e.b.x && e.b.x <= f.east && f.south <= e.a.y && e.a.y <= f.north && f.south <= e.b.y && e.b.y <= f.north
let[@def] rec frames_all (f : box) (l : edge list) : bool = match l with [] -> true | e :: rest -> frames f e && frames_all f rest
let[@def transparent] wider (f : box) (g : box) : bool = f.west <= g.west && g.east <= f.east && f.south <= g.south && g.north <= f.north
let rec (frames_wider @ total) (f : box) (g : {g : box | wider f g}) (l : {l : edge list | frames_all g l}) : {u : unit | frames_all f l} =
  frames_all_def f l; frames_all_def g l; match l with [] -> () | e :: rest -> frames_def f e; frames_def g e; frames_wider f g rest
(* The frame of a list of edges. There is none for no edge. *)
let rec (frame_of @ total) (l : edge list) : {r : box option | match r with None -> l === [] | Some f -> frames_all f l} =
  match l with
  | [] -> None
  | e :: rest ->
    let here = { west = least e.a.x e.b.x; east = most e.a.x e.b.x; south = least e.a.y e.b.y; north = most e.a.y e.b.y } in
    ghost_ (least_def e.a.x e.b.x; most_def e.a.x e.b.x; least_def e.a.y e.b.y; most_def e.a.y e.b.y; frames_def here e);
    (match frame_of rest with
     | None -> ghost_ (frames_all_def here l; frames_all_def here []); Some here
     | Some g ->
       let f = { west = least here.west g.west; east = most here.east g.east; south = least here.south g.south; north = most here.north g.north } in
       ghost_ (least_def here.west g.west; most_def here.east g.east; least_def here.south g.south; most_def here.north g.north; frames_wider f g rest; frames_def f e; frames_all_def f l); Some f)

let rec (frames_two @ total) (f : box) (k : edge list) (l : edge list) : {u : unit | frames_all f (edges_and k l) === (frames_all f k && frames_all f l)} =
  edges_and_def k l; frames_all_def f k; frames_all_def f (edges_and k l); match k with [] -> () | _ :: rest -> frames_two f rest l

(* {1 Sides}  West of the frame all sides are east of the point; east of it, or north or south, none counts. *)

(* The line of a side at a height between its ends is between the x of its ends. *)
let (side_between @ total) (p : t) (r : t) (wt : t) (c : t) (a : corner) (b : {b : corner | a.y < b.y}) (w : {w : height_spot | a.y * w.n_ <= w.y_ && w.y_ <= b.y * w.n_}) :
    {u : unit | let s = upright p r wt c a b in let v = s.cut * w.n_ + w.y_ * s.lean in least a.x b.x * w.n_ * s.rise <= v && v <= most a.x b.x * w.n_ * s.rise} =
  upright_def p r wt c a b; let n = w.n_ in let up = w.y_ - a.y * n in let lean = b.x - a.x in let rise = b.y - a.y in
  least_def a.x b.x; most_def a.x b.x; product up lean; product (rise * n - up) lean; product n rise;
  let _ : {u : unit | (upright p r wt c a b).cut * n + w.y_ * lean = a.x * n * rise + up * lean && b.x * n * rise = a.x * n * rise + up * lean + (rise * n - up) * lean} = () in ()
let[@def transparent] is_west (f : box) (w : height_spot) : bool = w.x_ < f.west * w.n_
let[@def transparent] is_beside (f : box) (w : height_spot) : bool = f.east * w.n_ <= w.x_ || w.y_ < f.south * w.n_ || f.north * w.n_ <= w.y_
let (one_framed @ total) (q : sum) (p : t) (r : t) (wt : t) (c : t) (a : corner) (b : {b : corner | a.y < b.y}) (f : {f : box | frames f { a; b }}) (w : height_spot) :
    {u : unit | let s = upright p r wt c a b in (not (is_west f w) || not (spans s w) || west_of_side s w) && (not (is_beside f w) || not (counts s w))} =
  let s = upright p r wt c a b in upright_def p r wt c a b; frames_def f { a; b }; counts_def s w; spans_def s w; west_of_side_def s w; let n = w.n_ in let rise = b.y - a.y in
  scaled n f.south a.y; scaled n b.y f.north; product n rise;
  if spans s w then begin
    side_between p r wt c a b w; least_def a.x b.x; most_def a.x b.x; let l = least a.x b.x in let m = most a.x b.x in
    scaled n f.west l; scaled n m f.east; scaled rise w.x_ (l * n); scaled rise (m * n) w.x_ end else ()
let rec (ring_framed @ total) (q : sum) (p : t) (r : t) (wt : t) (l : edge list) (more : side list) (f : {f : box | frames_all f l}) (w : height_spot) :
    {u : unit | let k = sides_of p r wt l more in (not (is_west f w && all_east more w) || all_east k w) && (not (is_beside f w) || tally q k w = tally q more w)} =
  let k = sides_of p r wt l more in sides_of_def p r wt l more; frames_all_def f l; all_east_def k w; tally_def q k w;
  match l with
  | [] -> ()
  | e :: rest ->
    ring_framed q p r wt rest more f w; frames_def f e; frames_def f { a = e.b; b = e.a };
    if e.a.y < e.b.y then one_framed q p r wt 1Z e.a e.b f w else if e.b.y < e.a.y then one_framed q p r wt (-1Z) e.b e.a f w else ()
let rec (part_framed @ total) (q : sum) (p : t) (r : t) (g : part) (more : side list) (f : {f : box | frames_all f (part_edges g)}) (w : height_spot) :
    {u : unit | let k = part_sides p r g more in (not (is_west f w && all_east more w) || all_east k w) && (not (is_beside f w) || tally q k w = tally q more w)} =
  part_sides_def p r g more; part_edges_def g;
  match g with [] -> () | h :: rest ->
    frames_two f (ring_edges h) (part_edges rest); part_framed q p (r + 1Z) rest more f w;
    ring_framed q p r (if r = 0Z then direction h else 0Z - direction h) (ring_edges h) (part_sides p (r + 1Z) rest more) f w
let rec (sides_framed @ total) (q : sum) (p : t) (side_step : t) (o : outline) (more : side list) (f : {f : box | frames_all f (all_edges o)}) (w : height_spot) :
    {u : unit | let k = outline_sides p side_step o more in (not (is_west f w && all_east more w) || all_east k w) && (not (is_beside f w) || tally q k w = tally q more w)} =
  outline_sides_def p side_step o more; all_edges_def o;
  match o with [] -> () | g :: rest -> frames_two f (part_edges g) (all_edges rest); sides_framed q (p + side_step) side_step rest more f w; part_framed q p 0Z g (outline_sides (p + side_step) side_step rest more) f w

(* {1 A point in the outline} *)

let (in_frame @ total) (o : outline) (f : {f : box | frames_all f (all_edges o)}) (w : {w : height_spot | outline_at w.n_ o w.x_ w.y_}) :
    {u : unit | f.west * w.n_ <= w.x_ && w.x_ < f.east * w.n_ && f.south * w.n_ <= w.y_ && w.y_ < f.north * w.n_} =
  let two = { one = o; two = [] } in let k = part_odd o 0Z 1Z w in let q = Of_part k in odd_is_in o 0Z 1Z k w; odd_of_both two k w; let l = sides_of_both two in
  sides_of_both_def two; outline_sides_def (-1Z) (-1Z) [] []; sides_framed q 0Z 1Z o [] f w; all_east_def [] w; tally_def q [] w; odd_def 0Z;
  if is_west f w then begin west_of_both_outlines q two w; is_nothing_def q (tally q l w) end else ()
(* The same for a whole point. *)
let (whole_in_frame @ total) (o : outline) (f : {f : box | frames_all f (all_edges o)}) (x : t) (y : {y : t | in_outline o x y}) : {u : unit | f.west <= x && x < f.east && f.south <= y && y < f.north} =
  outline_whole 1Z o x y; in_frame o f { x_ = x; y_ = y; n_ = 1Z }
let (edge_in_frame @ total) (f : box) (e : {e : edge | frames f e}) (x : t) (y : {y : t | on_edge e x y}) : {u : unit | f.west <= x && x <= f.east && f.south <= y && y <= f.north} =
  frames_def f e; on_edge_def e x y; least_def e.a.x e.b.x; most_def e.a.x e.b.x; least_def e.a.y e.b.y; most_def e.a.y e.b.y
let rec (one_in_frame @ total) (f : box) (l : {l : edge list | frames_all f l}) (x : t) (y : {y : t | on_one l x y}) : {u : unit | f.west <= x && x <= f.east && f.south <= y && y <= f.north} =
  frames_all_def f l; on_one_def l x y; match l with [] -> () | e :: rest -> if on_edge e x y then edge_in_frame f e x y else one_in_frame f rest x y
let (belongs_in_frame @ total) (o : outline) (f : {f : box | frames_all f (all_edges o)}) (x : t) (y : {y : t | belongs o x y}) : {u : unit | f.west <= x && x <= f.east && f.south <= y && y <= f.north} =
  belongs_def o x y; if in_outline o x y then whole_in_frame o f x y else one_in_frame f (all_edges o) x y
(* An outline without an edge has no point. *)
let (nothing_there @ total) (o : {o : outline | all_edges o === []}) (x : t) (y : t) : {u : unit | not (belongs o x y)} =
  belongs_def o x y; on_one_def [] x y; let f = { west = x + 1Z; east = x + 1Z; south = 0Z; north = 0Z } in frames_all_def f []; if in_outline o x y then whole_in_frame o f x y else ()
