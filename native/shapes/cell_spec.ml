(* The plane cut into cells, from which areas are worked out: section 2, and "meet with an area above 0" of section 5. Definition, and the same functions
   are used by the second statement. cell_laws.ml proves what a cell is: all its points are alike, cells have no point in common, and what is in no cell is
   out, but for points on finitely many lines. *)
open Bigint
open Shape_spec

(* {1 Sides}  An edge that is not level, from the height [low] to the height [high]. At the height y it is at the x of ([cut] + y [lean]) / [rise].
   [climbs] is 1 when the edge goes north and -1 when it goes south, [weight] what its ring counts for in `side`. Holes are numbered from 1. *)

type side = { low : t; high : t; cut : t; lean : t; rise : t; of_part : t; of_ring : t; climbs : t; weight : t }
let[@def] upright (p : t) (r : t) (weight : t) (climbs : t) (a : corner) (b : corner) : side =
  { low = a.y; high = b.y; cut = a.x * (b.y - a.y) - a.y * (b.x - a.x); lean = b.x - a.x; rise = b.y - a.y; of_part = p; of_ring = r; climbs = climbs; weight = weight }
let[@def] rec sides_of (p : t) (r : t) (weight : t) (l : edge list) (more : side list) : side list =
  match l with
  | [] -> more
  | e :: rest ->
    let later = sides_of p r weight rest more in
    if e.a.y < e.b.y then upright p r weight 1Z e.a e.b :: later else if e.b.y < e.a.y then upright p r weight (-1Z) e.b e.a :: later else later
(* The rings from number [r] on. *)
let[@def] rec part_sides (p : t) (r : t) (l : part) (more : side list) : side list =
  match l with [] -> more | g :: rest -> sides_of p r (if r = 0Z then direction g else 0Z - direction g) (ring_edges g) (part_sides p (r + 1Z) rest more)
(* The parts are numbered from [p] on in steps of [step]. *)
let[@def] rec outline_sides (p : t) (step : t) (o : outline) (more : side list) : side list =
  match o with [] -> more | g :: rest -> part_sides p 0Z g (outline_sides (p + step) step rest more)

(* {1 Order}  [above] / [below] is a height, or minus the x of the side [of_] times a number that is the same for all sides. [below] is above 0. *)

type item = { above : t; below : t; of_ : side }
let[@def] nowhere (u : unit) : side = { low = 0Z; high = 0Z; cut = 0Z; lean = 0Z; rise = 1Z; of_part = 0Z; of_ring = 0Z; climbs = 0Z; weight = 0Z }
let[@def] height (above : t) (below : t) : item = { above = above; below = below; of_ = nowhere () }
let[@def] before (p : item) (q : item) : bool = p.above * q.below <= q.above * p.below

let[@def] rec size (l : item list) : t = match l with [] -> 0Z | _ :: later -> 1Z + size later
let rec (size_up @ total) (l : item list) : {u : unit | 0Z <= size l} = size_def l; match l with [] -> () | _ :: later -> size_up later
let[@def] rec merged (k : item list) (l : item list) : item list =
  match k with
  | [] -> l
  | p :: k_later ->
    (match l with
     | [] -> k
     | q :: l_later ->
       ghost_ (size_def k; size_def l; size_up k_later; size_up l_later);
       if before p q then p :: merged k_later (q :: l_later) else q :: merged (p :: k_later) l_later)
[@@decreases size k + size l]
let[@def] rec merged_by_two (l : item list list) : item list list =
  match l with [] -> [] | k :: later -> (match later with [] -> [ k ] | m :: rest -> merged k m :: merged_by_two rest)
let[@def] rec all_merged (l : item list list) : item list = match l with [] -> [] | k :: later -> merged k (all_merged later)
let[@def] rec merged_in (rounds : t) (l : item list list) : item list = if 0Z < rounds then merged_in (rounds - 1Z) (merged_by_two l) else all_merged l
[@@decreases if 0Z < rounds then rounds else 0Z]
let[@def] rec single (l : item list) : item list list = match l with [] -> [] | p :: later -> [ p ] :: single later
let[@def] sorted (l : item list) : item list = merged_in 24Z (single l)

(* {1 Heights}  Between two neighbouring heights of a strip no side begins, ends or crosses another one. *)

let[@def] inner (bottom : t) (top : t) (y : t) (rest : item list) : item list = if bottom < y && y < top then height y 1Z :: rest else rest
let[@def] rec side_ends (bottom : t) (top : t) (l : side list) (rest : item list) : item list =
  match l with [] -> rest | e :: later -> inner bottom top e.low (inner bottom top e.high (side_ends bottom top later rest))
(* Where the lines of two sides cross, when both sides are there and it is between [bottom] and [top]. *)
let[@def] crossing (bottom : t) (top : t) (e : side) (f : side) (rest : item list) : item list =
  let from = most bottom (most e.low f.low) in let upto = least top (least e.high f.high) in
  if from < upto then
    let turn = e.lean * f.rise - f.lean * e.rise in
    if turn = 0Z then rest
    else
      let v = f.cut * e.rise - e.cut * f.rise in let above = if turn < 0Z then 0Z - v else v in let below = if turn < 0Z then 0Z - turn else turn in
      if from * below < above && above < upto * below then height above below :: rest else rest
  else rest
let[@def] rec crossings_of (bottom : t) (top : t) (e : side) (l : side list) (rest : item list) : item list =
  match l with [] -> rest | f :: later -> crossing bottom top e f (crossings_of bottom top e later rest)
let[@def] rec crossings (bottom : t) (top : t) (l : side list) (rest : item list) : item list =
  match l with [] -> rest | e :: later -> crossings_of bottom top e later (crossings bottom top later rest)

(* {1 What is to the east}  At one height the sides are gone through from the east to the west. [odd] are the parts of which an odd number of sides was
   passed, [wound] the turns of the rings where these are not 0, and [sum] is the sum of turns times weight. *)

type wound = { p : t; r : t; k : t }
type passed = { odd : t list; wound : wound list; sum : t }
let[@def] start (u : unit) : passed = { odd = []; wound = []; sum = 0Z }
let[@def] rec has_number (l : t list) (v : t) : bool = match l with [] -> false | w :: rest -> w = v || has_number rest v
let[@def] rec without (l : t list) (v : t) : t list = match l with [] -> [] | w :: rest -> if w = v then without rest v else w :: without rest v
let[@def] rec turns_of (l : wound list) (p : t) (r : t) : t = match l with [] -> 0Z | w :: rest -> if w.p = p && w.r = r then w.k else turns_of rest p r
let[@def] rec without_ring (l : wound list) (p : t) (r : t) : wound list = match l with [] -> [] | w :: rest -> if w.p = p && w.r = r then without_ring rest p r else w :: without_ring rest p r
let[@def] pass (s : passed) (e : side) : passed =
  let k = turns_of s.wound e.of_part e.of_ring + e.climbs in let others = without_ring s.wound e.of_part e.of_ring in
  { odd = (if has_number s.odd e.of_part then without s.odd e.of_part else e.of_part :: s.odd);
    wound = (if k = 0Z then others else { p = e.of_part; r = e.of_ring; k = k } :: others); sum = s.sum + e.climbs * e.weight }

(* The parts from 0 up are those of the shape, and those below 0 are of the other one, if there is one. *)
let[@def] rec one_of_first (l : t list) : bool = match l with [] -> false | p :: rest -> 0Z <= p || one_of_first rest
let[@def] rec one_of_second (l : t list) : bool = match l with [] -> false | p :: rest -> p < 0Z || one_of_second rest
let[@def] rec hole_wound (all : wound list) (l : wound list) (p : t) : bool =
  match l with [] -> false | w :: rest -> (w.p = p && w.r <> 0Z && turns_of all p w.r <> 0Z) || hole_wound all rest p
let[@def] rec one_round (all : wound list) (l : wound list) : bool =
  match l with [] -> false | w :: rest -> (turns_of all w.p 0Z <> 0Z && not (hole_wound all all w.p)) || one_round all rest
let[@def] is_in (fill : fill) (s : passed) : bool = match fill with Odd -> one_of_first s.odd | Round -> one_round s.wound s.wound | Side -> 1Z <= s.sum

(* {1 Cells}  between two heights and two sides. [held] is what is to the east of its points. *)

type cell = { bottom : item; top : item; to_west : item; to_east : item; held : passed }

(* The sides that are there at the height [m] / [d], with minus their x there, times [d]. *)
let[@def] rec at_height (m : t) (d : t) (l : side list) : item list =
  match l with
  | [] -> []
  | e :: later -> if e.low * d <= m && m < e.high * d then { above = 0Z - (e.cut * d + m * e.lean); below = e.rise; of_ = e } :: at_height m d later else at_height m d later
(* [l] are the sides to the west of [e], and [held] is what was passed with [e]. *)
let[@def] rec row (bottom : item) (top : item) (held : passed) (e : item) (l : item list) (more : cell list) : cell list =
  match l with [] -> more | w :: rest -> { bottom = bottom; top = top; to_west = w; to_east = e; held = held } :: row bottom top (pass held w.of_) w rest more
let[@def transparent] mid_above (a : item) (b : item) : t = a.above * b.below + b.above * a.below
let[@def transparent] mid_below (a : item) (b : item) : t = 2Z * (a.below * b.below)
let[@def] slab (l : side list) (a : item) (b : item) (more : cell list) : cell list =
  match sorted (at_height (mid_above a b) (mid_below a b) l) with [] -> more | e :: rest -> row a b (pass (start ()) e.of_) e rest more
let[@def] rec slabs (l : side list) (a : item) (heights : item list) (more : cell list) : cell list =
  match heights with [] -> more | b :: later -> slab l a b (slabs l b later more)

let[@def] rec passing (bottom : t) (top : t) (l : side list) : side list =
  match l with [] -> [] | e :: later -> if e.low < top && bottom < e.high then e :: passing bottom top later else passing bottom top later
let[@def] strip (l : side list) (bottom : t) (top : t) (more : cell list) : cell list =
  let here = passing bottom top l in
  slabs here (height bottom 1Z) (sorted (side_ends bottom top here (crossings bottom top here [ height top 1Z ]))) more
(* Strips of the height [u] from [bottom] on, up to [top] or a little more. *)
let[@def] rec strips (l : side list) (u : t) (bottom : t) (top : t) : cell list =
  if 0Z < u && bottom < top then strip l bottom (bottom + u) (strips l u (bottom + u) top) else []
[@@decreases if bottom < top then top - bottom else 0Z]

let[@def] rec count (l : side list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + count rest
(* How high a strip is: with some sixteen sides in each there is little to compare. *)
let[@def] strip_height (l : side list) (bottom : t) (top : t) : t = (top - bottom) / (1Z + least (count l / 16Z) 1000Z) + 1Z
let[@def] rec lowest (v : t) (l : side list) : t = match l with [] -> v | e :: rest -> least e.low (lowest v rest)
let[@def] rec highest (v : t) (l : side list) : t = match l with [] -> v | e :: rest -> most e.high (highest v rest)

(* All cells of one outline. *)
let[@def] cells_of (o : outline) : cell list =
  let l = outline_sides 0Z 1Z o [] in
  match l with [] -> [] | e :: rest -> let bottom = lowest e.low rest in let top = highest e.high rest in strips l (strip_height (passing bottom top l) bottom top) bottom top
(* The cells of two outlines together, where both have sides. *)
let[@def] cells_of_both (o : outline) (p : outline) : cell list =
  let k = outline_sides 0Z 1Z o [] in let l = outline_sides (-1Z) (-1Z) p [] in
  match k, l with
  | e :: k_rest, f :: l_rest ->
    let bottom = most (lowest e.low k_rest) (lowest f.low l_rest) in let top = least (highest e.high k_rest) (highest f.high l_rest) in
    let all = outline_sides 0Z 1Z o l in strips all (strip_height (passing bottom top all) bottom top) bottom top
  | _ -> []

(* {1 Areas}  A cell has straight sides, so its area is its width at the middle times its height. Both are at least 0. *)

type fraction = { n : t; d : t }
let[@def] none_yet (u : unit) : fraction = { n = 0Z; d = 1Z }
let[@def] plus (a : fraction) (b : fraction) : fraction = if a.n = 0Z then b else if b.n = 0Z then a else { n = a.n * b.d + b.n * a.d; d = a.d * b.d }
let[@def] cell_area (c : cell) : fraction =
  let w = c.to_west in let e = c.to_east in
  { n = (w.above * e.below - e.above * w.below) * (c.top.above * c.bottom.below - c.bottom.above * c.top.below); d = (w.below * e.below) * mid_below c.bottom c.top * (c.top.below * c.bottom.below) }
let[@def] has_area (c : cell) : bool = 0Z < (cell_area c).n

(* The cells that are in one way and, with [but], not in the other. *)
let[@def] chosen (fill : fill) (but : fill option) (c : cell) : bool = is_in fill c.held && (match but with None -> true | Some other -> not (is_in other c.held))
let[@def] rec area_sum (fill : fill) (but : fill option) (l : cell list) : fraction =
  match l with [] -> none_yet () | c :: rest -> let more = area_sum fill but rest in if chosen fill but c then plus (cell_area c) more else more
let[@def] alike (c : cell) : bool = not (differ (is_in Odd c.held) (is_in Round c.held)) && not (differ (is_in Odd c.held) (is_in Side c.held))
let[@def] rec all_alike (l : cell list) : bool = match l with [] -> true | c :: rest -> (alike c || not (has_area c)) && all_alike rest
let[@def] rec some_common (l : cell list) : bool = match l with [] -> false | c :: rest -> (has_area c && one_of_first c.held.odd && one_of_second c.held.odd) || some_common rest
let[@def] share_area (o : outline) (p : outline) : bool = some_common (cells_of_both o p)

(* From square units to square centimetres on the ground, nearest: a square degree has 10^30 square units and [kx] [ky] / 100 square centimetres. *)
let[@def] in_cm2 (kx : t) (ky : t) (f : fraction) : t = let below = 100_000_000_000_000_000_000_000_000_000_000Z * f.d in (2Z * (kx * ky * f.n) + below) / (2Z * below)
