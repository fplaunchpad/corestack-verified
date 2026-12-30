(* Section 4 of rule_3.md, the wide outline: what an outline and its margin hold of a polygon, of a line and of a place. Definition, and also the code but for faster fractions
   in wide_code.ml. It is a way to calculate. lean/wide proves what it finds, for the set of points that the rule describes: the area of the points in both, whether a line has a
   piece there, and whether a place is there. Edges, heights and strips are those of area_spec.ml in native/overlaps. *)
open Bigint
open Area_spec

let[@def] no (b : bool) : bool = if b then false else true

(* {1 The shape of the margin} *)

(* The largest whole number that is at most a / b + 1/2. *)
let[@def] near_whole (a : t) (b : t) : t = (2Z * a + b) / (2Z * b)
let[@def] arc_corner (m : t) (n : t) (j : t) : corner = { x = near_whole (m * (n * n - j * j)) (n * n + j * j); y = near_whole (2Z * m * n * j) (n * n + j * j) }
let[@def] turned (c : corner) : corner = { x = 0Z - c.y; y = c.x }
(* The corners with the numbers from [j] to [n] - 1, each with what comes of it by one, two and three turns. *)
let[@def] rec arc_corners (m : t) (n : t) (j : t) : corner list =
  if j < n then
    let a = arc_corner m n j in let b = turned a in let c = turned b in let d = turned c in
    a :: b :: c :: d :: arc_corners m n (j + 1Z)
  else []
[@@decreases if j < n then n - j else 0Z]

(* {1 The smallest convex shape}  From the lowest of its corners to the highest there are two ways, one along its east side and one along its west side. *)

let[@def] rec put_corner (c : corner) (l : corner list) : corner list = match l with [] -> [ c ] | d :: later -> if c.y <= d.y then c :: l else d :: put_corner c later
let[@def] rec by_height (l : corner list) : corner list = match l with [] -> [] | c :: later -> put_corner c (by_height later)
(* [q] is to the east of the line from [p] to [s], which goes to the north. *)
let[@def] bulges (p : corner) (q : corner) (s : corner) : bool = (q.y - p.y) * (s.x - p.x) < (q.x - p.x) * (s.y - p.y)
(* The way along the east side, with one more corner [p] in front, that is not above the others. *)
let[@def] rec with_start (p : corner) (way : corner list) : corner list =
  match way with
  | [] -> [ p ]
  | q :: later ->
    if p.y = q.y then (if p.x <= q.x then way else with_start p later)
    else (match later with [] -> p :: way | s :: _ -> if bulges p q s then p :: way else with_start p later)
let[@def] rec east_way (l : corner list) : corner list = match l with [] -> [] | c :: later -> with_start c (east_way later)
let[@def] rec mirrored (l : corner list) : corner list = match l with [] -> [] | c :: later -> { x = 0Z - c.x; y = c.y } :: mirrored later
let[@def] west_way (l : corner list) : corner list = mirrored (east_way (mirrored l))
let[@def] rec corners_put (l : corner list) (rest : corner list) : corner list = match l with [] -> rest | c :: later -> put_corner c (corners_put later rest)
(* The corners of the margin that count, by their height. *)
let[@def] rim (m : t) (n : t) : corner list = let l = by_height (arc_corners m n 0Z) in corners_put (east_way l) (west_way l)

(* {1 The piece of an edge}  The smallest convex shape that holds the margin at both ends of the edge. *)

let[@def] rec moved (by : corner) (l : corner list) : corner list = match l with [] -> [] | c :: later -> { x = c.x + by.x; y = c.y + by.y } :: moved by later
let[@def] rec corners (l : corner list) : t = match l with [] -> 0Z | _ :: later -> 1Z + corners later
let rec (corners_least @ total) (l : corner list) : {u : unit | 0Z <= corners l} = corners_def l; match l with [] -> () | _ :: later -> corners_least later
let[@def] rec both_put (a : corner list) (b : corner list) : corner list =
  match a with
  | [] -> b
  | c :: a_later ->
    (match b with
     | [] -> a
     | d :: b_later ->
       ghost_ (corners_def a; corners_def b; corners_least a_later; corners_least b_later);
       if c.y <= d.y then c :: both_put a_later (d :: b_later) else d :: both_put (c :: a_later) b_later)
[@@decreases corners a + corners b]
type piece = { bottom : t; top : t; east_side : edge list; west_side : edge list }
let[@def] first_height (l : corner list) : t = match l with [] -> 0Z | c :: _ -> c.y
let[@def] rec last_height (l : corner list) : t = match l with [] -> 0Z | c :: later -> (match later with [] -> c.y | _ :: _ -> last_height later)
let[@def] rec way_edges (l : corner list) : edge list = match l with [] -> [] | a :: later -> (match later with [] -> [] | b :: _ -> upward 0Z a b :: way_edges later)
let[@def] piece_of (r : corner list) (a : corner) (b : corner) : piece =
  let l = both_put (moved a r) (moved b r) in { bottom = first_height l; top = last_height l; east_side = way_edges (east_way l); west_side = way_edges (west_way l) }

(* {1 The region}  For each part of the outline its box and its edges, and for each edge its ends and the box of its piece. *)

type wing = { wing_box : box; wing_edges : edge list }
type hem = { near_end : corner; far_end : corner; hem_box : box }
type widened = { wings : wing list; hems : hem list; round_it : corner list }

let[@def] rec wings_of (o : corner list list list) : wing list =
  match o with [] -> [] | p :: later -> { wing_box = part_box p Nothing; wing_edges = part_edges 0Z p [] } :: wings_of later
let[@def] hem_of (m : t) (a : corner) (b : corner) : hem = { near_end = a; far_end = b; hem_box = Box (least a.x b.x - m, most a.x b.x + m, least a.y b.y - m, most a.y b.y + m) }
let[@def] rec ring_hems (m : t) (first : corner) (a : corner) (later : corner list) (rest : hem list) : hem list =
  match later with [] -> hem_of m a first :: rest | b :: more -> hem_of m a b :: ring_hems m first b more rest
let[@def] rec part_hems (m : t) (rings : corner list list) (rest : hem list) : hem list =
  match rings with [] -> rest | r :: later -> (match r with [] -> part_hems m later rest | a :: more -> ring_hems m a a more (part_hems m later rest))
let[@def] rec all_hems (m : t) (o : corner list list list) : hem list = match o with [] -> [] | p :: later -> part_hems m p (all_hems m later)
let[@def] region_of (m : t) (n : t) (o : corner list list list) : widened =
  { wings = wings_of o; hems = (if 0Z < m then all_hems m o else []); round_it = (if 0Z < m then rim m n else []) }

(* {1 A place} *)

(* The point [x] / [d], [y] / [d] has the edge to its east. *)
let[@def] hits (e : edge) (x : t) (y : t) (d : t) : bool = e.low * d <= y && y < e.high * d && x * e.rise < e.cut * d + y * e.lean
let[@def] rec odd_hits (l : edge list) (x : t) (y : t) (d : t) : bool = match l with [] -> false | e :: later -> if hits e x y d then no (odd_hits later x y d) else odd_hits later x y d
let[@def] touches (a : box) (b : box) : bool =
  match a with Nothing -> false | Box (w, e, s, n) -> (match b with Nothing -> false | Box (w2, e2, s2, n2) -> w2 <= e && w <= e2 && s2 <= n && s <= n2)
let[@def] rec in_wing (l : wing list) (c : corner) : bool =
  match l with [] -> false | g :: later -> (touches g.wing_box (Box (c.x, c.x, c.y, c.y)) && odd_hits g.wing_edges c.x c.y 1Z) || in_wing later c

(* What a side asks of the point that is [t] of the way from [p] to [q]: that [start] + [t] [change] is not below 0. *)
type wish = { start : t; change : t }
let[@def] west_of (e : edge) (p : corner) (q : corner) : wish = { start = e.cut + p.y * e.lean - p.x * e.rise; change = (q.y - p.y) * e.lean - (q.x - p.x) * e.rise }
let[@def] east_of (e : edge) (p : corner) (q : corner) : wish = let w = west_of e p q in { start = 0Z - w.start; change = 0Z - w.change }
let[@def] rec east_wishes (l : edge list) (p : corner) (q : corner) (rest : wish list) : wish list = match l with [] -> rest | e :: later -> west_of e p q :: east_wishes later p q rest
let[@def] rec west_wishes (l : edge list) (p : corner) (q : corner) (rest : wish list) : wish list = match l with [] -> rest | e :: later -> east_of e p q :: west_wishes later p q rest
let[@def] wishes (g : piece) (p : corner) (q : corner) : wish list =
  { start = p.y - g.bottom; change = q.y - p.y } :: { start = g.top - p.y; change = p.y - q.y } :: east_wishes g.east_side p q (west_wishes g.west_side p q [])
let[@def] rec all_granted (l : wish list) : bool = match l with [] -> true | w :: later -> 0Z <= w.start && all_granted later
(* A piece has its whole border. *)
let[@def] in_piece (g : piece) (c : corner) : bool = all_granted (wishes g c c)
let[@def] rec in_hem (r : corner list) (l : hem list) (c : corner) : bool =
  match l with [] -> false | h :: later -> (touches h.hem_box (Box (c.x, c.x, c.y, c.y)) && in_piece (piece_of r h.near_end h.far_end) c) || in_hem r later c
let[@def] place_in (g : widened) (c : corner) : bool = in_wing g.wings c || in_hem g.round_it g.hems c

(* {1 A line}  An edge from [p] to [q], and how far on the way a point is: a fraction from 0 to 1. *)

(* What is left of the way from [low] to [high] when all wishes are granted has a length above 0. *)
let[@def] rec some_left (l : wish list) (low : fraction) (high : fraction) : bool =
  match l with
  | [] -> low.n * high.d < high.n * low.d
  | w :: later ->
    if w.change = 0Z then 0Z <= w.start && some_left later low high
    else if 0Z < w.change then (if low.n * w.change < (0Z - w.start) * low.d then some_left later { n = 0Z - w.start; d = w.change } high else some_left later low high)
    else if w.start * high.d < high.n * (0Z - w.change) then some_left later low { n = w.start; d = 0Z - w.change } else some_left later low high
let[@def] through_piece (g : piece) (p : corner) (q : corner) : bool = some_left (wishes g p q) { n = 0Z; d = 1Z } { n = 1Z; d = 1Z }
let[@def] box_of (p : corner) (q : corner) : box = Box (least p.x q.x, most p.x q.x, least p.y q.y, most p.y q.y)
let[@def] rec through_hem (r : corner list) (l : hem list) (p : corner) (q : corner) : bool =
  match l with [] -> false | h :: later -> (touches h.hem_box (box_of p q) && through_piece (piece_of r h.near_end h.far_end) p q) || through_hem r later p q

(* Where on the way a wish begins or ceases to be granted, when it is between the ends. *)
let[@def] turn_of (w : wish) (rest : place list) : place list =
  if w.change = 0Z then rest
  else
    let above = if 0Z < w.change then 0Z - w.start else w.start in let below = if 0Z < w.change then w.change else 0Z - w.change in
    if 0Z < above && above < below then { above; below; of_part = 0Z } :: rest else rest
let[@def] rec turns (l : edge list) (p : corner) (q : corner) (rest : place list) : place list =
  match l with
  | [] -> rest
  | e :: later -> turn_of { start = p.y - e.low; change = q.y - p.y } (turn_of { start = p.y - e.high; change = q.y - p.y } (turn_of (west_of e p q) (turns later p q rest)))
(* The edges that share a height with the edge from [p] to [q]. *)
let[@def] rec level_with (l : edge list) (low : t) (high : t) : edge list = match l with [] -> [] | e :: later -> if e.low <= high && low <= e.high then e :: level_with later low high else level_with later low high
(* The middle between two neighbours of a list is in the part, for some two that differ. Nothing changes between them. *)
let[@def] rec middle_in (l : edge list) (p : corner) (q : corner) (a : place) (behind : place list) : bool =
  match behind with
  | [] -> false
  | b :: later ->
    (a.above * b.below < b.above * a.below
     && (let m = a.above * b.below + b.above * a.below in let d = 2Z * a.below * b.below in odd_hits l (p.x * d + m * (q.x - p.x)) (p.y * d + m * (q.y - p.y)) d))
    || middle_in l p q b later
let[@def] through_wing (g : wing) (p : corner) (q : corner) : bool =
  touches g.wing_box (box_of p q)
  && (let l = level_with g.wing_edges (least p.y q.y) (most p.y q.y) in
      middle_in l p q { above = 0Z; below = 1Z; of_part = 0Z } (sorted (turns l p q [ { above = 1Z; below = 1Z; of_part = 0Z } ])))
let[@def] rec through_wings (l : wing list) (p : corner) (q : corner) : bool = match l with [] -> false | g :: later -> through_wing g p q || through_wings later p q
(* {1 The area that a polygon has in it}  A band of latitude is halved until few edges are left, or most of them go through both halves. A sheet is the edges of one part of the outline or of one piece: a point is in it when
   an odd number of them is to its east. Before each step a sheet loses what cannot count between the west and the east end of the polygon, and one that is inside another one is left
   out. A sheet that holds the whole width ends the search. *)

(* Where the line of an edge is at the height [y]: this, over its rise. *)
let[@def] line_at (e : edge) (y : t) : t = e.cut + y * e.lean
let[@def] not_east_of (e : edge) (f : edge) (y : t) : bool = line_at e y * f.rise <= line_at f y * e.rise
let[@def] spans (e : edge) (low : t) (high : t) : bool = e.low <= low && high <= e.high
(* The edge is to the west of [x], or to the east, wherever it is in the band. *)
let[@def] is_west (e : edge) (x : t) (low : t) (high : t) : bool = line_at e (most low e.low) <= x * e.rise && line_at e (least high e.high) <= x * e.rise
let[@def] is_east (e : edge) (x : t) (low : t) (high : t) : bool = x * e.rise <= line_at e (most low e.low) && x * e.rise <= line_at e (least high e.high)

(* An edge to the west of all is to the east of no point. Of the edges to the east of all only counts how many there are at a height: an edge begins to count at its lower end and ceases
   to at its upper end, and two such heights that are equal cancel. For each that is left there is one upright edge from there to the top of the band. *)
let[@def] rec ends_east (l : edge list) (west : t) (east : t) (low : t) (high : t) : t list =
  match l with
  | [] -> []
  | e :: later ->
    let rest = ends_east later west east low high in
    if no (is_west e west low high) && is_east e east low high then toggled (most low e.low) (toggled (least high e.high) rest) else rest
let[@def] rec uprights (l : t list) (x : t) (high : t) : edge list =
  match l with [] -> [] | y :: later -> if y < high then { part = 0Z; low = y; high; cut = x * (high - y); lean = 0Z; rise = high - y } :: uprights later x high else uprights later x high
let[@def] rec between (l : edge list) (west : t) (east : t) (low : t) (high : t) (rest : edge list) : edge list =
  match l with [] -> rest | e :: later -> if is_west e west low high || is_east e east low high then between later west east low high rest else e :: between later west east low high rest
let[@def] cropped (l : edge list) (west : t) (east : t) (low : t) (high : t) : edge list =
  let l = within low high l in between l west east low high (uprights (ends_east l west east low high) east high)

(* A sheet with one or two edges that go through the band and do not cross in it. Its points are those to the west of the first, and not of the second. No edge for any other sheet. *)
let[@def] strait_of (l : edge list) (low : t) (high : t) : edge list =
  match l with
  | [] -> []
  | a :: later ->
    if no (spans a low high) then []
    else
      (match later with
       | [] -> l
       | b :: more ->
         (match more with
          | [] ->
            if no (spans b low high) then []
            else if not_east_of a b low && not_east_of a b high then b :: a :: []
            else if not_east_of b a low && not_east_of b a high then l else []
          | _ :: _ -> []))
(* All points of the strait [g] are in the strait [h]. *)
let[@def] is_held (g : edge list) (h : edge list) (low : t) (high : t) : bool =
  match g with
  | [] -> false
  | last :: from ->
    (match h with
     | [] -> false
     | last2 :: from2 ->
       not_east_of last last2 low && not_east_of last last2 high
       && (match from2 with [] -> true | e2 :: _ -> (match from with [] -> false | e :: _ -> not_east_of e2 e low && not_east_of e2 e high)))
let[@def] rec some_holds (l : edge list list) (g : edge list) (low : t) (high : t) : bool = match l with [] -> false | h :: later -> is_held g (strait_of h low high) low high || some_holds later g low high
let[@def] rec not_held (l : edge list list) (g : edge list) (low : t) (high : t) : edge list list =
  match l with [] -> [] | h :: later -> if is_held (strait_of h low high) g low high then not_held later g low high else h :: not_held later g low high
let[@def] with_sheet (l : edge list) (others : edge list list) (low : t) (high : t) : edge list list =
  match l with
  | [] -> others
  | _ :: _ -> let g = strait_of l low high in if some_holds others g low high then others else l :: not_held others g low high
let[@def] rec sheets_left (l : edge list list) (west : t) (east : t) (low : t) (high : t) : edge list list =
  match l with [] -> [] | g :: later -> with_sheet (cropped g west east low high) (sheets_left later west east low high) low high
let[@def] rec some_full (l : edge list list) (east : t) (low : t) (high : t) : bool =
  match l with
  | [] -> false
  | g :: later -> (match strait_of g low high with [] -> false | last :: from -> (match from with [] -> is_east last east low high | _ :: _ -> false)) || some_full later east low high

let[@def] rec numbered (number : t) (l : edge list) (rest : edge list) : edge list =
  match l with [] -> rest | e :: later -> { part = number; low = e.low; high = e.high; cut = e.cut; lean = e.lean; rise = e.rise } :: numbered number later rest
(* The sheets have the numbers -1, -2, -3 and so on. *)
let[@def] rec sheet_edges (number : t) (l : edge list list) : edge list = match l with [] -> [] | g :: later -> numbered number g (sheet_edges (number - 1Z) later)
let[@def] rec edges_put (l : edge list) (rest : edge list) : edge list = match l with [] -> rest | e :: later -> e :: edges_put later rest
let[@def] rec more_than (n : t) (l : edge list) : bool = match l with [] -> n < 0Z | _ :: later -> n <= 0Z || more_than (n - 1Z) later
let[@def] rec edges_of (l : edge list) : t = match l with [] -> 0Z | _ :: later -> 1Z + edges_of later
(* Edges that go through the whole band are in both halves of it. When there are many of these, halving again and again would only make more work, and the band is taken as it is. *)
let[@def] halves_help (low : t) (high : t) (l : edge list) : bool =
  let middle = (low + high) / 2Z in 2Z * (edges_of (within low middle l) + edges_of (within middle high l)) <= 3Z * edges_of l
let[@def] rec band (rounds : t) (polygon : edge list) (sheets : edge list list) (west : t) (east : t) (low : t) (high : t) : fraction =
  let polygon = within low high polygon in
  let sheets = sheets_left sheets west east low high in
  match sheets with
  | [] -> zero ()
  | _ :: _ ->
    if some_full sheets east low high then strip true polygon low high
    else
      let all = edges_put polygon (sheet_edges (0Z - 1Z) sheets) in
      if 0Z < rounds && low + 1Z < high && more_than 24Z all && halves_help low high all then
        let middle = (low + high) / 2Z in
        reduced (plus (band (rounds - 1Z) polygon sheets west east low middle) (band (rounds - 1Z) polygon sheets west east middle high))
      else strip false all low high
[@@decreases if 0Z < rounds then rounds else 0Z]

(* The strips from number [j] on, which begins at the height [low], between the heights [south] and [north]. *)
let[@def] rec bands (u : t) (polygon : edge list) (sheets : edge list list) (west : t) (east : t) (south : t) (north : t) (j : t) (low : t) : fraction list =
  if 0Z < u && low < north then
    times (cell Steps j) (band 60Z polygon sheets west east (most low south) (least (low + u) north)) :: bands u polygon sheets west east south north (j + 1Z) (low + u)
  else []
[@@decreases if low < north then north - low else 0Z]
let[@def] banded (u : t) (polygon : edge list) (sheets : edge list list) (b : box) : fraction =
  match b with
  | Nothing -> zero ()
  | Box (west, east, south, north) -> if south < north then in_cm2 u (sum 24Z (bands u polygon sheets west east south north (south / u) (south / u * u))) else zero ()
let[@def] rec wings_near (b : box) (l : wing list) : edge list list = match l with [] -> [] | g :: later -> if apart b g.wing_box then wings_near b later else g.wing_edges :: wings_near b later
let[@def] rec pieces_near (b : box) (r : corner list) (l : hem list) : edge list list =
  match l with [] -> [] | h :: later -> if apart b h.hem_box then pieces_near b r later else let g = piece_of r h.near_end h.far_end in edges_put g.east_side g.west_side :: pieces_near b r later
let[@def] rec sheets_put (l : edge list list) (rest : edge list list) : edge list list = match l with [] -> rest | g :: later -> g :: sheets_put later rest
(* In square centimetres. A polygon that is all in the outline has nothing to look for in the margin. *)
let[@def] area_in (g : widened) (u : t) (polygon : corner list list list) : fraction =
  let b = shape_box polygon Nothing in let its = edges 0Z 1Z polygon [] in let outline = wings_near b g.wings in
  let first = banded u its outline b in
  match pieces_near b g.round_it g.hems with
  | [] -> first
  | h :: more -> if at_most (area Steps u polygon) first then first else banded u its (sheets_put outline (h :: more)) b
let[@def] decide (b : bool) : bool = no b
let[@def] edge_in (g : widened) (p : corner) (q : corner) : bool = (p.x = q.x || p.y = q.y) && (through_wings g.wings p q || through_hem g.round_it g.hems p q)
let[@def] rec way_in (g : widened) (l : corner list) : bool = match l with [] -> false | p :: later -> (match later with [] -> false | q :: _ -> edge_in g p q || way_in g later)
let[@def] rec line_in (g : widened) (l : corner list list) : bool = match l with [] -> false | w :: later -> way_in g w || line_in g later

