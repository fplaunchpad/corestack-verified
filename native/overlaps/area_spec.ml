(* The area of a shape, and the area that two shapes share, as one exact fraction.
   lean/Results.lean proves what these numbers are: the area, in the sense of measure theory, of the set of points
   that section 2 of the rule describes. lean/translate.py writes this file in Lean for that, so the theorems speak
   of the program that runs.

   A position is a whole number of units, of which a hundredth of a degree has [u]. *)
open Bigint

(* {1 Shapes} *)

type corner = { x : t; y : t }
type polygon = { key : t; parts : corner list list list }

(* {1 Fractions}  [n] / [d], where [d] is above 0. *)

type fraction = { n : t; d : t }

let[@def] zero (_ : unit) : fraction = { n = 0Z; d = 1Z }

let[@def] rec divisor (a : t) (b : t) : t = if 0Z < b then divisor b (a mod b) else a
[@@decreases if 0Z < b then b else 0Z]

let[@def] reduced (f : fraction) : fraction =
  let g = divisor (if f.n < 0Z then 0Z - f.n else f.n) f.d in
  if 1Z < g then { n = f.n / g; d = f.d / g } else f

let[@def] plus (a : fraction) (b : fraction) : fraction =
  if a.n = 0Z then b else if b.n = 0Z then a else { n = a.n * b.d + b.n * a.d; d = a.d * b.d }

(* The sum of neighbours, until one number is left, so that the numbers stay short. *)
let[@def] rec by_two (l : fraction list) : fraction list =
  match l with
  | [] -> []
  | a :: later -> (match later with [] -> [a] | b :: rest -> reduced (plus a b) :: by_two rest)

let[@def] rec one_by_one (l : fraction list) : fraction =
  match l with [] -> zero () | a :: later -> plus a (one_by_one later)

let[@def] rec sum (rounds : t) (l : fraction list) : fraction =
  if 0Z < rounds then sum (rounds - 1Z) (by_two l) else one_by_one l
[@@decreases if 0Z < rounds then rounds else 0Z]

(* {1 Edges}  An edge that is not level, of the part with the number [part], goes from the height [low] to the
   height [high]. At the height y it is at the x of ([cut] + y [lean]) / [rise]. *)

type edge = { part : t; low : t; high : t; cut : t; lean : t; rise : t }

let[@def] upward (part : t) (a : corner) (b : corner) : edge =
  { part; low = a.y; high = b.y; cut = a.x * (b.y - a.y) - a.y * (b.x - a.x); lean = b.x - a.x; rise = b.y - a.y }

let[@def] side (part : t) (a : corner) (b : corner) (rest : edge list) : edge list =
  if a.y < b.y then upward part a b :: rest else if b.y < a.y then upward part b a :: rest else rest

(* The sides from the corner [a] on, and the one from the last corner back to [first]. *)
let[@def] rec sides (part : t) (first : corner) (a : corner) (later : corner list) (rest : edge list) : edge list =
  match later with
  | [] -> side part a first rest
  | b :: more -> side part a b (sides part first b more rest)

let[@def] ring_edges (part : t) (ring : corner list) (rest : edge list) : edge list =
  match ring with [] -> rest | a :: later -> sides part a a later rest

let[@def] rec part_edges (part : t) (rings : corner list list) (rest : edge list) : edge list =
  match rings with [] -> rest | ring :: later -> ring_edges part ring (part_edges part later rest)

(* The parts are numbered from [part] on in steps of [step]. *)
let[@def] rec edges (part : t) (step : t) (parts : corner list list list) (rest : edge list) : edge list =
  match parts with [] -> rest | p :: later -> part_edges part p (edges (part + step) step later rest)

(* {1 Boxes}  The points of a shape have a longitude from [west] up to [east], and a latitude from [south] up to
   [north], without the last. *)

type box = Nothing | Box of t * t * t * t

let[@def] least (a : t) (b : t) : t = if b < a then b else a
let[@def] most (a : t) (b : t) : t = if a < b then b else a

let[@def] with_corner (c : corner) (b : box) : box =
  match b with
  | Nothing -> Box (c.x, c.x, c.y, c.y)
  | Box (west, east, south, north) -> Box (least c.x west, most c.x east, least c.y south, most c.y north)

let[@def] rec ring_box (ring : corner list) (b : box) : box =
  match ring with [] -> b | c :: later -> with_corner c (ring_box later b)
let[@def] rec part_box (rings : corner list list) (b : box) : box =
  match rings with [] -> b | ring :: later -> ring_box ring (part_box later b)
let[@def] rec shape_box (parts : corner list list list) (b : box) : box =
  match parts with [] -> b | p :: later -> part_box p (shape_box later b)

let[@def] apart (a : box) (b : box) : bool =
  match a with
  | Nothing -> true
  | Box (w, e, s, n) -> (match b with Nothing -> true | Box (w2, e2, s2, n2) -> e <= w2 || e2 <= w || n <= s2 || n2 <= s)

(* The parts whose box meets the box [b]. *)
let[@def] rec near (b : box) (parts : corner list list list) : corner list list list =
  match parts with
  | [] -> []
  | p :: later -> if apart b (part_box p Nothing) then near b later else p :: near b later

(* {1 Order}  [part] goes with the number [n] / [d]. *)

type place = { above : t; below : t; of_part : t }

let[@def] before (p : place) (q : place) : bool = p.above * q.below <= q.above * p.below

let[@def] rec size (l : place list) : t = match l with [] -> 0Z | _ :: later -> 1Z + size later

let rec (size_least @ total) (l : place list) : {u : unit | 0Z <= size l} =
  size_def l; match l with [] -> () | _ :: later -> size_least later

let[@def] rec merged (a : place list) (b : place list) : place list =
  match a with
  | [] -> b
  | p :: a_later ->
    (match b with
     | [] -> a
     | q :: b_later ->
       ghost_ (size_def a; size_def b; size_least a_later; size_least b_later);
       if before p q then p :: merged a_later (q :: b_later) else q :: merged (p :: a_later) b_later)
[@@decreases size a + size b]

let[@def] rec merged_by_two (l : place list list) : place list list =
  match l with
  | [] -> []
  | a :: later -> (match later with [] -> [a] | b :: rest -> merged a b :: merged_by_two rest)

let[@def] rec all_merged (l : place list list) : place list =
  match l with [] -> [] | a :: later -> merged a (all_merged later)

let[@def] rec merged_in (rounds : t) (l : place list list) : place list =
  if 0Z < rounds then merged_in (rounds - 1Z) (merged_by_two l) else all_merged l
[@@decreases if 0Z < rounds then rounds else 0Z]

let[@def] rec single (l : place list) : place list list = match l with [] -> [] | p :: later -> [p] :: single later

let[@def] sorted (l : place list) : place list = merged_in 24Z (single l)

(* {1 Heights}  Between two neighbouring heights of a strip no edge begins, ends or crosses another one. *)

let[@def] inner (low : t) (high : t) (y : t) (rest : place list) : place list =
  if low < y && y < high then { above = y; below = 1Z; of_part = 0Z } :: rest else rest

let[@def] rec ends (low : t) (high : t) (l : edge list) (rest : place list) : place list =
  match l with [] -> rest | e :: later -> inner low high e.low (inner low high e.high (ends low high later rest))

(* Where the lines of two edges cross, when both edges are there and it is between [low] and [high]. *)
let[@def] crossing (low : t) (high : t) (e : edge) (f : edge) (rest : place list) : place list =
  let from = most low (most e.low f.low) in
  let upto = least high (least e.high f.high) in
  if from < upto then
    let turn = e.lean * f.rise - f.lean * e.rise in
    if turn = 0Z then rest
    else
      let y = f.cut * e.rise - e.cut * f.rise in
      let above = if turn < 0Z then 0Z - y else y in
      let below = if turn < 0Z then 0Z - turn else turn in
      if from * below < above && above < upto * below then { above; below; of_part = 0Z } :: rest else rest
  else rest

let[@def] rec crossings_of (low : t) (high : t) (e : edge) (l : edge list) (rest : place list) : place list =
  match l with [] -> rest | f :: later -> crossing low high e f (crossings_of low high e later rest)

let[@def] rec crossings (low : t) (high : t) (l : edge list) (rest : place list) : place list =
  match l with [] -> rest | e :: later -> crossings_of low high e later (crossings low high later rest)

(* {1 A slab}  At one height the edges are gone through from the east to the west. A point is in a part when an odd
   number of its edges is to the east. The shape has the parts from 0 up, the other shape those below 0. *)

let[@def] rec toggled (part : t) (odd : t list) : t list =
  match odd with [] -> [part] | p :: later -> if p = part then later else p :: toggled part later

let[@def] rec in_first (odd : t list) : bool = match odd with [] -> false | p :: later -> 0Z <= p || in_first later
let[@def] rec in_second (odd : t list) : bool = match odd with [] -> false | p :: later -> p < 0Z || in_second later

(* With [alone] there is no other shape. *)
let[@def] inside (alone : bool) (odd : t list) : bool = in_first odd && (alone || in_second odd)

(* The edges at the height [m] / [d], in the order from east to west: minus their x, times [d]. *)
let[@def] rec at_height (m : t) (d : t) (l : edge list) : place list =
  match l with
  | [] -> []
  | e :: later ->
    if e.low * d <= m && m < e.high * d
    then { above = 0Z - (e.cut * d + m * e.lean); below = e.rise; of_part = e.part } :: at_height m d later
    else at_height m d later

(* The length of the line that is inside, times [d]. [was] says whether the points before are. *)
let[@def] rec length_inside (alone : bool) (was : bool) (odd : t list) (l : place list) : fraction =
  match l with
  | [] -> zero ()
  | p :: later ->
    let next = toggled p.of_part odd in
    let is = inside alone next in
    let rest = length_inside alone is next later in
    if is then (if was then rest else plus { n = 0Z - p.above; d = p.below } rest)
    else if was then plus { n = p.above; d = p.below } rest else rest

(* Between the heights [a] and [b]: the length at the middle, times the height. *)
let[@def] slab (alone : bool) (l : edge list) (a : place) (b : place) : fraction =
  let high = b.above * a.below - a.above * b.below in
  if high <= 0Z then zero ()
  else
    let below = a.below * b.below in
    let m = a.above * b.below + b.above * a.below in
    let d = 2Z * below in
    let long = length_inside alone false [] (sorted (at_height m d l)) in
    reduced { n = long.n * high; d = long.d * d * below }

let[@def] rec slabs (alone : bool) (l : edge list) (a : place) (heights : place list) : fraction list =
  match heights with [] -> [] | b :: later -> slab alone l a b :: slabs alone l b later

(* {1 A strip}  of latitude, between the heights [low] and [high]. *)

let[@def] rec within (low : t) (high : t) (l : edge list) : edge list =
  match l with
  | [] -> []
  | e :: later -> if e.low < high && low < e.high then e :: within low high later else within low high later

let[@def] strip (alone : bool) (l : edge list) (low : t) (high : t) : fraction =
  let here = within low high l in
  let last = { above = high; below = 1Z; of_part = 0Z } in
  let heights = sorted (ends low high here (crossings low high here [last])) in
  sum 24Z (slabs alone here { above = low; below = 1Z; of_part = 0Z } heights)

(* The surface: strips of a hundredth of a degree, or degrees, where every strip counts the same. *)
type surface = Steps | Degrees

(* The square centimetres of a cell of strip [j] that is a thousandth of a degree wide. *)
let[@def] cell (s : surface) (j : t) : t =
  match s with Steps -> Ground_spec.area 1000Z (10Z * j + 10Z) (10Z * j) 1Z | Degrees -> 1Z

let[@def] times (k : t) (f : fraction) : fraction = { n = k * f.n; d = f.d }

(* The strips from number [j] on, which begins at the height [low], up to the height [top]. *)
let[@def] rec strips (s : surface) (u : t) (alone : bool) (l : edge list) (top : t) (j : t) (low : t) : fraction list =
  if 0Z < u && low < top then times (cell s j) (strip alone l low (low + u)) :: strips s u alone l top (j + 1Z) (low + u)
  else []
[@@decreases if low < top then top - low else 0Z]

(* {1 Areas in square centimetres} *)

(* A cell is 10 u * u / 100 square units. *)
let[@def] in_cm2 (u : t) (f : fraction) : fraction = reduced { n = 10Z * f.n; d = f.d * (u * u) }

let[@def] measured (s : surface) (u : t) (alone : bool) (l : edge list) (south : t) (north : t) : fraction =
  let j = south / u in
  in_cm2 u (sum 24Z (strips s u alone l north j (j * u)))

let[@def] area (s : surface) (u : t) (shape : corner list list list) : fraction =
  match shape_box shape Nothing with
  | Nothing -> zero ()
  | Box (_, _, south, north) -> measured s u true (edges 0Z 1Z shape []) south north

let[@def] shared (s : surface) (u : t) (shape : corner list list list) (other : corner list list list) : fraction =
  let other = near (shape_box shape Nothing) other in
  let shape = near (shape_box other Nothing) shape in
  match shape_box shape Nothing with
  | Nothing -> zero ()
  | Box (_, _, south, north) ->
    (match shape_box other Nothing with
     | Nothing -> zero ()
     | Box (_, _, south2, north2) ->
       measured s u false (edges 0Z 1Z shape (edges (-1Z) (-1Z) other [])) (most south south2) (least north north2))

(* {1 A shape and a layer} *)

type met = { of_key : t; amount : fraction }
type measure = { whole : fraction; cover : fraction; each : met list }

(* The polygons with a key whose box meets the box [b]. *)
let[@def] rec around (b : box) (layer : polygon list) : polygon list =
  match layer with
  | [] -> []
  | p :: later ->
    if p.key <= 0Z || apart b (shape_box p.parts Nothing) then around b later else p :: around b later

let[@def] rec joined (a : corner list list list) (b : corner list list list) : corner list list list =
  match a with [] -> b | p :: later -> p :: joined later b

(* Each polygon with its position from [k] on as its key, or 0 when its number is below [from]. *)
let[@def] rec by_position (from : t) (k : t) (layer : polygon list) : polygon list =
  match layer with
  | [] -> []
  | p :: later -> { key = (if p.key < from then 0Z else k); parts = p.parts } :: by_position from (k + 1Z) later

(* The region of a key: all parts of all polygons that have it. *)
let[@def] rec region (key : t) (layer : polygon list) : corner list list list =
  match layer with
  | [] -> []
  | p :: later -> if p.key = key then joined p.parts (region key later) else region key later

let[@def] rec all_regions (layer : polygon list) : corner list list list =
  match layer with [] -> [] | p :: later -> joined p.parts (all_regions later)

(* The keys, each once, in growing order. *)
let[@def] rec with_key (key : t) (keys : t list) : t list =
  match keys with
  | [] -> [key]
  | k :: later -> if key < k then key :: keys else if key = k then keys else k :: with_key key later
let[@def] rec keys (layer : polygon list) : t list =
  match layer with [] -> [] | p :: later -> with_key p.key (keys later)

let[@def] rec amounts (s : surface) (u : t) (shape : corner list list list) (layer : polygon list) (wanted : t list) : met list =
  match wanted with
  | [] -> []
  | k :: later ->
    let amount = shared s u shape (region k layer) in
    let rest = amounts s u shape layer later in
    if 0Z < amount.n then { of_key = k; amount } :: rest else rest

let[@def] measure (s : surface) (u : t) (shape : corner list list list) (layer : polygon list) : measure =
  let layer = around (shape_box shape Nothing) layer in
  { whole = area s u shape; cover = shared s u shape (all_regions layer); each = amounts s u shape layer (keys layer) }

(* {1 The range}  Every corner is within 180 degrees east and west, and within [north] hundredths of a degree of the equator. *)

let[@def] corner_in (u : t) (north : t) (c : corner) : bool =
  0Z - 18_000Z * u <= c.x && c.x <= 18_000Z * u && 0Z - north * u <= c.y && c.y <= north * u
let[@def] rec ring_in (u : t) (north : t) (r : corner list) : bool = match r with [] -> true | c :: later -> corner_in u north c && ring_in u north later
let[@def] rec part_in (u : t) (north : t) (p : corner list list) : bool = match p with [] -> true | r :: later -> ring_in u north r && part_in u north later
let[@def] rec shape_in (u : t) (north : t) (s : corner list list list) : bool = match s with [] -> true | p :: later -> part_in u north p && shape_in u north later
(* {1 What is always true of a measure}  lean/Layer.lean proves [sound] and [sound_pixels] for every shape between 60
   degrees south and north. The laws in Vox take them as given. *)

let[@def] at_most (a : fraction) (b : fraction) : bool = a.n * b.d <= b.n * a.d

let[@def] rec total (l : met list) : fraction = match l with [] -> zero () | m :: later -> plus m.amount (total later)

let[@def] fine (f : fraction) : bool = 0Z <= f.n && 0Z < f.d

(* The keys grow from above [last] on, and each has an area above 0 that is at most [cover]. *)
let[@def] rec each_sound (cover : fraction) (last : t) (l : met list) : bool =
  match l with
  | [] -> true
  | m :: later -> last < m.of_key && 0Z < m.amount.n && 0Z < m.amount.d && at_most m.amount cover && each_sound cover m.of_key later

let[@def] sound (m : measure) : bool =
  fine m.whole && fine m.cover && at_most m.cover m.whole && at_most m.cover (total m.each) && each_sound m.cover 0Z m.each

(* {1 A shape and a grid}  The pixels have the corner [left], [top] in the north-west and are [wide] by [high]. *)

type grid = { left : t; top : t; wide : t; high : t; rows : t; columns : t }
type pixel = { row : t; column : t; inside_it : fraction }

let[@def] rectangle (g : grid) (row : t) (column : t) : corner list list list =
  let west = g.left + column * g.wide in
  let north = g.top - row * g.high in
  [[[{ x = west; y = north - g.high }; { x = west + g.wide; y = north - g.high }; { x = west + g.wide; y = north }; { x = west; y = north }]]]

(* The pixels of a row from the column [c] on, up to the longitude [east]. *)
let[@def] rec along (s : surface) (u : t) (shape : corner list list list) (g : grid) (east : t) (row : t) (c : t) (rest : pixel list) : pixel list =
  if c < g.columns && g.left + c * g.wide < east then
    let amount = shared s u shape (rectangle g row c) in
    let later = along s u shape g east row (c + 1Z) rest in
    if 0Z < amount.n then { row; column = c; inside_it = amount } :: later else later
  else rest
[@@decreases if c < g.columns then g.columns - c else 0Z]

(* The rows from [r] on, down to the latitude [south]. *)
let[@def] rec down (s : surface) (u : t) (shape : corner list list list) (g : grid) (west : t) (east : t) (south : t) (r : t) : pixel list =
  if r < g.rows && south < g.top - r * g.high then
    along s u shape g east r (most 0Z ((west - g.left) / g.wide)) (down s u shape g west east south (r + 1Z))
  else []
[@@decreases if r < g.rows then g.rows - r else 0Z]

(* The pixels that share an area above 0 with the shape, row by row. *)
let[@def] pixels (s : surface) (u : t) (shape : corner list list list) (g : grid) : pixel list =
  match shape_box shape Nothing with
  | Nothing -> []
  | Box (west, east, south, north) -> down s u shape g west east south (most 0Z ((g.top - north) / g.high))

let[@def] rec total_pixels (l : pixel list) : fraction = match l with [] -> zero () | p :: later -> plus p.inside_it (total_pixels later)
let[@def] rec each_pixel (l : pixel list) : bool =
  match l with [] -> true | p :: later -> 0Z < p.inside_it.n && 0Z < p.inside_it.d && each_pixel later
let[@def] sound_pixels (whole : fraction) (l : pixel list) : bool = fine whole && each_pixel l && at_most (total_pixels l) whole
