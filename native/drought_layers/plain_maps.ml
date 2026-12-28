(* The rule a second time, second half: what the numbers of an answer to section 2, 5 or 6 have to be. [l] are the numbers of a line of the input, [a] those
   of the line that is given out for it, with the 0 in front. Taken from the definition are: which squares an edge enters ([outline_enters]) and is near
   ([outline_near]), which meaning_laws.ml says in points, and [Area_spec.area], of which native/overlaps/lean proves that it is the area. *)
open Bigint
open Geometry_spec
open Map_spec
open Plain

(* {1 In an outline}  An edge from [p] to [c] passes the height [y] when one end is above it and the other is not, at the x of
   p.x + (y - p.y) (c.x - p.x) / (c.y - p.y). An outline has a point when, for one of its parts, the number of edges that pass east of it is odd. *)

let[@def] passes_east (p : corner) (c : corner) (x : t) (y : t) : bool =
  let rise = c.Area_spec.y - p.Area_spec.y in
  ((p.Area_spec.y <= y && y < c.Area_spec.y) || (c.Area_spec.y <= y && y < p.Area_spec.y))
  && 0Z < (p.Area_spec.x * rise + (y - p.Area_spec.y) * (c.Area_spec.x - p.Area_spec.x) - x * rise) * rise
let[@def] rec last_corner (c : corner) (r : ring) : corner = match r with [] -> c | d :: rest -> last_corner d rest
(* [p] is the corner in front of the first. *)
let[@def] rec passing (p : corner) (r : ring) (x : t) (y : t) : t = match r with [] -> 0Z | c :: rest -> passing c rest x y + (if passes_east p c x y then 1Z else 0Z)
let[@def] rec part_passing (p : part) (x : t) (y : t) : t =
  match p with [] -> 0Z | r :: rest -> part_passing rest x y + (match r with [] -> 0Z | c :: later -> passing (last_corner c later) r x y)
let[@def] rec is_in (o : outline) (x : t) (y : t) : bool = match o with [] -> false | p :: rest -> is_in rest x y || part_passing p x y mod 2Z = 1Z

(* The sides of an outline: from each corner of a ring to the next, and from the last to the first. *)
let[@def] rec side_of (p : corner) (r : ring) (e : edge) : bool =
  match r with [] -> false | c :: rest -> side_of c rest e || (e.a.x = p.Area_spec.x && e.a.y = p.Area_spec.y && e.b.x = c.Area_spec.x && e.b.y = c.Area_spec.y)
let[@def] rec part_side (p : part) (e : edge) : bool = match p with [] -> false | r :: rest -> part_side rest e || (match r with [] -> false | c :: later -> side_of (last_corner c later) r e)
let[@def] rec is_side (o : outline) (e : edge) : bool = match o with [] -> false | p :: rest -> is_side rest e || part_side p e
(* The outline with all numbers taken [n] times. The point (x / n, y / n) is in an outline when (x, y) is in this one. *)
let[@def] rec ring_times (n : t) (r : ring) : ring = match r with [] -> [] | c :: rest -> { Area_spec.x = n * c.Area_spec.x; y = n * c.Area_spec.y } :: ring_times n rest
let[@def] rec part_times (n : t) (p : part) : part = match p with [] -> [] | r :: rest -> ring_times n r :: part_times n rest
let[@def] rec outline_times (n : t) (o : outline) : outline = match o with [] -> [] | p :: rest -> part_times n p :: outline_times n rest

(* {1 Section 1, areas}  [1 W], then the outlines. Number i of the answer is the area of outline i in hundredths of a square metre. *)

let[@def] area_says (o : outline) (v : t) : bool =
  match all_corners o with
  | [] -> v = 0Z
  | c :: r ->
    let u = (north_most c.Area_spec.y r - south_most c.Area_spec.y r) / 32Z + 1Z in let f = Area_spec.area Area_spec.Degrees u o in
    let above = f.n * (u * u) in let below = 100_000_000_000_000_000_000_000_000_000Z * f.d in v = (2Z * above + below) / (2Z * below)
let[@def] rec areas_say (o : outline list) (a : t list) (i : t) : bool = match o with [] -> amount a = i | s :: rest -> area_says s (number_at a i) && areas_say rest a (i + 1Z)

(* {1 Section 2}  [2 claim s x0 y0 down across W], then the outlines. For each watershed in turn: 1 when its pixels are only touched, how many they are,
   and their places from the smallest on. *)

let[@def] centre_is_in (l : t list) (o : outline) (p : t) : bool =
  let s = number_at l 2Z in let across = number_at l 6Z in is_in o (number_at l 3Z + (p mod across) * s + s / 2Z) (number_at l 4Z - (p / across) * s - s / 2Z)
let[@def] rec a_later_one (l : t list) (o : outline list) (p : t) : bool = match o with [] -> false | s :: rest -> a_later_one l rest p || centre_is_in l s p
let[@def] is_own (l : t list) (o : outline) (later : outline list) (p : t) : bool = centre_is_in l o p && (number_at l 1Z = 0Z || not (a_later_one l later p))
let[@def] grid_of (l : t list) : grid = { side = number_at l 2Z; x0 = number_at l 3Z; y0 = number_at l 4Z; down = number_at l 5Z; across = number_at l 6Z }
let[@def] is_touched (l : t list) (o : outline) (p : t) : bool = centre_is_in l o p || outline_enters o (pixel (grid_of l) (p / number_at l 6Z) (p mod number_at l 6Z))
let[@def] is_chosen (l : t list) (own : bool) (o : outline) (later : outline list) (p : t) : bool = if own then is_own l o later p else is_touched l o p
let[@def] pixels_of (l : t list) : t = number_at l 5Z * number_at l 6Z
(* The chosen places from [p] on are the numbers of [a] from [i] up to and without [stop], in their order. *)
let[@def] rec picked (l : t list) (own : bool) (o : outline) (later : outline list) (a : t list) (p : t) (i : t) (stop : t) : bool =
  let n = pixels_of l in
  if n <= p then i = stop else if is_chosen l own o later p then i < stop && number_at a i = p && picked l own o later a (p + 1Z) (i + 1Z) stop else picked l own o later a (p + 1Z) i stop
[@@decreases let n = pixels_of l in if p < n then n - p else 0Z]
let[@def] rec has_own (l : t list) (o : outline) (later : outline list) (p : t) : bool = let n = pixels_of l in p < n && (is_own l o later p || has_own l o later (p + 1Z))
[@@decreases let n = pixels_of l in if p < n then n - p else 0Z]
let[@def] rec watersheds_say (l : t list) (o : outline list) (a : t list) (i : t) : bool =
  match o with
  | [] -> amount a = i
  | s :: later ->
    let own = has_own l s later 0Z in let n = number_at a (i + 1Z) in let stop = i + 2Z + n in
    number_at a i = (if own || n = 0Z then 0Z else 1Z) && picked l own s later a 0Z (i + 2Z) stop && watersheds_say l later a stop

(* {1 Section 5}  [5 s x0 y0 reach], then the outline. The first row, the first column, the rows, the columns, and 1 or 0 for each pixel. *)

let[@def] near_enough (l : t list) (o : outline) (r : t) (c : t) : bool =
  let s = number_at l 1Z in
  is_in o (number_at l 2Z + c * s + s / 2Z) (number_at l 3Z - r * s - s / 2Z) || outline_near o (number_at l 4Z) (pixel { side = s; x0 = number_at l 2Z; y0 = number_at l 3Z; down = 0Z; across = 0Z } r c)
let[@def] rec mask_says (l : t list) (o : outline) (a : t list) (p : t) : bool =
  let n = number_at a 3Z * number_at a 4Z in
  if n <= p then amount a = 5Z + n
  else number_at a (5Z + p) = (if near_enough l o (number_at a 1Z + p / number_at a 4Z) (number_at a 2Z + p mod number_at a 4Z) then 1Z else 0Z) && mask_says l o a (p + 1Z)
[@@decreases let n = number_at a 3Z * number_at a 4Z in if p < n then n - p else 0Z]
let[@def] mask_answer (l : t list) (a : t list) : bool =
  let o = parts_from l 6Z (number_at l 5Z) in
  match all_corners o with
  | [] -> false
  | c :: r ->
    number_at a 1Z = first_row l c r && number_at a 2Z = first_column l c r && number_at a 3Z = next_row l c r - first_row l c r && number_at a 4Z = next_column l c r - first_column l c r && mask_says l o a 0Z

(* {1 Section 6}  [6 size down across row0 col0 gap m], the mask, the number of tiles, and the tiles. The values, how many tiles are missing, and h and v of
   each, by h and then by v. *)

(* Of the tiles with the numbers [h] and [v] the first with the largest [made]: another one takes the place of [best] only when it is newer. *)
let[@def] rec newest (best : tile option) (k : tile list) (h : t) (v : t) : tile option =
  match k with
  | [] -> best
  | m :: rest -> if m.h = h && m.v = v && (match best with None -> true | Some b -> b.made < m.made) then newest (Some m) rest h v else newest best rest h v
let[@def] cells (l : t list) : t = number_at l 2Z * number_at l 3Z
let[@def] cell_says (l : t list) (k : tile list) (i : t) (value : t) : bool =
  let size = number_at l 1Z in let row = number_at l 4Z + i / number_at l 3Z in let col = number_at l 5Z + i mod number_at l 3Z in
  let v = row / size in let h = col / size in
  value = (if number_at l (8Z + i) = 0Z then number_at l 6Z else match newest None k h v with None -> number_at l 6Z | Some m -> number_at m.values ((row - v * size) * size + (col - h * size)))
let[@def] rec cells_say (l : t list) (k : tile list) (a : t list) (i : t) : bool = let n = cells l in n <= i || (cell_says l k i (number_at a (1Z + i)) && cells_say l k a (i + 1Z))
[@@decreases let n = cells l in if i < n then n - i else 0Z]
(* A pixel with mask 1 among the first [n] lies between the sides of the tile. *)
let[@def] rec some_pixel (l : t list) (h : t) (v : t) (n : t) : bool =
  0Z < n
  && (some_pixel l h v (n - 1Z)
      || (let size = number_at l 1Z in let row = number_at l 4Z + (n - 1Z) / number_at l 3Z in let col = number_at l 5Z + (n - 1Z) mod number_at l 3Z in
          number_at l (7Z + n) <> 0Z && h * size <= col && col < h * size + size && v * size <= row && row < v * size + size))
[@@decreases if 0Z < n then n else 0Z]
let[@def] rec is_there (k : tile list) (h : t) (v : t) : bool = match k with [] -> false | m :: rest -> is_there rest h v || (m.h = h && m.v = v)
let[@def] lacks (l : t list) (k : tile list) (h : t) (v : t) : bool = not (is_there k h v) && some_pixel l h v (cells l)
(* The missing tiles from (h, v) on are the numbers of [a] from [i] on, and [a] ends with them. The tiles of the part have the h from [h1] to [h2] and the v
   from [v1] to [v2], and one after the other they are numbered from 0: tile j has h = h1 + j / wide and v = v1 + j mod wide. *)
type span = { h1 : t; v1 : t; tall : t; wide_ : t }
let[@def] span_of (l : t list) : span =
  let size = number_at l 1Z in let h1 = number_at l 5Z / size in let v1 = number_at l 4Z / size in
  { h1; v1; tall = (number_at l 5Z + number_at l 3Z - 1Z) / size - h1 + 1Z; wide_ = (number_at l 4Z + number_at l 2Z - 1Z) / size - v1 + 1Z }
let[@def] rec lacking (l : t list) (k : tile list) (a : t list) (s : span) (j : t) (i : t) : bool =
  let n = s.tall * s.wide_ in
  if n <= j then amount a = i
  else (let h = s.h1 + j / s.wide_ in let v = s.v1 + j mod s.wide_ in
        if lacks l k h v then number_at a i = h && number_at a (i + 1Z) = v && lacking l k a s (j + 1Z) (i + 2Z) else lacking l k a s (j + 1Z) i)
[@@decreases let n = s.tall * s.wide_ in if j < n then n - j else 0Z]
let[@def] tiles_answer (l : t list) (a : t list) : bool =
  let k = tiles_from l (9Z + number_at l 7Z) (number_at l (8Z + number_at l 7Z)) in let n = cells l in
  cells_say l k a 0Z && amount a = 2Z + n + 2Z * number_at a (1Z + n) && lacking l k a (span_of l) 0Z (2Z + n)

(* {1 All questions} *)

let[@def] answer_says (l : t list) (a : t list) : bool =
  let kind = number_at l 0Z in
  number_at a 0Z = 0Z
  && (if kind = 1Z then areas_say (outlines_from l 2Z (number_at l 1Z)) a 1Z
      else if kind = 2Z then watersheds_say l (outlines_from l 8Z (number_at l 7Z)) a 1Z
      else if kind = 3Z then Plain_figures.figures_answer l a
      else if kind = 4Z then Plain_figures.stored_answer l a
      else if kind = 5Z then mask_answer l a
      else tiles_answer l a)
