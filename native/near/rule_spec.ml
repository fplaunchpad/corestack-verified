(* The seven parts of the rule, sections 3 to 9. Definition, and the code where nothing faster is needed. -1 stands for missing. *)
open Bigint
open Shape_spec

let[@def] flag (b : bool) = if b then 1Z else 0Z
let[@def] rec length (l : t list) = match l with [] -> 0Z | _ :: rest -> 1Z + length rest

(* {1 Section 3: on a drainage line} *)

let[@def] rec on_lines (body : outline) (lines : runs list) = match lines with [] -> false | l :: rest -> touches body (Line l) || on_lines body rest
(* The first line that is refused. *)
let[@def] rec lines_fault (u : t) (lines : runs list) : t =
  match lines with [] -> 0Z | l :: rest -> let f = shape_fault u (Line l) in if f <> 0Z then f else lines_fault u rest

(* {1 Section 4: river, canal or neither} *)

(* Name, number and code of a river, or name, code and project of a canal, as numbers that the asker gave to them. *)
type feature = { f1 : t; f2 : t; f3 : t; shape : shape }
type features = Absent | Present of feature list
type partial = Plain | Unknown_when_absent
type pick = Nearest | First
type unnamed = Accept | Skip

(* Without its first two fields a feature is left out. *)
let[@def] counts (unnamed : unnamed) (f : feature) = match unnamed with Accept -> true | Skip -> f.f1 <> -1Z || f.f2 <> -1Z

type match_ = { index : t; feature : feature; far : square }
(* The match in [l], where [i] is the number of its first feature and [best] the match so far. *)
let[@def] better (pick : pick) (best : match_ option) (d : square) = match best with None -> true | Some b -> (match pick with First -> false | Nearest -> closer d b.far)
let[@def] rec match_from (k : scales) (u : t) (limit : t) (pick : pick) (unnamed : unnamed) (body : outline) (i : t) (l : feature list) (best : match_ option) : match_ option =
  match l with
  | [] -> best
  | f :: rest ->
    let best = if not (counts unnamed f) then best
      else (match distance k body f.shape with
        | None -> best
        | Some d -> if within limit u d && better pick best d then Some { index = i; feature = f; far = d } else best) in
    match_from k u limit pick unnamed body (i + 1Z) rest best

type kind = Unknown | River of match_ | Canal of match_ | Individual
let[@def] is_absent (f : features) = match f with Absent -> true | Present _ -> false
let[@def] listed (f : features) : feature list = match f with Absent -> [] | Present l -> l

let[@def] is_plain (p : partial) = match p with Plain -> true | Unknown_when_absent -> false
let[@def] kind_of (partial : partial) (rivers : features) (canals : features) (river : match_ option) (canal : match_ option) : kind =
  if is_absent rivers && (is_absent canals || not (is_plain partial)) then Unknown
  else match river with
    | Some m -> River m
    | None -> if is_absent canals && not (is_plain partial) then Unknown else (match canal with Some m -> Canal m | None -> Individual)

let[@def] rec features_fault (u : t) (l : feature list) : t = match l with [] -> 0Z | f :: rest -> let w = shape_fault u f.shape in if w <> 0Z then w else features_fault u rest

(* {1 Section 5: largest stream order and catchment} *)

(* North-west corner and size of a pixel. *)
type grid = { x0 : t; y0 : t; dx : t; dy : t }
type map = { grid : grid; rows : t; cols : t; marked : t option; values : t list }
(* Row and column of a pixel. *)
type pixel = { row : t; col : t }
type body = Pixels of pixel list | Drawn of outline
type fineness = Fine | Coarse

let[@def] grid_good (g : grid) = 0Z < g.dx && 0Z < g.dy

let[@def] square_of (g : grid) (p : pixel) : runs =
  let w = g.x0 + p.col * g.dx in let n = g.y0 - p.row * g.dy in
  [ [ { x = w; y = n }; { x = w + g.dx; y = n }; { x = w + g.dx; y = n - g.dy }; { x = w; y = n - g.dy } ] ]
let[@def] rec squares (g : grid) (l : pixel list) : outline = match l with [] -> [] | p :: rest -> square_of g p :: squares g rest
let[@def] drawn (g : grid) (b : body) : outline = match b with Pixels l -> squares g l | Drawn o -> o

(* Over twice the unit, so that it is a whole number. *)
let[@def] middle (g : grid) (row : t) (col : t) : corner = { x = 2Z * g.x0 + (2Z * col + 1Z) * g.dx; y = 2Z * g.y0 - (2Z * row + 1Z) * g.dy }

(* A number of the map counts when it is not missing. *)
let[@def] is_missing (m : map) (v : t) = v = -1Z || (match m.marked with Some w -> v = w | None -> false)
let[@def] larger (m : map) (v : t) (best : t option) : t option = if is_missing m v then best else (match best with Some b when v <= b -> best | _ -> Some v)

let[@def] rec nth (l : t list) (i : t) : t option = match l with [] -> None | v :: rest -> if i <= 0Z then Some v else nth rest (i - 1Z)
(* The number of the pixel that holds a point, which is given over twice the unit. *)
let[@def] place_of (m : map) (p : corner) : t option =
  let c = (p.x - 2Z * m.grid.x0) / (2Z * m.grid.dx) in let r = (2Z * m.grid.y0 - p.y) / (2Z * m.grid.dy) in
  if 0Z <= r && r < m.rows && 0Z <= c && c < m.cols then Some (r * m.cols + c) else None
let[@def] at_point (m : map) (p : corner) : t option = match place_of m p with None -> None | Some i -> nth m.values i
let[@def] rec largest_fine (small : grid) (m : map) (l : pixel list) (best : t option) : t option =
  match l with [] -> best | p :: rest -> largest_fine small m rest (match at_point m (middle small p.row p.col) with None -> best | Some v -> larger m v best)

(* A point on an edge belongs to the outline to the east of it, and on a level edge to the one north of it: only the ray counts. *)
let[@def] rec half_open (p : corner) (o : outline) = match o with [] -> false | l :: rest -> in_odd_rings p l || half_open p rest
let[@def] doubled_corner (p : corner) : corner = { x = 2Z * p.x; y = 2Z * p.y }
let[@def] rec doubled_run (r : run) : run = match r with [] -> [] | p :: rest -> doubled_corner p :: doubled_run rest
let[@def] rec doubled_runs (l : runs) : runs = match l with [] -> [] | r :: rest -> doubled_run r :: doubled_runs rest
let[@def] rec doubled (o : outline) : outline = match o with [] -> [] | l :: rest -> doubled_runs l :: doubled rest
(* [l] are the numbers of the map from the pixel in row [r] and column [c] on, and [o] is over twice the unit. *)
let[@def] rec largest_coarse (o : outline) (m : map) (r : t) (c : t) (l : t list) (best : t option) : t option =
  match l with
  | [] -> best
  | v :: rest ->
    let best = if half_open (middle m.grid r c) o then larger m v best else best in
    if c + 1Z < m.cols then largest_coarse o m r (c + 1Z) rest best else largest_coarse o m (r + 1Z) 0Z rest best

let[@def] or_missing (v : t option) = match v with Some v -> v | None -> -1Z

(* [size] times 2 to the power [n] - 1 is at most [catchment]. Once [size] is too large, no more doubling is needed. *)
let[@def] rec fits_from (size : t) (n : t) (catchment : t) = if catchment < size then false else if n <= 1Z then true else fits_from (2Z * size) (n - 1Z) catchment
[@@decreases if n < 0Z then 0Z else n]
(* 1 when the two fit together, 0 when they do not, -1 when it is not asked. *)
let[@def] fits (order : t option) (catchment : t option) =
  match order, catchment with Some n, Some c when 1Z <= n -> flag (fits_from 9Z n c) | _ -> -1Z

let[@def] is_fine (f : fineness) = match f with Fine -> true | Coarse -> false
let[@def] is_drawn (b : body) = match b with Drawn _ -> true | Pixels _ -> false
let[@def] largest_fault (u : t) (small : grid) (f : fineness) (b : body) : t =
  let w = body_fault u (drawn small b) in if w <> 0Z then w else if is_fine f && is_drawn b then 17Z else 0Z

(* {1 Section 6: best year for water}  A year is a number from 0 on, 0 for the oldest. *)

type shares = { k : t list; kr : t list; krz : t list }
type score = Lead | Sum
type layer = Top | Votes
(* Year -1 and score 0 when there is none. *)
type year = { year : t; score : t }
let[@def] no_year (u : unit) = { year = -1Z; score = 0Z }

(* The first of the largest numbers above that of [best], where [i] is the year of the first number. *)
let[@def] rec top_from (i : t) (l : t list) (best : year) : year = match l with [] -> best | v :: rest -> top_from (i + 1Z) rest (if best.score < v then { year = i; score = v } else best)
let[@def] top (l : t list) = top_from 0Z l (no_year ())
let[@def] rec sums_of (k : t list) (kr : t list) (krz : t list) : t list =
  match k, kr, krz with a :: k, b :: kr, c :: krz -> (if a = -1Z || b = -1Z || c = -1Z then -1Z else a + b + c) :: sums_of k kr krz | _ -> []
let[@def] best_year (score : score) (s : shares) : year =
  match score with
  | Sum -> top (sums_of s.k s.kr s.krz)
  | Lead -> let y = top s.krz in if 0Z < y.score then y else let y = top s.kr in if 0Z < y.score then y else top s.k

let[@def] rec best_years (score : score) (l : shares list) : year list = match l with [] -> [] | s :: rest -> best_year score s :: best_years score rest
let[@def] rec highest (l : year list) (best : year) : year = match l with [] -> best | y :: rest -> highest rest (if best.score < y.score then y else best)
let[@def] rec votes (y : t) (l : year list) : t = match l with [] -> 0Z | v :: rest -> (if v.year = y then 1Z else 0Z) + votes y rest
let[@def] rec last_year (l : year list) : t = match l with [] -> -1Z | y :: rest -> let m = last_year rest in if m < y.year then y.year else m
(* The votes of the years from [y] to [last]. *)
let[@def] rec counts_from (y : t) (last : t) (l : year list) : t list = if last < y then [] else votes y l :: counts_from (y + 1Z) last l
[@@decreases if last < y then 0Z else last - y + 1Z]
let[@def] layer_year (layer : layer) (l : year list) : t =
  match layer with Top -> (highest l (no_year ())).year | Votes -> (top (counts_from 0Z (last_year l) l)).year

let[@def] same_length (s : shares) = length s.k = length s.kr && length s.kr = length s.krz
let[@def] rec same_lengths (l : shares list) = match l with [] -> true | s :: rest -> same_length s && same_lengths rest
let[@def] rec are_shares (l : t list) = match l with [] -> true | v :: rest -> -1Z <= v && v <= 10_000Z && are_shares rest
let[@def] rec all_shares (l : shares list) = match l with [] -> true | s :: rest -> are_shares s.k && are_shares s.kr && are_shares s.krz && all_shares rest

(* {1 Section 7: farthest corner} *)

type parts = All | First_part
(* The corner [place] of the outer ring of part [part], both from 0 on, and the square of its distance from the centre. *)
type farthest = { part : t; place : t; corner : corner; away : t }

(* The centre is in billionths of a degree and the corner over [u], so the distance is over 10^9 u. *)
let[@def] away_from (k : scales) (u : t) (c : corner) (p : corner) =
  Number_spec.square ((p.x * billion () - c.x * u) * k.east) ((p.y * billion () - c.y * u) * k.north)
let[@def] rec farthest_run (k : scales) (u : t) (c : corner) (part : t) (place : t) (r : run) (best : farthest option) : farthest option =
  match r with
  | [] -> best
  | p :: rest ->
    let d = away_from k u c p in
    farthest_run k u c part (place + 1Z) rest (match best with Some b when d <= b.away -> best | _ -> Some { part; place; corner = p; away = d })
let[@def] rec farthest_from (k : scales) (u : t) (c : corner) (part : t) (o : outline) (best : farthest option) : farthest option =
  match o with
  | [] -> best
  | l :: rest -> farthest_from k u c (part + 1Z) rest (match l with [] -> best | r :: _ -> farthest_run k u c part 0Z r best)
let[@def] first_part (o : outline) : outline = match o with [] -> [] | l :: _ -> [ l ]
let[@def] farthest (k : scales) (u : t) (parts : parts) (c : corner) (o : outline) = farthest_from k u c 0Z (match parts with All -> o | First_part -> first_part o) None

(* {1 Section 8: nearest water pixel} *)

type codes = { c_rows : t; c_cols : t; codes : t list }

let[@def] is_water (c : t) = c = 2Z || c = 3Z || c = 4Z
(* How many of the maps have water at pixel number [i]. *)
let[@def] rec wet_maps (maps : codes list) (i : t) : t =
  match maps with [] -> 0Z | m :: rest -> (match nth m.codes i with Some c when is_water c -> 1Z | _ -> 0Z) + wet_maps rest i
let[@def] wet (need : t) (maps : codes list) (i : t) = need <= wet_maps maps i

type water = { w_row : t; w_col : t; w_away : t }
(* The square of the distance from the point to the middle of a pixel, over twice the unit. *)
let[@def] to_middle (k : scales) (g : grid) (p : corner) (row : t) (col : t) =
  let m = middle g row col in Number_spec.square ((m.x - 2Z * p.x) * k.east) ((m.y - 2Z * p.y) * k.north)
let[@def] in_reach (limit : t) (u : t) (d : t) = d <= 1000Z * limit * (2Z * u) * (1000Z * limit * (2Z * u))
let[@def] nearer (best : water option) (d : t) = match best with None -> true | Some b -> d < b.w_away
(* Over the pixels from row [r] and column [c] on, row after row. *)
let[@def] rec water_from (k : scales) (g : grid) (u : t) (p : corner) (limit : t) (need : t) (maps : codes list) (rows : t) (cols : t) (r : t) (c : t) (best : water option) : water option =
  if r < 0Z || rows <= r || c < 0Z || cols <= c then best
  else
    let best = if wet need maps (r * cols + c) then (let d = to_middle k g p r c in if in_reach limit u d && nearer best d then Some { w_row = r; w_col = c; w_away = d } else best) else best in
    if c + 1Z < cols then water_from k g u p limit need maps rows cols r (c + 1Z) best else water_from k g u p limit need maps rows cols (r + 1Z) 0Z best
[@@decreases if r < 0Z || rows <= r || c < 0Z || cols <= c then 0Z else (rows - r) * cols - c]

type found = Here of pixel | Near of water | None_near
let[@def] size_of (maps : codes list) = match maps with [] -> { row = 0Z; col = 0Z } | m :: _ -> { row = m.c_rows; col = m.c_cols }
let[@def] own_pixel (g : grid) (p : corner) : pixel = { row = (g.y0 - p.y) / g.dy; col = (p.x - g.x0) / g.dx }
let[@def] on_map (size : pixel) (q : pixel) = 0Z <= q.row && q.row < size.row && 0Z <= q.col && q.col < size.col
let[@def] nearest_water (k : scales) (g : grid) (u : t) (p : corner) (limit : t) (need : t) (maps : codes list) : found =
  let size = size_of maps in let q = own_pixel g p in
  if on_map size q && wet need maps (q.row * size.col + q.col) then Here q
  else match water_from k g u p limit need maps size.row size.col 0Z 0Z None with Some w -> Near w | None -> None_near
(* The four points at the limit are on the map, its border included. *)
let[@def] reaches (k : scales) (g : grid) (u : t) (p : corner) (limit : t) (size : pixel) =
  let d = 1000Z * limit * u in
  d <= (p.x - g.x0) * k.east && d <= (g.x0 + size.col * g.dx - p.x) * k.east && d <= (g.y0 - p.y) * k.north && d <= (p.y - (g.y0 - size.row * g.dy)) * k.north

let[@def] rec all_sized (size : pixel) (maps : codes list) = match maps with [] -> true | m :: rest -> m.c_rows = size.row && m.c_cols = size.col && all_sized size rest
let[@def] rec how_many (maps : codes list) = match maps with [] -> 0Z | _ :: rest -> 1Z + how_many rest
