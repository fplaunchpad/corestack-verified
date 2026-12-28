(* Sections 3 to 9 of the rule a second time. Each figure is described by what makes it the right one among all that could be given:
   it comes from this item, and any other item is not better. No list is walked here to find an answer. What the distance of two shapes
   is, distance_says of plain_shapes.ml says. *)
open Bigint
open Shape_spec
open Rule_spec
open Plain_shapes
open Plain_bodies

(* {1 Places that show a figure to be right, and any other places}  [any] stands for all places at once: what is said with it holds for each. *)

type any = { v' : place; w' : place; in' : witness; i' : t; j' : t; n' : t }

(* {1 Lines and features that are refused}  Item [i] is the first that is, for [f]. No item before it is, and none at all when [f] is 0. *)

let[@def] line_refused (u : t) (lines : runs list) (f : t) (i : t) (v : place) (any : any) =
  (f = 0Z || (match item lines i with Some l -> shape_refused u (Line l) f v any.v' | None -> false))
  && (match item lines any.n' with Some l -> (f <> 0Z && i <= any.n') || shape_refused u (Line l) 0Z v any.v' | None -> true)
let[@def] feature_refused (u : t) (l : feature list) (f : t) (i : t) (v : place) (any : any) =
  (f = 0Z || (match item l i with Some g -> shape_refused u g.shape f v any.v' | None -> false))
  && (match item l any.n' with Some g -> (f <> 0Z && i <= any.n') || shape_refused u g.shape 0Z v any.v' | None -> true)

(* {1 Section 3}  The body touches line [i], for the reason [why], or it touches none. *)

let[@def] touches_says (body : outline) (lines : runs list) (touch : t) (i : t) (why : common) (any : any) =
  if touch = 1Z then (match item lines i with Some l -> has_common body (Line l) why | None -> false)
  else touch = 0Z && (match item lines any.n' with Some l -> has_no_common body (Line l) any.v' any.in' any.i' any.j' | None -> true)

(* {1 Section 4} *)

(* The square is at most that of [limit] metres, where millimetres are counted over [u]. *)
let[@def] in_metres (limit : t) (u : t) (d : square) = let r = limit * 1000Z * u in d.above <= r * r * d.below
(* How far a shape is from the body: the square, and what shows it to be that. *)
type gap = { apart_by : square option; how : common }
let[@def] gap_says (k : scales) (body : outline) (s : shape) (g : gap) (x : any) : bool @ ghost = ghost_ (distance_says k body s g.apart_by g.how x.v' x.in' x.i' x.j')
(* The square, when it is within the limit. *)
let[@def] when_near (limit : t) (u : t) (g : gap) : square option = match g.apart_by with Some d -> if in_metres limit u d then Some d else None | None -> None
let[@def] is_skipped (unnamed : unnamed) (f : feature) = match unnamed with Skip -> f.f1 = -1Z && f.f2 = -1Z | Accept -> false
(* The match is feature [m.index] of the list. Any other, [j], is as far from the body as [g] says. When it counts and is near, it comes later, or is
   farther away when the nearest is asked for. That [m.far] is the distance of the match is said where it is given out. *)
let[@def] match_says (k : scales) (u : t) (limit : t) (pick : pick) (unnamed : unnamed) (body : outline) (l : feature list) (m : match_ option) (j : t) (g : gap) (x : any) : bool @ ghost = ghost_ (
  let other = (match item l j with Some f -> if is_skipped unnamed f then None else when_near limit u g | None -> None) in
  (match item l j with Some f -> gap_says k body f.shape g x | None -> true)
  && (match m with
      | None -> other === None
      | Some m ->
        item l m.index === Some m.feature && not (is_skipped unnamed m.feature) && in_metres limit u m.far
        && (match other with
            | None -> true
            | Some e -> (match pick with First -> m.index <= j | Nearest -> at_least e m.far && (m.index <= j || not (at_least m.far e))))))
(* When each type is given: [r] and [c] say whether the lists were there. *)
let[@def] kind_says (partial : partial) (r : bool) (c : bool) (river : match_ option) (canal : match_ option) (kind : kind) : bool @ ghost = ghost_ (
  match kind with
  | River m -> river === Some m && r
  | Canal m -> river === None && canal === Some m && c && (r || partial === Plain)
  | Individual -> river === None && canal === None && ((r && c) || (partial === Plain && (r || c)))
  | Unknown -> river === None && not (r && c) && (partial === Unknown_when_absent || not (r || c)))

(* {1 Section 5} *)

(* The pixel in row [r] and column [c] of a map holds a point over twice the unit: its west and north side do, its east and south side do not. *)
let[@def] pixel_has (m : map) (r : t) (c : t) (p : corner) =
  0Z <= r && r < m.rows && 0Z <= c && c < m.cols
  && 2Z * (m.grid.x0 + c * m.grid.dx) <= p.x && p.x < 2Z * (m.grid.x0 + (c + 1Z) * m.grid.dx)
  && 2Z * (m.grid.y0 - (r + 1Z) * m.grid.dy) < p.y && p.y <= 2Z * (m.grid.y0 - r * m.grid.dy)
(* West side and east side added are twice the middle, and so are north and south side. *)
let[@def] twice_middle (g : grid) (r : t) (c : t) : corner =
  { x = (g.x0 + c * g.dx) + (g.x0 + (c + 1Z) * g.dx); y = (g.y0 - r * g.dy) + (g.y0 - (r + 1Z) * g.dy) }
(* The number of the map at a pixel, when there is one. *)
let[@def] value_of (m : map) (r : t) (c : t) : t option =
  match item m.values (r * m.cols + c) with Some v -> if v = -1Z || (match m.marked with Some w -> w = v | None -> false) then None else Some v | None -> None

(* Pixel [n] of the body has its middle in the large pixel [r], [c]. *)
type seen = { n : t; r : t; c : t }
let[@def] fine_value (small : grid) (m : map) (l : pixel list) (s : seen) : t option =
  match item l s.n with Some p -> if pixel_has m s.r s.c (twice_middle small p.row p.col) then value_of m s.r s.c else None | None -> None

(* How many sides of the ring a ray meets, for a point over twice the unit. *)
let[@def] rec met_twice (p : corner) (l : side list) : t =
  match l with [] -> 0Z | s :: rest -> (if Number_spec.ray_meets p.x p.y (2Z * s.a.x) (2Z * s.a.y) (2Z * s.b.x) (2Z * s.b.y) then 1Z else 0Z) + met_twice p rest
(* The middle of the large pixel is in part [n] of the outline, where only the ray counts. *)
let[@def] coarse_value (o : outline) (m : map) (s : seen) : t option =
  match item o s.n with
  | Some l -> if 0Z <= s.c && s.c < m.cols && odd (met_twice (twice_middle m.grid s.r s.c) (part_sides l)) then value_of m s.r s.c else None
  | None -> None

(* The outline of a body of pixels: a part for each, whose ring goes from its north-west corner to the east, the south and the west. *)
let[@def] tile (g : grid) (p : pixel) : runs =
  let west = g.x0 + p.col * g.dx in let east = g.x0 + (p.col + 1Z) * g.dx in let north = g.y0 - p.row * g.dy in let south = g.y0 - (p.row + 1Z) * g.dy in
  [ [ { x = west; y = north }; { x = east; y = north }; { x = east; y = south }; { x = west; y = south } ] ]
let[@def] rec tiles (g : grid) (l : pixel list) : outline = match l with [] -> [] | p :: rest -> tile g p :: tiles g rest

(* [best] is the number seen at [s], and none seen at [other] is larger. *)
let[@def] is_largest (best : t option) (at : t option) (other : t option) : bool @ ghost = ghost_ (
  match best, other with None, None -> true | None, Some _ -> false | Some v, None -> at === Some v | Some v, Some w -> at === Some v && w <= v)
let[@def] largest_says (f : fineness) (small : grid) (m : map) (b : body) (best : t option) (s : seen) (other : seen) : bool @ ghost = ghost_ (
  match f, b with
  | Fine, Pixels l -> is_largest best (fine_value small m l s) (fine_value small m l other)
  | _, Pixels l -> let o = tiles small l in is_largest best (coarse_value o m s) (coarse_value o m other)
  | _, Drawn o -> is_largest best (coarse_value o m s) (coarse_value o m other))

let[@def] rec power2 (n : t) : t = if n <= 0Z then 1Z else 2Z * power2 (n - 1Z)
[@@decreases if n < 0Z then 0Z else n]
let[@def] fits_says (order : t option) (catchment : t option) (f : t) =
  match order, catchment with
  | Some n, Some c -> if n < 1Z then f = -1Z else if 9Z * power2 (n - 1Z) <= c then f = 1Z else f = 0Z
  | _ -> f = -1Z

(* {1 Section 6}  The year is the place of its number in the list, counted from 0 on. *)

(* [y] is the earliest year with the largest number, which is above 0, or there is none. *)
let[@def] top_says (l : t list) (y : year) (j : t) =
  if y.score = 0Z then y.year = -1Z && (match item l j with Some v -> v <= 0Z | None -> true)
  else 0Z < y.score && (match item l y.year with Some v -> v = y.score | None -> false) && (match item l j with Some v -> v <= y.score && (y.year <= j || v < y.score) | None -> true)
(* The three shares of year [i] together, when none is missing. *)
let[@def] all_three (s : shares) (i : t) : t option =
  match item s.k i, item s.kr i, item s.krz i with Some a, Some b, Some c -> if 0Z <= a && 0Z <= b && 0Z <= c then Some (a + (b + c)) else None | _ -> None
let[@def] sum_says (s : shares) (y : year) (j : t) =
  if y.score = 0Z then y.year = -1Z && (match all_three s j with Some v -> v <= 0Z | None -> true)
  else 0Z < y.score && (match all_three s y.year with Some v -> v = y.score | None -> false) && (match all_three s j with Some v -> v <= y.score && (y.year <= j || v < y.score) | None -> true)
let[@def] none_above (l : t list) (j : t) = match item l j with Some v -> v <= 0Z | None -> true
(* The first list with a number above 0 decides. *)
let[@def] lead_says (s : shares) (y : year) (which : t) (j : t) =
  if which = 1Z then 0Z < y.score && top_says s.krz y j
  else none_above s.krz j && (if which = 2Z then 0Z < y.score && top_says s.kr y j else none_above s.kr j && top_says s.k y j)
let[@def] best_says (score : score) (s : shares) (y : year) (which : t) (j : t) = match score with Sum -> sum_says s y j | Lead -> lead_says s y which j

(* [l] are the best years of the bodies. With [Top] the year is that of body [b]. *)
let[@def] rec tally (y : t) (l : year list) : t = match l with [] -> 0Z | v :: rest -> let n = tally y rest in if v.year = y then n + 1Z else n
let[@def] layer_says (layer : layer) (l : year list) (y : t) (b : t) (j : t) =
  match layer with
  | Top ->
    (match item l b with
     | Some m -> m.year = y && 0Z < m.score && (match item l j with Some v -> v.score <= m.score && (b <= j || v.score < m.score) | None -> true)
     | None -> y = -1Z && (match item l j with Some v -> v.score <= 0Z | None -> true))
  | Votes ->
    if y = -1Z then j < 0Z || tally j l = 0Z
    else 0Z <= y && 0Z < tally y l && (j < 0Z || (tally j l <= tally y l && (y <= j || tally j l < tally y l)))

(* {1 Section 7} *)

(* The square of the distance of a corner over [u] from the centre in billionths of a degree, in millimetres over 10^9 u. *)
let[@def] corner_gap (k : scales) (u : t) (c : corner) (p : corner) =
  let e = k.east * (1_000_000_000Z * p.x - u * c.x) in let n = k.north * (1_000_000_000Z * p.y - u * c.y) in e * e + n * n
(* Corner [j] of the outer ring of part [i], where [parts] asks for it. *)
let[@def] outer_corner (parts : parts) (o : outline) (i : t) (j : t) : corner option =
  if (match parts with First_part -> i <> 0Z | All -> false) then None else corner_at (Outline o) { p = i; q = 0Z; j }
let[@def] before (i : t) (j : t) (i' : t) (j' : t) = i < i' || (i = i' && j < j')
let[@def] farthest_says (k : scales) (u : t) (parts : parts) (c : corner) (o : outline) (f : farthest) (i : t) (j : t) : bool @ ghost = ghost_ (
  outer_corner parts o f.part f.place === Some f.corner && f.away = corner_gap k u c f.corner
  && (match outer_corner parts o i j with Some p -> let d = corner_gap k u c p in d <= f.away && (d < f.away || not (before i j f.part f.place)) | None -> true))

(* {1 Section 8} *)

(* How many of the maps do not have water at a pixel: their code is not 2, 3 or 4, or they have none. *)
let[@def] rec dry_maps (maps : codes list) (i : t) : t =
  match maps with [] -> 0Z | m :: rest -> (match item m.codes i with Some v -> if 2Z <= v && v <= 4Z then 0Z else 1Z | None -> 1Z) + dry_maps rest i
let[@def] rec map_count (maps : codes list) : t = match maps with [] -> 0Z | _ :: rest -> map_count rest + 1Z
(* The maps have [rows] rows and [cols] columns. *)
let[@def] has_water (need : t) (maps : codes list) (rows : t) (cols : t) (r : t) (c : t) =
  0Z <= r && r < rows && 0Z <= c && c < cols && dry_maps maps (r * cols + c) + need <= map_count maps
let[@def] point_in (g : grid) (p : corner) (r : t) (c : t) =
  g.x0 + c * g.dx <= p.x && p.x < g.x0 + (c + 1Z) * g.dx && g.y0 - (r + 1Z) * g.dy < p.y && p.y <= g.y0 - r * g.dy
(* From the point to the middle of a pixel, over twice the unit. *)
let[@def] middle_gap (k : scales) (g : grid) (p : corner) (r : t) (c : t) =
  let m = twice_middle g r c in let e = k.east * (2Z * p.x - m.x) in let n = k.north * (2Z * p.y - m.y) in e * e + n * n
let[@def] close_enough (limit : t) (u : t) (d : t) = let r = 2Z * u * (limit * 1000Z) in d <= r * r

let[@def] water_says (k : scales) (g : grid) (u : t) (p : corner) (limit : t) (need : t) (maps : codes list) (rows : t) (cols : t) (f : found) (r : t) (c : t) =
  match f with
  | Here q -> point_in g p q.row q.col && has_water need maps rows cols q.row q.col
  | Near w ->
    not (point_in g p r c && has_water need maps rows cols r c)
    && has_water need maps rows cols w.w_row w.w_col && w.w_away = middle_gap k g p w.w_row w.w_col && close_enough limit u w.w_away
    && (not (has_water need maps rows cols r c) || (let d = middle_gap k g p r c in w.w_away <= d && (w.w_away < d || not (before r c w.w_row w.w_col))))
  | None_near -> not (has_water need maps rows cols r c && (point_in g p r c || close_enough limit u (middle_gap k g p r c)))
(* On the flat map the point is at least [limit] metres inside each side of the map. *)
let[@def] reaches_says (k : scales) (g : grid) (u : t) (p : corner) (limit : t) (rows : t) (cols : t) (b : bool) =
  let d = u * (limit * 1000Z) in
  let west = k.east * p.x - d in let east = k.east * p.x + d in let north = k.north * p.y + d in let south = k.north * p.y - d in
  Stdlib.( = ) b (k.east * g.x0 <= west && east <= k.east * (g.x0 + cols * g.dx) && north <= k.north * g.y0 && k.north * (g.y0 - rows * g.dy) <= south)
