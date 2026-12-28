(* The centre and the area of an outline, sections 4, 5 and 9 of the rule. Definition. *)
open Bigint

(* Positions are whole numbers over a unit [u] that is above 0. *)
type corner = { x : t; y : t }
type ring = corner list
type part = ring list

(* {1 Sums over the corners} *)

type sums = { a : t; mx : t; my : t }
let[@def] none (u : unit) = { a = 0Z; mx = 0Z; my = 0Z }
let[@def] plus (s : sums) (t : sums) = { a = s.a + t.a; mx = s.mx + t.mx; my = s.my + t.my }
let[@def] negated (s : sums) = { a = ~-(s.a); mx = ~-(s.mx); my = ~-(s.my) }

(* The side from [p] to [q]. *)
let[@def] term (p : corner) (q : corner) = p.x * q.y - q.x * p.y
let[@def] side (p : corner) (q : corner) =
  let t = term p q in { a = t; mx = (p.x + q.x) * t; my = (p.y + q.y) * t }
(* The sides from [p] over the corners to [first]. *)
let[@def] rec around (first : corner) (p : corner) (rest : ring) =
  match rest with [] -> side p first | q :: later -> plus (side p q) (around first q later)
let[@def] turned (s : sums) = if s.a < 0Z then negated s else if s.a = 0Z then none () else s
let[@def] of_ring (r : ring) = match r with [] -> none () | p :: rest -> turned (around p p rest)

let[@def] rec holes (l : ring list) = match l with [] -> none () | r :: rest -> plus (negated (of_ring r)) (holes rest)
let[@def] of_part (p : part) = match p with [] -> none () | r :: rest -> plus (of_ring r) (holes rest)
let[@def] rec of_outline (l : part list) = match l with [] -> none () | p :: rest -> plus (of_part p) (of_outline rest)

(* {1 Refusals} *)

(* The last corner does not count when it is the first one again. *)
let[@def] same (p : corner) (q : corner) = p.x = q.x && p.y = q.y
let[@def] rec others (first : corner) (rest : ring) = match rest with [] -> 0Z | [ q ] -> if same q first then 0Z else 1Z | _ :: later -> 1Z + others first later
let[@def] corners (r : ring) = match r with [] -> 0Z | p :: rest -> 1Z + others p rest

let[@def] rec enough (p : part) = match p with [] -> true | r :: rest -> 3Z <= corners r && enough rest
let[@def] rec all_enough (l : part list) = match l with [] -> true | p :: rest -> enough p && all_enough rest

let[@def] in_range (u : t) (p : corner) = -180Z * u <= p.x && p.x <= 180Z * u && -60Z * u <= p.y && p.y <= 60Z * u
let[@def] rec ring_in (u : t) (r : ring) = match r with [] -> true | p :: rest -> in_range u p && ring_in u rest
let[@def] rec part_in (u : t) (p : part) = match p with [] -> true | r :: rest -> ring_in u r && part_in u rest
let[@def] rec all_in (u : t) (l : part list) = match l with [] -> true | p :: rest -> part_in u p && all_in u rest

(* The smallest box around the corners so far. *)
type box = Nothing | Box of corner * corner
let[@def] wider (b : box) (p : corner) =
  match b with
  | Nothing -> Box (p, p)
  | Box (l, h) -> Box ({ x = (if p.x < l.x then p.x else l.x); y = (if p.y < l.y then p.y else l.y) }, { x = (if h.x < p.x then p.x else h.x); y = (if h.y < p.y then p.y else h.y) })
let[@def] rec ring_box (b : box) (r : ring) = match r with [] -> b | p :: rest -> ring_box (wider b p) rest
let[@def] rec part_box (b : box) (p : part) = match p with [] -> b | r :: rest -> part_box (ring_box b r) rest
let[@def] rec all_box (b : box) (l : part list) = match l with [] -> b | p :: rest -> all_box (part_box b p) rest
let[@def] narrow (u : t) (b : box) = match b with Nothing -> true | Box (l, h) -> h.x - l.x <= 2Z * u && h.y - l.y <= 2Z * u

(* {1 The answer} *)

type wrong = Few_corners | Corner_out_of_range | Too_wide | No_area
type centre = { cx : t; cy : t }

let[@def] centre_of (u : t) (s : sums) =
  { cx = Real_spec.nearest (1_000_000_000Z * s.mx) (3Z * s.a * u); cy = Real_spec.nearest (1_000_000_000Z * s.my) (3Z * s.a * u) }
let[@def] centre_in (c : centre) = -180_000_000_000Z <= c.cx && c.cx <= 180_000_000_000Z && -60_000_000_000Z <= c.cy && c.cy <= 60_000_000_000Z
let[@def] area_of (u : t) (s : sums) (k : Zone_spec.scales) = Real_spec.nearest (s.a * k.east * k.north) (200Z * u * u)

(* The first of these that holds. *)
let[@def] wrong (u : t) (l : part list) : wrong option =
  if not (all_enough l) then Some Few_corners else if not (all_in u l) then Some Corner_out_of_range else if not (narrow u (all_box Nothing l)) then Some Too_wide
  else let s = of_outline l in if s.a <= 0Z then Some No_area else if not (centre_in (centre_of u s)) then Some Corner_out_of_range else None

(* {1 The area that sets the zone}  The stored area is in square centimetres, when it is a number. *)

type stored = No_number | Area of t

type prefer = Stored | Shape
let[@def] used_area (prefer : prefer) (stored : stored) (shape : t) =
  match prefer, stored with Stored, Area v when 0Z < v -> v | _ -> shape
let[@def] area_in (a : t) = 1Z <= a && a <= 1_000_000_000_000_000Z

type shape = { centre : centre; scales : Zone_spec.scales; shape_area : t }
(* [Area_out_of_range] is a refusal, and its shape is not given out. *)
type answer = Refused of wrong | Area_out_of_range of shape | Centre of shape | Zone of shape * t * Zone_spec.zone
(* [Watershed]: the centre alone is asked for. *)
type wanted = Watershed | Body of prefer * stored * Zone_spec.round

let[@def] shape_right (u : t) (l : part list) (s : shape) : bool @ ghost =
  ghost_ (let sums = of_outline l in s.centre === centre_of u sums && Zone_spec.scales_right s.centre.cy s.scales && s.shape_area = area_of u sums s.scales)
let[@def] right (u : t) (l : part list) (w : wanted) (r : answer) : bool @ ghost =
  ghost_ (match wrong u l, r with
  | Some why, Refused said -> why === said
  | None, Centre s -> shape_right u l s && w === Watershed
  | None, Zone (s, a, z) ->
    shape_right u l s && (match w with Watershed -> false | Body (prefer, stored, round) -> a = used_area prefer stored s.shape_area && area_in a && Zone_spec.zone_right round a z)
  | None, Area_out_of_range s ->
    shape_right u l s && (match w with Watershed -> false | Body (prefer, stored, _) -> not (area_in (used_area prefer stored s.shape_area)))
  | _ -> false)
