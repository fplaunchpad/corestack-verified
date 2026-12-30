(* Section 4 of rule_3.md a second time, from the places of the answer: a polygon is the one with the number j of the named ones when it is large and j - 1 large ones are in front of
   it. Nothing is put in order. The words of wide_spec.ml are used for what is in the wide outline, as lean/wide proves them, and of the rest of the definition nothing but the type of
   a question. [a] are the values of the answer behind the 0. *)
open Bigint
open Land_spec
open Plain
open Named_spec

(* {1 One polygon} *)

let[@def] wide (q : named) : Wide_spec.widened = Wide_spec.region_of q.margin q.round q.region
let[@def] ground_in (q : named) (o : outline) : Area_spec.fraction = Areas_plain.sound (Wide_spec.area_in (wide q) (Areas_plain.hundredth ()) o)
let[@def] is_large (q : named) (o : outline) : bool = let f = ground_in q o in q.least * f.Area_spec.d <= f.Area_spec.n
(* The one with the number [p], from 1 on. *)
let[@def] rec polygon_at (p : t) (l : outline list) : outline option = match l with [] -> None | o :: r -> if p = 1Z then Some o else polygon_at (p - 1Z) r

(* {1 All of them} *)

let[@def] rec large_count (q : named) (l : outline list) : t = match l with [] -> 0Z | o :: r -> large_count q r + (if is_large q o then 1Z else 0Z)
(* A polygon with the area [g] and the number [i] is in front of the one with the area [f] and the number [p]. *)
let[@def] in_front (q : named) (g : Area_spec.fraction) (i : t) (f : Area_spec.fraction) (p : t) : bool =
  let his = g.Area_spec.n * f.Area_spec.d in let mine = f.Area_spec.n * g.Area_spec.d in if q.order = 1Z then i < p else mine < his || (mine = his && i < p)
(* Of the polygons [l], the first of which has the number [i]. *)
let[@def] rec front_count (q : named) (f : Area_spec.fraction) (p : t) (i : t) (l : outline list) : t =
  match l with [] -> 0Z | o :: r -> front_count q f p (i + 1Z) r + (if is_large q o && in_front q (ground_in q o) i f p then 1Z else 0Z)
let[@def] rec equal_behind (q : named) (f : Area_spec.fraction) (p : t) (i : t) (l : outline list) : bool =
  match l with [] -> false | o :: r -> equal_behind q f p (i + 1Z) r || (let g = ground_in q o in p < i && is_large q o && g.Area_spec.n * f.Area_spec.d = f.Area_spec.n * g.Area_spec.d)

(* {1 The answer} *)

let[@def] rec places_told (q : named) (l : Area_spec.corner option list) (a : t option list) : bool =
  match l with
  | [] -> (match a with [] -> true | _ :: _ -> false)
  | p :: r ->
    (match a with
     | v :: Some why :: b -> (match p with None -> (match v with None -> why = 4Z | Some _ -> false) | Some c -> (match v with None -> false | Some v -> why = 0Z && v = flag (Wide_spec.place_in (wide q) c))) && places_told q r b
     | _ -> false)
let[@def] rec ridges_told (q : named) (l : part list) (a : t option list) : bool =
  match l with [] -> places_told q q.places a | w :: r -> (match a with Some v :: b -> v = flag (Wide_spec.line_in (wide q) w) && ridges_told q r b | _ -> false)
let[@def] rec areas_told (q : named) (l : outline list) (a : t option list) : bool =
  match l with [] -> ridges_told q q.ridges a | o :: r -> (match a with Some v :: b -> (let f = ground_in q o in is_nearest f.Area_spec.n f.Area_spec.d v) && areas_told q r b | _ -> false)
(* The polygon [p] is the one with the number [j], and [v] and [w] are its area in cm2 and in the unit. *)
let[@def] is_named (q : named) (j : t) (p : t) (v : t) (w : t) : bool =
  match polygon_at p q.polygons with
  | None -> false
  | Some o -> let f = ground_in q o in is_large q o && front_count q f p 1Z q.polygons = j - 1Z && is_nearest f.Area_spec.n f.Area_spec.d v && is_nearest f.Area_spec.n (f.Area_spec.d * q.unit_) w
(* A large one that is not smaller than the last one that is named, [last], comes behind it. *)
let[@def] is_cut_at (q : named) (last : t) : bool = q.order <> 1Z && (match polygon_at last q.polygons with None -> false | Some o -> equal_behind q (ground_in q o) last 1Z q.polygons)
(* From the number [j] to the number [k]. [last] is the one before, 0 when there is none, and [cut] is what the answer says. *)
let[@def] rec named_from (q : named) (cut : t) (j : t) (k : t) (last : t) (a : t option list) : bool =
  if k < j then cut = flag (is_cut_at q last) && areas_told q q.polygons a
  else match a with Some p :: Some v :: Some w :: b -> is_named q j p v w && named_from q cut (j + 1Z) k p b | _ -> false
[@@decreases if k < j then 0Z else k - j + 1Z]
let[@def] named_told (q : named) (a : t option list) : bool =
  match a with
  | Some n :: Some cut :: Some k :: b -> n = large_count q q.polygons && (if n < q.top then k = n else k = q.top) && named_from q cut 1Z k 0Z b
  | _ -> false

(* {1 Refusals} *)

let[@def] named_words_bad (q : named) : bool =
  outside 0Z q.margin 10_000_000_000_000Z || outside 1Z q.round 64Z || outside 0Z q.order 1Z || outside 1Z q.least 100_000_000_000_000_000Z || outside 0Z q.top 1_000_000Z || outside 1Z q.unit_ 1_000_000_000Z
let[@def] rec ridges_in (l : part list) : t = match l with [] -> 0Z | _ :: r -> ridges_in r + 1Z
(* Of a ridge only the parts and the corners count, and not the ridge. *)
let[@def] rec things_of_ridges (l : part list) : t = match l with [] -> 0Z | w :: r -> things_of_ridges r + Land_plain.things_of_part w - 1Z
let[@def] named_too_much (q : named) : bool =
  1_000_000Z < Towns_plain.watersheds_in q.polygons || 1_000_000Z < ridges_in q.ridges || 1_000_000Z < Towns_plain.places_in q.places
  || 100_000_000Z < Land_plain.things_of q.region + Towns_plain.things_of_region q.polygons + things_of_ridges q.ridges
(* A corner that is nearer to a border of the map than the margin. *)
let[@def] rec some_near_border (m : t) (r : ring) : bool =
  match r with
  | [] -> false
  | c :: s -> some_near_border m s || 180_000_000_000_000_000Z - m < c.Area_spec.x || c.Area_spec.x < m - 180_000_000_000_000_000Z || 60_000_000_000_000_000Z - m < c.Area_spec.y || c.Area_spec.y < m - 60_000_000_000_000_000Z
let[@def] rec part_near_border (m : t) (p : part) : bool = match p with [] -> false | r :: s -> part_near_border m s || some_near_border m r
let[@def] rec land_near_border (m : t) (o : outline) : bool = match o with [] -> false | p :: s -> land_near_border m s || part_near_border m p
let[@def] rec some_ridge_far (l : part list) : bool = match l with [] -> false | w :: r -> some_ridge_far r || Land_plain.part_far w
let[@def] named_out_of_range (q : named) : bool = land_near_border q.margin q.region || Towns_plain.region_far q.polygons || some_ridge_far q.ridges || Towns_plain.some_place_far q.places
