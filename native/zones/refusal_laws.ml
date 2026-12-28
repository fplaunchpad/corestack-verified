(* Laws of what is accepted and what is refused of an outline, and of the figures that are given out, in other words. *)
open Bigint
open Outline_spec

(* {1 The corners of an outline, one by one} *)

let[@def] equal (p : corner) (q : corner) = p.x = q.x && p.y = q.y
let[@def] rec in_ring (c : corner) (r : ring) = match r with [] -> false | p :: rest -> equal c p || in_ring c rest
let[@def] rec in_part (c : corner) (p : part) = match p with [] -> false | r :: rest -> in_ring c r || in_part c rest
let[@def] rec within (c : corner) (l : part list) = match l with [] -> false | p :: rest -> in_part c p || within c rest

(* Out of range, said by the distance from the equator and from the meridian of Greenwich. *)
let[@def] far (u : t) (c : corner) = 180Z * u < c.x || 180Z * u < ~-(c.x) || 60Z * u < c.y || 60Z * u < ~-(c.y)
let[@def] apart (u : t) (c : corner) (d : corner) = 2Z * u < c.x - d.x || 2Z * u < c.y - d.y

let (range_far @ total) (u : t) (c : corner) (d : {d : corner | equal c d}) : {q : unit | Stdlib.( = ) (in_range u d) (not (far u c))} = ghost_ (in_range_def u d; far_def u c; equal_def c d)
let rec (ring_near @ total) (u : t) (r : {r : ring | ring_in u r}) (c : {c : corner | in_ring c r}) : {q : unit | not (far u c)} =
  ghost_ (ring_in_def u r; in_ring_def c r; match r with [] -> () | p :: rest -> if equal c p then range_far u c p else ring_near u rest c)
let rec (part_near @ total) (u : t) (r : {r : part | part_in u r}) (c : {c : corner | in_part c r}) : {q : unit | not (far u c)} =
  ghost_ (part_in_def u r; in_part_def c r; match r with [] -> () | p :: rest -> if in_ring c p then ring_near u p c else part_near u rest c)
let rec (all_near @ total) (u : t) (r : {r : part list | all_in u r}) (c : {c : corner | within c r}) : {q : unit | not (far u c)} =
  ghost_ (all_in_def u r; within_def c r; match r with [] -> () | p :: rest -> if in_part c p then part_near u p c else all_near u rest c)
let rec (ring_far @ total) (u : t) (r : {r : ring | not (ring_in u r)}) : {c : corner | in_ring c r && far u c} @ ghost =
  ghost_ (ring_in_def u r; match r with [] -> { x = 0Z; y = 0Z } | p :: rest -> equal_def p p; if not (in_range u p) then begin range_far u p p; in_ring_def p r; p end else begin let c = ring_far u rest in in_ring_def c r; c end)
let rec (part_far @ total) (u : t) (r : {r : part | not (part_in u r)}) : {c : corner | in_part c r && far u c} @ ghost =
  ghost_ (part_in_def u r; match r with [] -> { x = 0Z; y = 0Z } | p :: rest -> let c = if not (ring_in u p) then ring_far u p else part_far u rest in in_part_def c r; c)
let rec (all_far @ total) (u : t) (r : {r : part list | not (all_in u r)}) : {c : corner | within c r && far u c} @ ghost =
  ghost_ (all_in_def u r; match r with [] -> { x = 0Z; y = 0Z } | p :: rest -> let c = if not (part_in u p) then part_far u p else all_far u rest in within_def c r; c)

(* {1 The box around the corners}  It holds them all, and each of its sides has a corner. *)

let[@def] holds (b : box) (c : corner) = match b with Nothing -> false | Box (l, h) -> l.x <= c.x && c.x <= h.x && l.y <= c.y && c.y <= h.y
let[@def] contains (b : box) (d : box) = match b, d with
  | _, Nothing -> true | Nothing, _ -> false | Box (l, h), Box (m, k) -> l.x <= m.x && k.x <= h.x && l.y <= m.y && k.y <= h.y
let (wider_holds @ total) (b : box) (p : corner) (c : corner) : {q : unit | contains (wider b p) b && holds (wider b p) p && (not (holds b c) || holds (wider b p) c)} =
  ghost_ (wider_def b p; contains_def (wider b p) b; holds_def (wider b p) p; holds_def b c; holds_def (wider b p) c)
let rec (ring_holds @ total) (b : box) (r : ring) (c : corner) : {q : unit | not (holds b c || in_ring c r) || holds (ring_box b r) c} =
  ghost_ (ring_box_def b r; in_ring_def c r; match r with [] -> () | p :: rest -> wider_holds b p c; equal_def c p; holds_def (wider b p) p; holds_def (wider b p) c; ring_holds (wider b p) rest c)
let rec (part_holds @ total) (b : box) (r : part) (c : corner) : {q : unit | not (holds b c || in_part c r) || holds (part_box b r) c} =
  ghost_ (part_box_def b r; in_part_def c r; match r with [] -> () | p :: rest -> ring_holds b p c; part_holds (ring_box b p) rest c)
let rec (all_holds @ total) (b : box) (r : part list) (c : corner) : {q : unit | not (holds b c || within c r) || holds (all_box b r) c} =
  ghost_ (all_box_def b r; within_def c r; match r with [] -> () | p :: rest -> part_holds b p c; all_holds (part_box b p) rest c)

(* Accepted: no two corners are more than 2 degrees apart in one direction. *)
let (narrow_near @ total) (u : t) (l : {l : part list | narrow u (all_box Nothing l)}) (c : {c : corner | within c l}) (d : {d : corner | within d l}) : {q : unit | not (apart u c d)} =
  ghost_ (let b = all_box Nothing l in all_holds Nothing l c; all_holds Nothing l d; narrow_def u b; holds_def b c; holds_def b d; apart_def u c d)

(* The corners on the four sides, among those of [l] or of the box before. *)
type four = { west : corner; east : corner; south : corner; north : corner }
let[@def] touches (b : box) (f : four) = match b with Nothing -> true | Box (l, h) -> f.west.x = l.x && f.east.x = h.x && f.south.y = l.y && f.north.y = h.y
let (wider_touches @ total) (b : box) (f : {f : four | touches b f}) (p : corner) :
    {g : four | touches (wider b p) g && (equal g.west p || g.west === f.west) && (equal g.east p || g.east === f.east) && (equal g.south p || g.south === f.south) && (equal g.north p || g.north === f.north)
       && (match b with Nothing -> g === { west = p; east = p; south = p; north = p } | _ -> true)} @ ghost =
  ghost_ (touches_def b f; wider_def b p; equal_def p p;
    let g = (match b with
      | Nothing -> { west = p; east = p; south = p; north = p }
      | Box (l, h) -> { west = (if p.x < l.x then p else f.west); east = (if h.x < p.x then p else f.east); south = (if p.y < l.y then p else f.south); north = (if h.y < p.y then p else f.north) }) in
    touches_def (wider b p) g; g)
let rec (same_ring @ total) (r : ring) (c : corner) (d : corner) : {q : unit | not (equal c d) || Stdlib.( = ) (in_ring c r) (in_ring d r)} =
  ghost_ (in_ring_def c r; in_ring_def d r; equal_def c d; match r with [] -> () | p :: rest -> equal_def c p; equal_def d p; same_ring rest c d)
let rec (same_part @ total) (r : part) (c : corner) (d : corner) : {q : unit | not (equal c d) || Stdlib.( = ) (in_part c r) (in_part d r)} =
  ghost_ (in_part_def c r; in_part_def d r; match r with [] -> () | p :: rest -> same_ring p c d; same_part rest c d)
let rec (same_within @ total) (r : part list) (c : corner) (d : corner) : {q : unit | not (equal c d) || Stdlib.( = ) (within c r) (within d r)} =
  ghost_ (within_def c r; within_def d r; match r with [] -> () | p :: rest -> same_part p c d; same_within rest c d)
let[@def] seen (b : box) (f : four) (l : part list) = touches b f && (match b with Nothing -> true | _ -> within f.west l && within f.east l && within f.south l && within f.north l)
let (seen_more @ total) (b : box) (l : part list) (f : {f : four | seen b f l}) (p : {p : corner | within p l}) : {g : four | seen (wider b p) g l} @ ghost =
  ghost_ (seen_def b f l; let g = wider_touches b f p in wider_def b p; seen_def (wider b p) g l;
    same_within l g.west p; same_within l g.east p; same_within l g.south p; same_within l g.north p; g)
let rec (ring_seen @ total) (b : box) (l : part list) (f : {f : four | seen b f l}) (r : ring) (inside : ((c : {c : corner | in_ring c r}) -> {q : unit | within c l}) @ total) :
    {g : four | seen (ring_box b r) g l} @ ghost =
  ghost_ (ring_box_def b r; match r with
  | [] -> f
  | p :: rest -> equal_def p p; in_ring_def p r; inside p; ring_seen (wider b p) l (seen_more b l f p) rest (fun c -> in_ring_def c r; inside c))
let rec (part_seen @ total) (b : box) (l : part list) (f : {f : four | seen b f l}) (r : part) (inside : ((c : {c : corner | in_part c r}) -> {q : unit | within c l}) @ total) :
    {g : four | seen (part_box b r) g l} @ ghost =
  ghost_ (part_box_def b r; match r with
  | [] -> f
  | p :: rest -> part_seen (ring_box b p) l (ring_seen b l f p (fun c -> in_part_def c r; inside c)) rest (fun c -> in_part_def c r; inside c))
let rec (all_seen @ total) (b : box) (l : part list) (f : {f : four | seen b f l}) (r : part list) (inside : ((c : {c : corner | within c r}) -> {q : unit | within c l}) @ total) :
    {g : four | seen (all_box b r) g l} @ ghost =
  ghost_ (all_box_def b r; match r with
  | [] -> f
  | p :: rest -> all_seen (part_box b p) l (part_seen b l f p (fun c -> within_def c r; inside c)) rest (fun c -> within_def c r; inside c))
(* Refused as too wide: there are two such corners. *)
type two = { one : corner; other : corner }
let (wide_apart @ total) (u : {u : t | 0Z <= u}) (l : {l : part list | not (narrow u (all_box Nothing l))}) : {t : two | within t.one l && within t.other l && apart u t.one t.other} @ ghost =
  ghost_ (let o = { x = 0Z; y = 0Z } in let f = { west = o; east = o; south = o; north = o } in let b = all_box Nothing l in
    touches_def Nothing f; seen_def Nothing f l; let g = all_seen Nothing l f l (fun c -> ()) in seen_def b g l; touches_def b g; narrow_def u b;
    apart_def u g.east g.west; apart_def u g.north g.south; if apart u g.east g.west then { one = g.east; other = g.west } else { one = g.north; other = g.south })

(* {1 Rings with too few corners} *)

let[@def] rec ring_among (r : ring) (p : part) : bool @ ghost = ghost_ (match p with [] -> false | q :: rest -> r === q || ring_among r rest)
let[@def] rec among (r : ring) (l : part list) : bool @ ghost = ghost_ (match l with [] -> false | p :: rest -> ring_among r p || among r rest)
let rec (part_enough @ total) (p : {p : part | enough p}) (r : {r : ring | ring_among r p}) : {q : unit | 3Z <= corners r} =
  ghost_ (enough_def p; ring_among_def r p; match p with [] -> () | q :: rest -> corners_def r; corners_def q; if ring_among r rest then part_enough rest r else ())
let rec (each_enough @ total) (l : {l : part list | all_enough l}) (r : {r : ring | among r l}) : {q : unit | 3Z <= corners r} =
  ghost_ (all_enough_def l; among_def r l; match l with [] -> () | p :: rest -> if ring_among r p then part_enough p r else each_enough rest r)
let rec (few_in_part @ total) (p : {p : part | not (enough p)}) : {r : ring | ring_among r p && corners r < 3Z} @ ghost =
  ghost_ (enough_def p; match p with [] -> [] | q :: rest -> let r = if 3Z <= corners q then few_in_part rest else q in ring_among_def r p; r)
let rec (few @ total) (l : {l : part list | not (all_enough l)}) : {r : ring | among r l && corners r < 3Z} @ ghost =
  ghost_ (all_enough_def l; match l with [] -> [] | p :: rest -> let r = if enough p then few rest else few_in_part p in among_def r l; r)

(* A repeated first corner is no corner more, and any other last corner is one. *)
let (corners_repeated @ total) (p : corner) (rest : ring) : {q : unit | corners (p :: Outline_laws.add_last rest p) = 1Z + Outline_laws.length rest} =
  ghost_ (corners_def (p :: Outline_laws.add_last rest p); Outline_laws.count_repeated p rest; Outline_laws.length_def rest)

(* {1 What the program gives out}  An outline is refused for a reason that holds. *)

let[@def] answered (u : t) (l : part list) (w : wanted) (r : answer) : bool @ ghost = ghost_ (0Z < u && right u l w r)

let (refused_rightly @ total) (u : t) (l : part list) (w : wanted) (why : {why : wrong | answered u l w (Refused why)}) :
    {q : unit | match why with
      | No_area -> (of_outline l).a <= 0Z | Corner_out_of_range -> not (all_in u l)
          || (let c = centre_of u (of_outline l) in 180_000_000_000Z < c.cx || c.cx < -180_000_000_000Z || 60_000_000_000Z < c.cy || c.cy < -60_000_000_000Z)
      | Too_wide -> not (narrow u (all_box Nothing l)) | Few_corners -> not (all_enough l)} =
  ghost_ (answered_def u l w (Refused why); right_def u l w (Refused why); wrong_def u l; centre_in_def (centre_of u (of_outline l)))

(* The figures of an accepted outline: [a] is above 0, and the rest is the nearest whole number of what the rule says. *)
let[@def] figures (u : t) (l : part list) (s : shape) =
  let k = of_outline l in let billion = 1_000_000_000Z in
  0Z < k.a && Figure_laws.Fact.is_nearest (billion * k.mx) (3Z * k.a * u) s.centre.cx && Figure_laws.Fact.is_nearest (billion * k.my) (3Z * k.a * u) s.centre.cy
  && Figure_laws.Fact.is_nearest (k.a * s.scales.east * s.scales.north) (200Z * u * u) s.shape_area
  && -180Z * billion <= s.centre.cx && s.centre.cx <= 180Z * billion && -60Z * billion <= s.centre.cy && s.centre.cy <= 60Z * billion
let[@def] shape_of (r : answer) = match r with Refused _ -> None | Area_out_of_range s -> Some s | Centre s -> Some s | Zone (s, _, _) -> Some s
let (figures_right @ total) (u : t) (l : part list) (w : wanted) (r : {r : answer | answered u l w r}) :
    {q : unit | match shape_of r with Some s -> figures u l s && all_enough l && all_in u l && narrow u (all_box Nothing l) | None -> true} =
  ghost_ (answered_def u l w r; right_def u l w r; shape_of_def r; wrong_def u l; let k = of_outline l in centre_of_def u k; centre_in_def (centre_of u k);
    match shape_of r with
    | None -> ()
    | Some s ->
      shape_right_def u l s; figures_def u l s; area_of_def u k s.scales; let d = 3Z * k.a * u in
      let _ : {q : unit | 0Z < d} = () in let _ : {q : unit | 0Z < 200Z * u * u} = () in
      Figure_laws.Fact.nearest_is (1_000_000_000Z * k.mx) d; Figure_laws.Fact.nearest_is (1_000_000_000Z * k.my) d;
      Figure_laws.Fact.nearest_is (k.a * s.scales.east * s.scales.north) (200Z * u * u))

(* The area that sets the zone. With [Shape], or without a stored area above 0, it is that of the outline. *)
let (area_chosen @ total) (u : t) (l : part list) (prefer : prefer) (stored : stored) (round : Zone_spec.round) (r : {r : answer | answered u l (Body (prefer, stored, round)) r}) :
    {q : unit | match r with
      | Zone (s, a, z) -> 1Z <= a && a <= 1_000_000_000_000_000Z && Zone_spec.zone_right round a z
        && (match prefer, stored with Stored, Area v -> if v < 1Z then a = s.shape_area else a = v | _ -> a = s.shape_area)
      | Area_out_of_range s ->
        (match prefer, stored with
         | Stored, Area v when 1Z <= v -> 1_000_000_000_000_000Z < v
         | _ -> s.shape_area < 1Z || 1_000_000_000_000_000Z < s.shape_area)
      | Centre _ -> false | Refused _ -> true} =
  ghost_ (let w = Body (prefer, stored, round) in answered_def u l w r; right_def u l w r;
    match r with Zone (s, a, _) -> used_area_def prefer stored s.shape_area; area_in_def a | Area_out_of_range s -> let a = used_area prefer stored s.shape_area in used_area_def prefer stored s.shape_area; area_in_def a | _ -> ())
(* A watershed is never refused for its area. *)
let (watershed @ total) (u : t) (l : part list) (r : {r : answer | answered u l Watershed r}) : {q : unit | match r with Centre _ | Refused _ -> true | _ -> false} =
  ghost_ (answered_def u l Watershed r; right_def u l Watershed r)

(* The first reason that holds is the one that is given: no reason before it holds. *)
let (first_reason @ total) (u : t) (l : part list) (w : wanted) (why : {why : wrong | answered u l w (Refused why)}) :
    {q : unit | let few = not (all_enough l) in let out = not (all_in u l) in let wide = not (narrow u (all_box Nothing l)) in let empty = (of_outline l).a <= 0Z in
      match why with
      | Few_corners -> few | Corner_out_of_range -> not few && (out || (not wide && not empty && not (centre_in (centre_of u (of_outline l)))))
      | Too_wide -> not few && not out && wide | No_area -> not few && not out && not wide && empty} =
  ghost_ (answered_def u l w (Refused why); right_def u l w (Refused why); wrong_def u l)

(* The corners of a ring are as many as it has, but one less when the last one is the first one again in both directions. *)
let rec (others_counted @ total) (first : corner) (rest : ring) (c : corner) :
    {q : unit | others first (Outline_laws.add_last rest c) = Outline_laws.length rest + (if equal c first then 0Z else 1Z)} =
  ghost_ (Outline_laws.add_last_def rest c; Outline_laws.length_def rest; same_def c first; equal_def c first; others_def first [ c ];
  match rest with [] -> () | q :: later -> others_counted first later c; Outline_laws.others_more first later c q; Outline_laws.length_def later; Outline_laws.add_last_def later c)
let (corners_counted @ total) (p : corner) (rest : ring) (c : corner) :
    {q : unit | corners (p :: Outline_laws.add_last rest c) = Outline_laws.length rest + (if c.x = p.x && c.y = p.y then 1Z else 2Z)} =
  ghost_ (corners_def (p :: Outline_laws.add_last rest c); others_counted p rest c; equal_def c p)
