(* How the parts are found. Nothing is proved of this: what comes out is looked at by part_check.ml, ring_check.ml and by a comparison with the list of the edges.
   Around each corner the edges are sorted by their direction. An edge that comes in is followed by the one that goes out next to it, with points of the shape between
   the two. So one walks around one piece of the shape, and where a corner is met again the loop since then is a ring of its own. *)
open Bigint
open In_shapes
open Shape_spec
open Cell_spec
open Border_spec
open Edge_spec

(* {1 A table}  from the whole numbers above 0. *)
type 'a table = Bare | Fork of 'a table * 'a option * 'a table [@@inductive]
let[@def] rec look (k : t) (m : 'a table) : 'a option = match m with Bare -> None | Fork (a, v, b) -> if k <= 1Z then v else if k mod 2Z = 0Z then look (k / 2Z) a else look (k / 2Z) b
let[@def] rec store (k : t) (v : 'a option) (m : 'a table) : 'a table =
  if k <= 1Z then (match m with Bare -> Fork (Bare, v, Bare) | Fork (a, _, b) -> Fork (a, v, b))
  else let h = k / 2Z in match m with
    | Bare -> if k mod 2Z = 0Z then Fork (store h v Bare, None, Bare) else Fork (Bare, None, store h v Bare)
    | Fork (a, u, b) -> if k mod 2Z = 0Z then Fork (store h v a, u, b) else Fork (a, u, store h v b)
[@@decreases if 1Z < k then k else 0Z]

(* {1 The ends of the edges around a corner} *)
type bend = { spot : point; dx : t; dy : t; out : bool; edge : t }
let[@def] ends_of (p : piece) (i : t) (more : bend list list) : bend list list =
  let a = arrow_of p in
  let d = (match p with Slanted (o, _) -> let e = o.wall.along in if o.wall.north then { x = e.lean; y = e.rise } else { x = 0Z - e.lean; y = 0Z - e.rise } | Level (y, e, f) -> { x = (if is_west e f y then 1Z else -1Z); y = 0Z }) in
  [ { spot = a.from_; dx = d.x; dy = d.y; out = true; edge = i } ] :: [ { spot = a.to_; dx = 0Z - d.x; dy = 0Z - d.y; out = false; edge = i } ] :: more
let[@def] upper (b : bend) : bool = 0Z < b.dy || (b.dy = 0Z && 0Z < b.dx)
(* By the corner, and around it against the clock from the east on. *)
let[@def] bend_first (a : bend) (b : bend) : bool =
  let p = a.spot in let q = b.spot in
  if is_less p.py q.py then true else if is_less q.py p.py then false else if is_less p.px q.px then true else if is_less q.px p.px then false
  else if upper a then not (upper b) || 0Z <= a.dx * b.dy - a.dy * b.dx else not (upper b) && 0Z <= a.dx * b.dy - a.dy * b.dx
let[@def] rec bends (l : bend list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + bends rest
let rec (bends_up @ total) (l : bend list) : {u : unit | 0Z <= bends l} = bends_def l; match l with [] -> () | _ :: rest -> bends_up rest
let[@def] rec weave (k : bend list) (l : bend list) : bend list =
  match k with
  | [] -> l
  | a :: k_later -> (match l with [] -> k | b :: l_later -> ghost_ (bends_def k; bends_def l; bends_up k_later; bends_up l_later); if bend_first a b then a :: weave k_later (b :: l_later) else b :: weave (a :: k_later) l_later)
[@@decreases bends k + bends l]
let[@def] rec weave_two (l : bend list list) : bend list list = match l with [] -> [] | k :: later -> (match later with [] -> [ k ] | m :: rest -> weave k m :: weave_two rest)
let[@def] rec weave_all (l : bend list list) : bend list = match l with [] -> [] | k :: later -> weave k (weave_all later)
let[@def] rec weave_in (rounds : t) (l : bend list list) : bend list = if 0Z < rounds then weave_in (rounds - 1Z) (weave_two l) else weave_all l
[@@decreases if 0Z < rounds then rounds else 0Z]
let[@def] rec all_ends (l : piece list) (i : t) : bend list list = match l with [] -> [] | p :: rest -> ends_of p i (all_ends rest (i + 1Z))

(* {1 Which edge follows}  [next] has for each edge the one that follows, and [corner] the number of the corner at which it begins. *)
type joints = { next : t table; corner : t table; number : t; last_out : t option; waiting : t option }
let[@def] close_corner (j : joints) : joints =
  let next = (match j.waiting with None -> j.next | Some e -> store e j.last_out j.next) in { next; corner = j.corner; number = j.number + 1Z; last_out = None; waiting = None }
let[@def] join_end (b : bend) (j : joints) : joints =
  if b.out then { next = j.next; corner = store b.edge (Some j.number) j.corner; number = j.number; last_out = Some b.edge; waiting = j.waiting }
  else match j.last_out with None -> { next = j.next; corner = j.corner; number = j.number; last_out = None; waiting = Some b.edge } | Some _ -> { next = store b.edge j.last_out j.next; corner = j.corner; number = j.number; last_out = j.last_out; waiting = j.waiting }
let[@def] rec join_all (l : bend list) (j : joints) : joints =
  match l with [] -> j | b :: rest -> let k = join_end b j in (match rest with [] -> close_corner k | c :: _ -> join_all rest (if Touch_check.same_spot b.spot c.spot then k else close_corner k))
let[@def] rec heights_of (l : bend list) : item list =
  match l with [] -> [] | b :: rest -> let more = heights_of rest in let y = b.spot.py in
    (match more with [] -> [ height y.Area_spec.n y.Area_spec.d ] | h :: _ -> if h.above = y.Area_spec.n && h.below = y.Area_spec.d then more else height y.Area_spec.n y.Area_spec.d :: more)

(* {1 The walk}  The path has the edge that came last first, each with its corner. A ring is given with its edges in their order. *)
type step = { at : t; by : t }
type trail = { path : step list; there : bool table; used : bool table; loops : t list list }
type cutting = { loop : t list; rest_ : step list; free : bool table }
let[@def] rec cut_off (c : t) (l : step list) (loop : t list) (there : bool table) : cutting =
  match l with [] -> { loop; rest_ = []; free = there } | s :: rest -> let free = store s.at None there in if s.at = c then { loop = s.by :: loop; rest_ = rest; free } else cut_off c rest (s.by :: loop) free
let[@def] arrive (c : t) (r : trail) : trail =
  match look c r.there with None -> r | Some _ -> let k = cut_off c r.path [] r.there in { path = k.rest_; there = k.free; used = r.used; loops = k.loop :: r.loops }
let[@def] rec go_on (fuel : t) (j : joints) (e : t) (r : trail) : trail =
  if fuel <= 0Z then r else match look e j.corner with None -> r | Some c ->
    let s = arrive c r in
    (match look e s.used with
     | Some _ -> s
     | None -> let u = { path = { at = c; by = e } :: s.path; there = store c (Some true) s.there; used = store e (Some true) s.used; loops = s.loops } in (match look e j.next with None -> u | Some f -> go_on (fuel - 1Z) j f u))
[@@decreases if 0Z < fuel then fuel else 0Z]
let[@def] rec all_loops (n : t) (j : joints) (l : piece list) (i : t) (r : trail) : t list list =
  match l with [] -> r.loops | _ :: rest -> all_loops n j rest (i + 1Z) (match look i r.used with Some _ -> r | None -> let s = go_on (n + 1Z) j i r in { path = []; there = Bare; used = s.used; loops = s.loops })
(* A ring begins with its lowest edge. *)
let[@def] rec least_of (k : t) (l : t list) : t = match l with [] -> k | i :: rest -> least_of (if i < k then i else k) rest
let[@def] rec turned (k : t) (l : t list) (before_ : t list) : t list = match l with [] -> List_help.reversed before_ [] | i :: rest -> if i = k then List_help.append l (List_help.reversed before_ []) else turned k rest (i :: before_)
let[@def] from_lowest (l : t list) : t list = match l with [] -> [] | i :: rest -> turned (least_of i rest) l []

(* {1 Which ring lies in which}  The rows are gone through as in the check. A ring that is met for the first time lies in the one that was entered last. *)
type nest = { inside_of : t; depth : t }
let[@def] rec nest_row (stack : t list) (l : Row_check.marked list) (m : nest table) : nest table =
  match l with
  | [] -> m
  | w :: rest ->
    let g = w.Row_check.tag.Row_check.number in
    (match stack with
     | [] -> nest_row (g :: stack) rest (match look g m with Some _ -> m | None -> store g (Some { inside_of = 0Z; depth = 0Z }) m)
     | top :: below -> if g = top then nest_row below rest m else nest_row (g :: stack) rest (match look g m with Some _ -> m | None -> store g (Some { inside_of = top; depth = (match look top m with None -> 0Z | Some k -> k.depth + 1Z) }) m))
let[@def] rec nest_all (a : item) (heights : item list) (row : Row_check.marked list) (later : Row_check.marked list) (m : nest table) : nest table =
  match heights with [] -> m | b :: more -> let r = Sweep_check.begun a b (Sweep_check.not_ended a row) later in nest_all b more r.Sweep_check.row r.Sweep_check.later (nest_row [] r.Sweep_check.row m)

(* {1 The parts} *)
let[@def] rec by_number (l : piece list) (i : t) (m : piece table) : piece table = match l with [] -> m | p :: rest -> by_number rest (i + 1Z) (store i (Some p) m)
let[@def] rec pieces_at (l : t list) (m : piece table) : piece list = match l with [] -> [] | i :: rest -> let more = pieces_at rest m in (match look i m with None -> more | Some p -> p :: more)
let[@def] rec loops_by_first (l : t list list) (m : t list table) : t list table =
  match l with [] -> m | k :: rest -> let k = from_lowest k in loops_by_first rest (match k with [] -> m | i :: _ -> store i (Some k) m)
let[@def] rec walls_of_loops (l : t list list) (ps : piece table) (more : Row_check.marked list) : Row_check.marked list =
  match l with [] -> more | k :: rest ->
    let later = walls_of_loops rest ps more in (match from_lowest k with [] -> later | i :: more_ -> Part_check.walls_and { Row_check.number = i; part = 0Z; rank = 0Z; hole = false } (pieces_at (i :: more_) ps) later)
(* A ring with the number of its lowest edge is a hole when it lies in an odd number of rings. *)
type sorted_out = { holes_in : t list table; outers : t list }
let[@def] rec sort_out (n : t) (loops : t list table) (m : nest table) (s : sorted_out) : sorted_out =
  if n <= 0Z then s else sort_out (n - 1Z) loops m (match look n loops with None -> s | Some _ ->
    (match look n m with
     | None -> s
     | Some k -> if k.depth mod 2Z = 0Z then { holes_in = s.holes_in; outers = n :: s.outers }
       else { holes_in = store k.inside_of (Some (n :: (match look k.inside_of s.holes_in with None -> [] | Some l -> l))) s.holes_in; outers = s.outers }))
[@@decreases if 0Z < n then n else 0Z]
(* A part by the numbers of its edges, with the place of each ring in an order for condition 9. *)
type loop_ = { edges_ : t list; deep_ : t }
let[@def] loop_no (i : t) (loops : t list table) (m : nest table) : loop_ = { edges_ = (match look i loops with None -> [] | Some l -> l); deep_ = (match look i m with None -> 0Z | Some k -> k.depth) }
let[@def] rec loops_no (l : t list) (loops : t list table) (m : nest table) : loop_ list = match l with [] -> [] | i :: rest -> loop_no i loops m :: loops_no rest loops m

(* {1 The order}  From ring to ring over the corners that they have in common. *)
let[@def] rec meet_here (r : t) (l : t list) (corner : t table) (m : t list table) : t list table =
  match l with [] -> m | e :: rest -> meet_here r rest corner (match look e corner with None -> m | Some c -> store c (Some (r :: (match look c m with None -> [] | Some k -> k))) m)
let[@def] rec meet_all (r : t) (l : loop_ list) (corner : t table) (m : t list table) : t list table = match l with [] -> m | k :: rest -> meet_all (r + 1Z) rest corner (meet_here r k.edges_ corner m)
type visit = { work : t list; met : t list table }
let[@def] rec neighbours (l : t list) (corner : t table) (v : visit) : visit =
  match l with [] -> v | e :: rest -> neighbours rest corner (match look e corner with None -> v | Some c -> (match look c v.met with None -> v | Some k -> { work = List_help.append k v.work; met = store c None v.met }))
let[@def] rec by_place (l : loop_ list) (r : t) (m : loop_ table) : loop_ table = match l with [] -> m | k :: rest -> by_place rest (r + 1Z) (store r (Some k) m)
let[@def] rec put_places (fuel : t) (rings : loop_ table) (corner : t table) (v : visit) (n : t) (places : t table) : t table =
  if fuel <= 0Z then places else match v.work with
    | [] -> places
    | r :: rest -> let w = { work = rest; met = v.met } in
      (match look r places with
       | Some _ -> put_places (fuel - 1Z) rings corner w n places
       | None -> (match look r rings with None -> put_places (fuel - 1Z) rings corner w n places | Some k -> put_places (fuel - 1Z) rings corner (neighbours k.edges_ corner w) (n + 1Z) (store r (Some n) places)))
[@@decreases if 0Z < fuel then fuel else 0Z]
let[@def] rec from_to (i : t) (n : t) : t list = if n < i then [] else i :: from_to (i + 1Z) n
[@@decreases if n < i then 0Z else n - i + 1Z]
let[@def] rec list_places (i : t) (n : t) (m : t table) : t list = if n < i then [] else (match look i m with None -> 0Z | Some k -> k) :: list_places (i + 1Z) n m
[@@decreases if n < i then 0Z else n - i + 1Z]
let[@def] rec size_of (l : loop_ list) : t = match l with [] -> 0Z | k :: rest -> List_help.long k.edges_ + 1Z + size_of rest
let[@def] rec many_loops (l : loop_ list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + many_loops rest
let[@def] places_for (l : loop_ list) (corner : t table) : t list =
  let n = many_loops l in list_places 1Z n (put_places (size_of l + n + 1Z) (by_place l 1Z Bare) corner { work = from_to 1Z n; met = meet_all 1Z l corner Bare } 0Z Bare)

(* {1 All together} *)
type found = { part : Part_check.loops; places : t list }
type answer = { found : found list; heights : item list }
let[@def] rec rings_with (l : loop_ list) (ps : piece table) : Part_check.loop list = match l with [] -> [] | k :: rest -> { Part_check.pieces = pieces_at k.edges_ ps; deep = k.deep_ } :: rings_with rest ps
let[@def] rec parts_with (l : t list) (loops : t list table) (m : nest table) (s : sorted_out) (corner : t table) (ps : piece table) : found list =
  match l with
  | [] -> []
  | i :: rest ->
    let o = loop_no i loops m in let hs = loops_no (match look i s.holes_in with None -> [] | Some h -> h) loops m in
    { part = { Part_check.outer = { Part_check.pieces = pieces_at o.edges_ ps; deep = o.deep_ }; holes = rings_with hs ps }; places = places_for (o :: hs) corner } :: parts_with rest loops m s corner ps
let[@def] rec many_pieces (l : piece list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + many_pieces rest
(* The pieces are given in the order of their edges. *)
let[@def] find_parts (l : piece list) : answer =
  let n = many_pieces l in let ends = weave_in 32Z (all_ends l 1Z) in let j = join_all ends { next = Bare; corner = Bare; number = 1Z; last_out = None; waiting = None } in
  let loops = all_loops n j l 1Z { path = []; there = Bare; used = Bare; loops = [] } in let ps = by_number l 1Z Bare in let hs = heights_of ends in let firsts = loops_by_first loops Bare in
  let m = (match hs with [] -> Bare | a :: more -> nest_all a more [] (Part_check.by_height (walls_of_loops loops ps [])) Bare) in
  let s = sort_out n firsts m { holes_in = Bare; outers = [] } in { found = parts_with s.outers firsts m s j.corner ps; heights = hs }
