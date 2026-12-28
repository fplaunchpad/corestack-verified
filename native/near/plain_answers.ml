(* What the numbers of an answer say about the numbers of its question. Here each number of a line has its name and its place. *)
open Bigint
open Shape_spec
open Rule_spec
open Question_spec
open Plain_shapes
open Plain_bodies
open Plain_rules

(* What is left of a list after its first [n] items. *)
let[@def] rec after_first (l : 'a list) (n : t) : 'a list = if n <= 0Z then l else match l with [] -> [] | _ :: rest -> after_first rest (n - 1Z)

(* {1 What is refused of a whole question}  [n] is the number of a map or of a body, [i] the number of a share, [which] one of the three lists. *)

type fault_place = { n : t; which : t; i : t }
let[@def] bad_limit (limit : t) = limit < 0Z || 10_000Z < limit
let[@def] no_size (g : grid) = g.dx <= 0Z || g.dy <= 0Z
let[@def] odd_map (maps : codes list) (w : fault_place) = match item maps 0Z, item maps w.n with Some m, Some c -> m.c_rows <> c.c_rows || m.c_cols <> c.c_cols | _ -> false
let[@def] bad_need (need : t) (maps : codes list) = need <= 0Z || map_count maps < need
let[@def] list_of (s : shares) (which : t) : t list = if which = 1Z then s.k else if which = 2Z then s.kr else s.krz
let[@def] is_there (v : t option) = match v with Some _ -> true | None -> false
(* A year has a share in one of the lists and not in another. *)
let[@def] odd_lengths (l : shares list) (w : fault_place) =
  match item l w.n with
  | Some s -> let a = is_there (item s.k w.i) in let b = is_there (item s.kr w.i) in let c = is_there (item s.krz w.i) in (a || b || c) && not (a && b && c)
  | None -> false
let[@def] bad_share (l : shares list) (w : fault_place) =
  match item l w.n with Some s -> (match item (list_of s w.which) w.i with Some v -> v < -1Z || 10_000Z < v | None -> false) | None -> false

(* The line is refused for [f]: [w] shows it, and no earlier reason is found at any place [w']. 0 when there is none. *)
let[@def] run_refused (q : question) (f : t) (w : fault_place) (w' : fault_place) =
  match q with
  | Drainage { d_unit = u; lines = _; d_bodies = _ } | Corner { c_unit = u; parts = _; c_bodies = _ } -> if f = 3Z then u <= 0Z else f = 0Z && 0Z < u
  | Type q -> if f = 3Z then q.t_unit <= 0Z else 0Z < q.t_unit && (if f = 4Z then bad_limit q.t_limit else f = 0Z && not (bad_limit q.t_limit))
  | Largest q ->
    let flat = no_size q.small || no_size q.orders.grid || no_size q.catchments.grid in
    if f = 3Z then q.l_unit <= 0Z else 0Z < q.l_unit && (if f = 6Z then flat else f = 0Z && not flat)
  | Years q -> if f = 10Z then odd_lengths q.y_bodies w else not (odd_lengths q.y_bodies w') && (if f = 11Z then bad_share q.y_bodies w else f = 0Z && not (bad_share q.y_bodies w'))
  | Water q ->
    if f = 3Z then q.w_unit <= 0Z
    else 0Z < q.w_unit
      && (if f = 4Z then bad_limit q.w_limit
          else not (bad_limit q.w_limit)
            && (if f = 5Z then beyond q.w_unit q.w_point
                else not (beyond q.w_unit q.w_point)
                  && (if f = 6Z then no_size q.w_grid
                      else not (no_size q.w_grid)
                        && (if f = 7Z then is_empty q.maps
                            else not (is_empty q.maps) && (if f = 8Z then odd_map q.maps w else not (odd_map q.maps w') && (if f = 9Z then bad_need q.need q.maps else f = 0Z && not (bad_need q.need q.maps)))))))
  | Watersheds q ->
    if f = 3Z then q.s_unit <= 0Z
    else 0Z < q.s_unit && (if f = 4Z then bad_limit q.s_limit else not (bad_limit q.s_limit) && (if f = 5Z then beyond q.s_unit q.s_point else f = 0Z && not (beyond q.s_unit q.s_point)))

(* {1 The numbers for one body}  What shows them to be right: places in the body, in a list of lines or features, and what the
   distances are measured with. [root] is the root under the scales, or in section 6 the list that decides. *)

type proof = { a : place; b : place; i : t; v : place; why : common; centre : corner; k : scales; root : t; river : match_ option; canal : match_ option; near : square; to_river : gap; to_canal : gap; seen1 : seen; seen2 : seen }
type others = { any : any; seen : seen }

let[@def] truth (b : bool) = if b then 1Z else 0Z

(* why, touch *)
let[@def] drainage_row (u : t) (lines : runs list) (body : outline) (why : t) (touch : t) (z : proof) (o : others) =
  let x = o.any in
  if why = 0Z then body_refused u body 0Z z.a z.b x.v' x.w' && line_refused u lines 0Z z.i z.v x && touches_says body lines touch z.i z.why x
  else touch = -1Z && (body_refused u body why z.a z.b x.v' x.w' || (body_refused u body 0Z z.a z.b x.v' x.w' && line_refused u lines why z.i z.v x))

(* The distance [mm] is that of the match in millimetres. *)
let[@def] is_length (u : t) (d : square) (mm : t) = rounds_root d.above (d.below * (u * u)) mm

type type_row = { why : t; kind : t; index : t; r1 : t; r2 : t; r3 : t; c1 : t; c2 : t; c3 : t; mm : t; sure : t }
let[@def] no_match (r : type_row) = r.index = -1Z && r.r1 = -1Z && r.r2 = -1Z && r.r3 = -1Z && r.c1 = -1Z && r.c2 = -1Z && r.c3 = -1Z && r.mm = -1Z
let[@def] listed_items (f : features) : feature list = match f with Present l -> l | Absent -> []
let[@def] is_present (f : features) = match f with Present _ -> true | Absent -> false
(* [z.why] is what in the two shapes the distance is that of. *)
let[@def] kind_number (q : types) (body : outline) (r : type_row) (z : proof) (x : any) : bool @ ghost = ghost_ (
  let far (m : match_) = distance_says z.k body m.feature.shape (Some m.far) z.why x.v' x.in' x.i' x.j' && is_length q.t_unit m.far r.mm in
  let says (kind : kind) = kind_says q.partial (is_present q.rivers) (is_present q.canals) z.river z.canal kind in
  if r.kind = 1Z then (match z.river with Some m -> says (River m) && r.index = m.index && r.r1 = m.feature.f1 && r.r2 = m.feature.f2 && r.r3 = m.feature.f3 && r.c1 = -1Z && r.c2 = -1Z && r.c3 = -1Z && far m | None -> false)
  else if r.kind = 2Z then (match z.canal with Some m -> says (Canal m) && r.index = m.index && r.r1 = -1Z && r.r2 = -1Z && r.r3 = -1Z && r.c1 = m.feature.f1 && r.c2 = m.feature.f2 && r.c3 = m.feature.f3 && far m | None -> false)
  else no_match r && (if r.kind = 3Z then says Individual else r.kind = 0Z && says Unknown))
(* [j] is the number of any other river or canal, and [z.to_river] and [z.to_canal] say how far it is. *)
let[@def] type_says (q : types) (body : outline) (r : type_row) (j : t) (z : proof) (o : others) : bool @ ghost = ghost_ (
  let u = q.t_unit in let x = o.any in let rivers = listed_items q.rivers in let canals = listed_items q.canals in
  let own (f : t) = centred_refused u body f z.a z.b x.v' x.w' z.centre in
  if r.why = 0Z then
    own 0Z && feature_refused u rivers 0Z z.i z.v x && feature_refused u canals 0Z z.i z.v x && are_scales 1_000_000_000Z z.centre.y z.k z.root
    && match_says z.k u q.t_limit q.pick q.unnamed body rivers z.river j z.to_river x && match_says z.k u q.t_limit q.pick q.unnamed body canals z.canal j z.to_canal x
    && kind_number q body r z x && r.sure = truth z.k.sure
  else
    r.kind = -1Z && no_match r && r.sure = -1Z
    && (own r.why || (own 0Z && (feature_refused u rivers r.why z.i z.v x || (feature_refused u rivers 0Z z.i z.v x && feature_refused u canals r.why z.i z.v x)))))

(* why, order, catchment, fits. A missing number is -1, and no number that is there is. *)
let[@def] number_or_none (v : t) : t option = if v = -1Z then None else Some v
let[@def] outline_of (small : grid) (b : Rule_spec.body) : outline = match b with Drawn o -> o | Pixels l -> tiles small l
let[@def] largest_row (q : largest) (b : Rule_spec.body) (why : t) (order : t) (catchment : t) (fits : t) (z : proof) (o : others) : bool @ ghost = ghost_ (
  let x = o.any in let own (f : t) = body_refused q.l_unit (outline_of q.small b) f z.a z.b x.v' x.w' in
  let mismatch = (match b, q.fineness with Drawn _, Fine -> true | _ -> false) in
  if why = 0Z then
    own 0Z && not mismatch && largest_says q.fineness q.small q.orders b (number_or_none order) z.seen1 o.seen && largest_says q.fineness q.small q.catchments b (number_or_none catchment) z.seen2 o.seen
    && fits_says (number_or_none order) (number_or_none catchment) fits
  else order = -1Z && catchment = -1Z && fits = -1Z && (own why || (own 0Z && mismatch && why = 17Z)))

(* why, part, place, x, y, distance, sure *)
type corner_row = { why : t; part : t; place : t; x : t; y : t; mm : t; sure : t }
let[@def] corner_says (u : t) (parts : parts) (body : outline) (r : corner_row) (z : proof) (o : others) : bool @ ghost = ghost_ (
  let x = o.any in let own (f : t) = centred_refused u body f z.a z.b x.v' x.w' z.centre in
  if r.why = 0Z then
    let f = { part = r.part; place = r.place; corner = { x = r.x; y = r.y }; away = corner_gap z.k u z.centre { x = r.x; y = r.y } } in
    own 0Z && are_scales 1_000_000_000Z z.centre.y z.k z.root && farthest_says z.k u parts z.centre body f x.i' x.j'
    && is_length (1_000_000_000Z * u) { above = f.away; below = 1Z } r.mm && r.sure = truth z.k.sure
  else own r.why && r.part = -1Z && r.place = -1Z && r.x = -1Z && r.y = -1Z && r.mm = -1Z && r.sure = -1Z)

(* how, reaches, sure, distance, row, column, x, y *)
type water_row = { how : t; reaches : t; sure : t; mm : t; row : t; col : t; x : t; y : t }
let[@def] water_row_says (q : water_near) (r : water_row) (z : proof) (x : any) : bool @ ghost = ghost_ (
  match item q.maps 0Z with
  | None -> false
  | Some m ->
    let u = q.w_unit in
    let says (f : found) = water_says z.k q.w_grid u q.w_point q.w_limit q.need q.maps m.c_rows m.c_cols f x.i' x.j' in
    are_scales u q.w_point.y z.k z.root && r.sure = truth z.k.sure
    && (r.reaches = 0Z || r.reaches = 1Z) && reaches_says z.k q.w_grid u q.w_point q.w_limit m.c_rows m.c_cols (r.reaches = 1Z)
    && (if r.how = 1Z then says (Here { row = r.row; col = r.col }) && r.mm = 0Z && r.x = 2Z * q.w_point.x && r.y = 2Z * q.w_point.y
        else if r.how = 2Z then
          let away = middle_gap z.k q.w_grid q.w_point r.row r.col in let c = twice_middle q.w_grid r.row r.col in
          says (Near { w_row = r.row; w_col = r.col; w_away = away }) && is_length (2Z * u) { above = away; below = 1Z } r.mm && r.x = c.x && r.y = c.y
        else r.how = 0Z && says None_near && r.mm = -1Z && r.row = -1Z && r.col = -1Z && r.x = -1Z && r.y = -1Z))

(* index, why, distance *)
let[@def] shed_says (k : scales) (u : t) (p : corner) (limit : t) (o : outline) (why : t) (mm : t) (z : proof) (x : any) : bool @ ghost = ghost_ (
  if why = 0Z then
    body_refused u o 0Z z.a z.b x.v' x.w'
    && distance_says k o (Line [ [ p ] ]) (Some z.near) z.why x.v' x.in' x.i' x.j' && in_metres limit u z.near && is_length u z.near mm
  else mm = -1Z && body_refused u o why z.a z.b x.v' x.w')
let[@def] watershed_row (q : watersheds) (index : t) (why : t) (mm : t) (z : proof) (x : any) : bool @ ghost = ghost_ (
  match item q.watersheds index with Some o -> shed_says z.k q.s_unit q.s_point q.s_limit o why mm z x | None -> false)

(* {1 All numbers of an answer}  What is asked about, each any number: [n] of a body, or of an entry of section 9;
   [m] of a watershed; [f] of a river or canal that may be nearer. [z] shows the answer to be right for these three, and is the same for
   all places [o] that are then tried. The numbers of body [n] begin after those of the [n] bodies before it, and after the last body
   comes nothing. *)

type numbers = { body_no : t; shed_no : t; other_no : t }
let[@def] ended (n : t) (l : t list) = n < 0Z || is_empty l
let[@def] says (q : question) (l : t list) (which : numbers) (z : proof) (o : others) : bool @ ghost = ghost_ (
  let n = which.body_no in let m = which.shed_no in let f = which.other_no in
  match q with
  | Drainage q ->
    (match item q.d_bodies n, after_first l (2Z * n) with Some b, why :: touch :: _ -> drainage_row q.d_unit q.lines b why touch z o | Some _, _ -> false | None, rest -> ended n rest)
  | Type q ->
    (match l with
     | rivers :: canals :: l ->
       rivers = truth (is_present q.rivers) && canals = truth (is_present q.canals)
       && (match item q.t_bodies n, after_first l (11Z * n) with
           | Some b, why :: kind :: index :: r1 :: r2 :: r3 :: c1 :: c2 :: c3 :: mm :: sure :: _ -> type_says q b { why; kind; index; r1; r2; r3; c1; c2; c3; mm; sure } f z o
           | Some _, _ -> false | None, rest -> ended n rest)
     | _ -> false)
  | Largest q ->
    (match item q.l_bodies n, after_first l (4Z * n) with Some b, why :: order :: catchment :: fits :: _ -> largest_row q b why order catchment fits z o | Some _, _ -> false | None, rest -> ended n rest)
  | Years q ->
    let years = best_years q.score_by q.y_bodies in
    (match l with
     | year :: l ->
       layer_says q.layer years year z.i o.any.j'
       && (match item q.y_bodies n, item years n, after_first l (2Z * n) with
           | Some s, Some y, best :: score :: _ -> best_says q.score_by s y z.root o.any.j' && best = y.year && score = (if y.year = -1Z then -1Z else y.score)
           | None, None, rest -> ended n rest | _ -> false)
     | [] -> false)
  | Corner q ->
    (match item q.c_bodies n, after_first l (7Z * n) with
     | Some b, why :: part :: place :: x :: y :: mm :: sure :: _ -> corner_says q.c_unit q.parts b { why; part; place; x; y; mm; sure } z o | Some _, _ -> false | None, rest -> ended n rest)
  | Water q -> (match l with [ how; reaches; sure; mm; row; col; x; y ] -> water_row_says q { how; reaches; sure; mm; row; col; x; y } z o.any | _ -> false)
  | Watersheds q ->
    (match l with
     | sure :: l ->
       are_scales q.s_unit q.s_point.y z.k z.root && sure = truth z.k.sure
       (* Entry [n] is about a watershed that is refused or near, and the entries are in the order of the list. *)
       && (match after_first l (3Z * n) with
           | index :: why :: mm :: more -> n < 0Z || (watershed_row q index why mm z o.any && (match more with next :: _ -> index < next | [] -> true))
           | rest -> ended n rest)
       (* Watershed [m], which is any, has an entry, number [z.i], or is neither. *)
       && (match item q.watersheds m with
           | Some w ->
             (match after_first l (3Z * z.i) with index :: _ -> 0Z <= z.i && index = m | [] -> false)
             || (body_refused q.s_unit w 0Z z.a z.b o.any.v' o.any.w' && gap_says z.k w (Line [ [ q.s_point ] ]) z.to_river o.any && when_near q.s_limit q.s_unit z.to_river === None)
           | None -> true)
     | [] -> false))
