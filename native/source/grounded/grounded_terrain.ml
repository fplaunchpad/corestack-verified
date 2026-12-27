(* Terrain and labels of land cover without ground areas in the input: ../terrain with the areas of the rows of both grids
   worked out from their corners. Definition, laws and code.

   What [Terrain_source] says of codes, landforms, numbers, years and grids is used as it is. Its sums over pixels are written
   again. They take a source of [Terrain_source] and do not look at its ground areas, so that ../relief can use them too. *)
open Outline_spec
open Values
open Shared_terrain
open Plane
module T = Terrain_source

(* {1 What goes in}  As in [Terrain_source], without the ground areas. *)
type input = { outline : outline; a : file; b : file; c : file; landforms : T.landforms; number : bool }

let[@def] with_grounds (i : input) (g : ground) (own : ground) : T.source =
  { outline = i.outline; a = i.a; b = i.b; c = i.c; landforms = i.landforms; ground = g; own_ground = own; number = i.number }
let[@def] bare (i : input) : T.source = with_grounds i (nothing ()) (nothing ())

(* {1 Areas}  Over all pixels of the plane. With 15 for [g]: all pixels of the watershed. *)

(* What a pixel of row [r] counts. *)
let[@def] count_in (number : bool) (c : corner) (r : int) = if number then 1 else (area_in c) r

let[@def] form_sum (s : T.source) (g : int) = everywhere (T.form_at s) (count_in s.number (T.own_corner s)) g
let[@def] cover_sum (s : T.source) (g : int) = everywhere (T.relief_at s) (count_in s.number s.a.corner) g
let[@def] side_sum (s : T.source) (side : Terrain_spec.side) (tie : Terrain_spec.tie) (g : int) =
  everywhere (T.side_at s side tie) (count_in s.number s.a.corner) g

(* The ground area of the watershed on the grid of the land cover, and on that of the landforms. *)
let[@def] extent (s : T.source) = everywhere (T.relief_at s) (area_in s.a.corner) 15
let[@def] own_extent (s : T.source) = everywhere (T.form_at s) (area_in (T.own_corner s)) 15

let[@def] rec kind_sum (s : T.source) (k : int) (g : int) =
  if 0 < g then kind_sum s k (g - 1) + (if Terrain_spec.terrain (g - 1) = k then form_sum s (g - 1) else 0) else 0
[@@decreases let g : int = g in if 0 < g then g else 0]

(* {1 The figures} *)

let[@def] terrain_is (c : Terrain_spec.centres) (s : T.source) (f : Terrain_labels.figures) =
  Iarray.length f.parts = 5 && item f.parts 0 = kind_sum s 0 15 && item f.parts 1 = kind_sum s 1 15
  && item f.parts 2 = kind_sum s 2 15 && item f.parts 3 = kind_sum s 3 15 && item f.parts 4 = kind_sum s 4 15
  && f.whole = item f.parts 0 + item f.parts 1 + item f.parts 2 + item f.parts 3 + item f.parts 4
  && f.total = form_sum s 15 && Terrain_labels.figured false c.of_terrain true true true f

let[@def] side_is (rule : Terrain_spec.rule) (s : T.source) (side : Terrain_spec.side) (centres : Terrain_spec.points)
    (list : int iarray) (label : int) (sure : bool) (f : Terrain_labels.figures) =
  let area (g : int) : int = side_sum s side rule.tie g in
  Iarray.length f.parts = 7 && item f.parts 0 = area 1 && item f.parts 1 = area 2 && item f.parts 2 = area 3
  && item f.parts 3 = area 4 && item f.parts 4 = area 5 && item f.parts 5 = area 6 && item f.parts 6 = area 7
  && f.whole = item f.parts 0 + item f.parts 1 + item f.parts 2 + item f.parts 3 + item f.parts 4 + item f.parts 5
    + item f.parts 6 + area 8 + area 11 + (if rule.own then 0 else area 9)
    + (if rule.empty then area 12 + (if rule.own then 0 else area 13) else 0)
  && f.total = cover_sum s 15
  && Terrain_labels.figured (match side with Plains -> false | Slopes -> true) centres (rule.least < extent s)
       (Terrain_labels.asked rule (extent s) label list) sure f

(* {1 Answers} *)

let[@def] few (s : T.source) =
  extent s <= Terrain_labels.most_ground () && own_extent s <= Terrain_labels.most_ground ()
  && form_sum s 15 <= Terrain_labels.most_ground () && cover_sum s 15 <= Terrain_labels.most_ground ()
let[@def] met (s : T.source) = extent s <= 0 || 0 < own_extent s

(* Each pixel of the watershed has a ground area, on both grids. *)
let[@def] all_grounded (s : T.source) = all_have (T.relief_at s) s.a.corner && all_have (T.form_at s) (T.own_corner s)

type refusal =
  | Not of T.refusal                       (* for a reason of [Terrain_source] in which no area is *)
  | Large
  | Unseen
  | No_area of window * Earth.lack         (* a row of the smallest window has pixels without an area, and why *)
  | No_own_area of window * Earth.lack     (* the same on the landforms' grid *)

let[@def] of_areas (r : T.refusal) = match r with Ground _ -> true | Own_ground _ -> true | Large -> true | Unseen -> true
    | _ -> false

let[@def] refusal_right (rule : Terrain_spec.rule) (c : Terrain_spec.centres) (s : T.source) (r : refusal) =
  match r with
  | Not r -> not (of_areas r) && T.right rule c s (T.Refused r)
  | Large -> not (few s)
  | Unseen -> not (met s)
  | No_area (w, l) -> T.numbers s && lacks_area s.a.corner (T.region s) w l
  | No_own_area (w, l) -> T.numbers s && lacks_area (T.own_corner s) (T.region s) w l

type answer = Figures of T.figures | Refused of refusal

let[@def] is_answer (rule : Terrain_spec.rule) (c : Terrain_spec.centres) (i : input) (a : answer) =
  let s = bare i in
  match a with
  | Refused r -> refusal_right rule c s r
  | Figures x -> T.accepted c s && all_grounded s && T.reached s && few s && met s && terrain_is c s x.terrain
    && side_is rule s Plains c.of_plains c.with_plains x.terrain.label x.terrain.safe x.plains
    && side_is rule s Slopes c.of_slopes c.with_slopes x.terrain.label x.terrain.safe x.slopes

(* {1 The same with the arrays}  Used in the proofs only. [s] has the arrays, and [b] is the same without. *)

type pair = { s : T.source; b : T.source; w : window; v : window }

type alike = {k : pair | k.s.outline === k.b.outline && k.s.a === k.b.a && k.s.b === k.b.b && k.s.c === k.b.c
  && k.s.landforms === k.b.landforms && k.s.number = k.b.number}

let (grids_same @ total) (k : alike) :
    {u : unit | let s = k.s in let b = k.b in T.grid s === T.grid b && T.own_grid s === T.own_grid b && T.region s === T.region b
      && T.own_corner s === T.own_corner b && T.grid b === grid_of b.a.corner && T.own_grid b === grid_of (T.own_corner b)} =
  T.grid_def k.s; T.grid_def k.b; T.own_grid_def k.s; T.own_grid_def k.b; T.region_def k.s; T.region_def k.b;
  T.own_corner_def k.s; T.own_corner_def k.b

let (codes_same @ total) (k : alike) (p : place) :
    {u : unit | let s = k.s in let b = k.b in T.landform s p = T.landform b p && T.landform_under s p = T.landform_under b p
      && (T.relief_at s) p = (T.relief_at b) p && (T.form_at s) p = (T.form_at b) p
      && T.unmapped s p = T.unmapped b p && (T.own_unreached s) p = (T.own_unreached b) p
      && (T.unreached s) p = (T.unreached b) p
      && (belongs (T.grid b) (T.region b) p.r p.c || (T.relief_at b) p = 15)
      && (belongs (T.own_grid b) (T.region b) p.r p.c || (T.form_at b) p = 15)} =
  let s = k.s in let b = k.b in
  let r = T.row_under (T.own_grid b) (T.grid b) p.r in let c = T.column_under (T.own_grid b) (T.grid b) p.c in
  grids_same k; T.landform_def s p; T.landform_def b p; T.landform_def s { r; c }; T.landform_def b { r; c };
  T.landform_under_def s p; T.landform_under_def b p; T.relief_at_def s p; T.relief_at_def b p; T.form_at_def s p;
  T.form_at_def b p; T.unmapped_def s p; T.unmapped_def b p; T.own_unreached_def s p; T.own_unreached_def b p;
  T.unreached_def s p; T.unreached_def b p; T.row_next_def s p.r; T.row_next_def b p.r; T.column_next_def s p.c;
  T.column_next_def b p.c; T.unmapped_def s { r; c }; T.unmapped_def b { r; c };
  Zone.meaning_def (belongs (T.grid b) (T.region b) p.r p.c) (T.landform_under b p);
  Zone.meaning_def (belongs (T.own_grid b) (T.region b) p.r p.c) (T.landform b p)

let (sides_same @ total) (k : alike) (d : Terrain_spec.side) (t : Terrain_spec.tie) (p : place) :
    {u : unit | (T.side_at k.s d t) p = (T.side_at k.b d t) p
      && (belongs (T.grid k.b) (T.region k.b) p.r p.c || (T.side_at k.b d t) p = 15)} =
  let s = k.s in let b = k.b in let g = T.grid b in let o = T.region b in
  grids_same k; codes_same k p; T.side_at_def s d t p; T.side_at_def b d t p;
  Terrain_spec.code_def d t (belongs g o p.r p.c) ((T.relief_at b) p) (code_of g o b.a p) (code_of g o b.b p) (code_of g o b.c p)

(* [w] and [v] are the smallest windows on the two grids, and the arrays have the areas of their rows. *)
let[@def] served (k : pair) =
  ready k.b.a.corner (T.region k.b) k.w k.s.ground && ready (T.own_corner k.b) (T.region k.b) k.v k.s.own_ground
type case = {k : alike | served k}

let (weighs_same @ total) (k : case) (r : int) :
    {u : unit | let s = k.s in let b = k.b in
      ((ground_at s.ground) r <> (area_in b.a.corner) r
        || (T.weigh s.number s.ground) r = (count_in b.number b.a.corner) r)
      && ((ground_at s.own_ground) r <> (area_in (T.own_corner b)) r
        || (T.weigh s.number s.own_ground) r = (count_in b.number (T.own_corner b)) r)} =
  let s = k.s in let b = k.b in served_def k; 
  T.weigh_def s.number s.ground r; T.weigh_def s.number s.own_ground r; count_in_def b.number b.a.corner r;
  count_in_def b.number (T.own_corner b) r

(* The two sums over the landforms' grid, by ground and by what a pixel counts. *)
let (forms_are @ total) (k : case) (g : int) :
    {u : unit | T.form_area k.s g = form_sum k.b g && T.own_size k.s = own_extent k.b
      && all_have_ground (T.form_at k.s) k.s.own_ground = all_have (T.form_at k.b) (T.own_corner k.b)} =
  let s = k.s in let b = k.b in let c = T.own_corner b in
  let x = T.form_at s in let y = T.form_at b in
  let gx = ground_at s.own_ground in let gy = area_in c in
  let wx = T.weigh s.number s.own_ground in let wy = count_in b.number c in
  let lx = lacks s.own_ground in let ly = no_area c in
  served_def k; grids_same k;
  T.form_area_def s g; form_sum_def b g; T.own_size_def s; own_extent_def b; all_have_ground_def x s.own_ground; all_have_def y c;
  let (each @ total) (p : place) :
      {u : unit | x p = y p && (x p = 15 || (gx p.r = gy p.r && wx p.r = wy p.r && lx p.r = ly p.r))} =
    codes_same k p; inside_same c (T.region b) k.v s.own_ground p; weighs_same k p.r in
  let (by_ground @ total) (p : place) : {u : unit | x p = y p && (x p = 15 || gx p.r = gy p.r)} = each p in
  let (by_count @ total) (p : place) : {u : unit | x p = y p && (x p = 15 || wx p.r = wy p.r)} = each p in
  let (by_lack @ total) (p : place) : {u : unit | x p = y p && (x p = 15 || lx p.r = ly p.r)} = each p in
  area_same x y gx gy 15 by_ground; area_same x y wx wy g by_count; area_same x y lx ly 15 by_lack

(* And those over the grid of the land cover. *)
let (covers_are @ total) (k : case) (g : int) :
    {u : unit | T.cover_area k.s g = cover_sum k.b g && T.size k.s = extent k.b
      && all_have_ground (T.relief_at k.s) k.s.ground = all_have (T.relief_at k.b) k.b.a.corner} =
  let s = k.s in let b = k.b in let c = b.a.corner in
  let x = T.relief_at s in let y = T.relief_at b in
  let gx = ground_at s.ground in let gy = area_in c in
  let wx = T.weigh s.number s.ground in let wy = count_in b.number c in
  let lx = lacks s.ground in let ly = no_area c in
  served_def k; grids_same k;
  T.cover_area_def s g; cover_sum_def b g; T.size_def s; extent_def b; all_have_ground_def x s.ground; all_have_def y c;
  let (each @ total) (p : place) :
      {u : unit | x p = y p && (x p = 15 || (gx p.r = gy p.r && wx p.r = wy p.r && lx p.r = ly p.r))} =
    codes_same k p; inside_same c (T.region b) k.w s.ground p; weighs_same k p.r in
  let (by_ground @ total) (p : place) : {u : unit | x p = y p && (x p = 15 || gx p.r = gy p.r)} = each p in
  let (by_count @ total) (p : place) : {u : unit | x p = y p && (x p = 15 || wx p.r = wy p.r)} = each p in
  let (by_lack @ total) (p : place) : {u : unit | x p = y p && (x p = 15 || lx p.r = ly p.r)} = each p in
  area_same x y gx gy 15 by_ground; area_same x y wx wy g by_count; area_same x y lx ly 15 by_lack

let (side_sum_is @ total) (k : case) (d : Terrain_spec.side) (t : Terrain_spec.tie) (g : int) :
    {u : unit | T.side_area k.s d t g = side_sum k.b d t g} =
  let s = k.s in let b = k.b in let c = b.a.corner in
  let x = T.side_at s d t in let y = T.side_at b d t in
  let wx = T.weigh s.number s.ground in let wy = count_in b.number c in
  served_def k; grids_same k; T.side_area_def s d t g; side_sum_def b d t g;
  let (each @ total) (p : place) : {u : unit | x p = y p && (x p = 15 || wx p.r = wy p.r)} =
    sides_same k d t p; inside_same c (T.region b) k.w s.ground p; weighs_same k p.r in
  area_same x y wx wy g each

let rec (kinds_are @ total) (k : case) (kind : int) (g : int) :
    {u : unit | T.kind_total k.s kind g = kind_sum k.b kind g} =
  T.kind_total_def k.s kind g; kind_sum_def k.b kind g;
  if g <= 0 then () else begin kinds_are k kind (g - 1); forms_are k (g - 1) end
[@@decreases let g : int = g in if 0 < g then g else 0]

let (terrain_same @ total) (k : case) (c : Terrain_spec.centres) (f : Terrain_labels.figures) :
    {u : unit | T.terrain_right c k.s f = terrain_is c k.b f} =
  T.terrain_right_def c k.s f; terrain_is_def c k.b f; forms_are k 15;
  kinds_are k 0 15; kinds_are k 1 15; kinds_are k 2 15; kinds_are k 3 15; kinds_are k 4 15

let (side_same @ total) (k : case) (rule : Terrain_spec.rule) (d : Terrain_spec.side) (centres : Terrain_spec.points)
    (list : int iarray) (label : int) (sure : bool) (f : Terrain_labels.figures) :
    {u : unit | T.side_right rule k.s d centres list label sure f = side_is rule k.b d centres list label sure f} =
  let t = rule.tie in
  T.side_right_def rule k.s d centres list label sure f; side_is_def rule k.b d centres list label sure f; covers_are k 15;
  side_sum_is k d t 1; side_sum_is k d t 2; side_sum_is k d t 3; side_sum_is k d t 4; side_sum_is k d t 5; side_sum_is k d t 6;
  side_sum_is k d t 7; side_sum_is k d t 8; side_sum_is k d t 9; side_sum_is k d t 11; side_sum_is k d t 12; side_sum_is k d t 13

(* What is accepted and reached uses no area, and what is grounded, small and seen is the same. *)
let (all_same @ total) (k : case) (c : Terrain_spec.centres) :
    {u : unit | let s = k.s in let b = k.b in T.accepted c s = T.accepted c b && T.numbers s = T.numbers b
      && T.in_order s = T.in_order b && T.one_grid s = T.one_grid b && T.whole_files s = T.whole_files b
      && T.reached s = T.reached b && T.grounded s = all_grounded b && T.small s = few b && T.seen s = met b} =
  let s = k.s in let b = k.b in
  served_def k; grids_same k;
  T.accepted_def c s; T.accepted_def c b; T.numbers_def s; T.numbers_def b; T.in_order_def s; T.in_order_def b;
  T.one_grid_def s; T.one_grid_def b; T.whole_files_def s; T.whole_files_def b; T.reached_def s; T.reached_def b;
  let x = T.unreached s in let y = T.unreached b in
  let (cover @ total) (p : place) : {u : unit | x p = y p} = codes_same k p in
  let own_x = T.own_unreached s in let own_y = T.own_unreached b in
  let (own @ total) (p : place) : {u : unit | own_x p = own_y p} = codes_same k p in
  some_same x y cover; some_same own_x own_y own;
  T.grounded_def s; all_grounded_def b; T.small_def s; few_def b; T.seen_def s; met_def b; forms_are k 15; covers_are k 15

(* {1 The contract with the arrays} *)

let[@def] refusal_of (r : T.refusal) : refusal = match r with Large -> Large | Unseen -> Unseen | r -> Not r

(* What is a reason with the arrays is one without them, and none is that a row has no area. *)
let (refusal_carried @ total) (k : case) (rule : Terrain_spec.rule) (c : Terrain_spec.centres)
    (r : {r : T.refusal | T.right rule c k.s (T.Refused r)}) : {u : unit | refusal_right rule c k.b (refusal_of r)} =
  let s = k.s in let b = k.b in let o = T.region b in
  refusal_of_def r; refusal_right_def rule c b (refusal_of r); of_areas_def r; T.right_def rule c s (T.Refused r);
  T.right_def rule c b (T.Refused r); all_same k c; grids_same k; served_def k;
  match r with
  | Ground v -> T.bare_def (T.grid s) (T.region s) s.ground v;
    if Outline_answer.right (T.grid s) (T.region s) (Outline v) then never_bare b.a.corner o k.w s.ground v else ()
  | Own_ground v -> T.bare_def (T.own_grid s) (T.region s) s.own_ground v;
    if Outline_answer.right (T.own_grid s) (T.region s) (Outline v) then never_bare (T.own_corner b) o k.v s.own_ground v else ()
  | Unreached p -> codes_same k p
  | Own_unreached p -> codes_same k p
  | _ -> ()

(* The two arrays with an input: each has the area of every row of the smallest window on its grid, and can have more. *)
let (paired @ total) (i : input) (w : window) (v : window) (g : {g : ground | ready i.a.corner (T.region (bare i)) w g})
    (own : {g : ground | ready (T.own_corner (bare i)) (T.region (bare i)) v g}) :
    {k : case | k.s === with_grounds i g own && k.b === bare i} =
  let k : pair = { s = with_grounds i g own; b = bare i; w; v } in
  bare_def i; with_grounds_def i g own; with_grounds_def i (nothing ()) (nothing ()); served_def k; k

(* Figures are right with the arrays exactly when they are right without them. *)
let (same_figures @ total) (rule : Terrain_spec.rule) (c : Terrain_spec.centres) (i : input) (w : window) (v : window)
    (g : {g : ground | ready i.a.corner (T.region (bare i)) w g})
    (own : {g : ground | ready (T.own_corner (bare i)) (T.region (bare i)) v g}) (x : T.figures) :
    {u : unit | T.right rule c (with_grounds i g own) (T.Figures x) = is_answer rule c i (Figures x)} =
  let k = paired i w v g own in
  T.right_def rule c k.s (T.Figures x); is_answer_def rule c i (Figures x); all_same k c; terrain_same k c x.terrain;
  side_same k rule Plains c.of_plains c.with_plains x.terrain.label x.terrain.safe x.plains;
  side_same k rule Slopes c.of_slopes c.with_slopes x.terrain.label x.terrain.safe x.slopes

(* {1 The program} *)

(* The reasons for which an outline has no array. *)
let[@def] of_outline (r : refusal) =
  match r with Not (Outline _) -> true | Not (Own_outline _) -> true | No_area _ -> true | No_own_area _ -> true | _ -> false

(* The arrays for both grids, or why there are none. *)
type areas = Both of window * ground * window * ground | None_for of refusal

let find_both (rule : Terrain_spec.rule) (c : Terrain_spec.centres) (s : {s : T.source | T.numbers s}) :
    {a : areas | match a with
      | Both (w, g, v, own) -> ready s.a.corner (T.region s) w g && ready (T.own_corner s) (T.region s) v own
      | None_for r -> refusal_right rule c s r && of_outline r} =
  let o = T.region s in
  ghost_ (T.numbers_def s; T.grid_def s; T.own_grid_def s);
  let none (r : {r : refusal | refusal_right rule c s r && (match r with Not (T.Outline _) -> true | Not (T.Own_outline _) -> true
      | No_area _ -> true | No_own_area _ -> true | _ -> false)}) :
      {a : areas | match a with Both _ -> false | None_for r -> refusal_right rule c s r && of_outline r} =
    ghost_ (of_outline_def r); None_for r in
  match find s.a.corner o with
  | Outside a ->
    ghost_ (T.shows_def (T.grid s) o a; T.right_def rule c s (T.Refused (T.Outline a)); of_areas_def (T.Outline a);
      refusal_right_def rule c s (Not (T.Outline a)));
    none (Not (T.Outline a))
  | Bare (w, l) -> ghost_ (refusal_right_def rule c s (No_area (w, l))); none (No_area (w, l))
  | Found (w, g) ->
    match find (T.own_corner s) o with
    | Outside a ->
      ghost_ (T.shows_def (T.own_grid s) o a; T.right_def rule c s (T.Refused (T.Own_outline a)); of_areas_def (T.Own_outline a);
        refusal_right_def rule c s (Not (T.Own_outline a)));
      none (Not (T.Own_outline a))
    | Bare (v, l) -> ghost_ (refusal_right_def rule c s (No_own_area (v, l))); none (No_own_area (v, l))
    | Found (v, own) -> Both (w, g, v, own)

let labels (rule : Terrain_spec.rule) (c : Terrain_spec.centres) (i : input) : {a : answer | is_answer rule c i a} =
  let b = bare i in
  let refuse (r : {r : refusal | refusal_right rule c b r}) : {a : answer | is_answer rule c i a} =
    let a : answer = Refused r in ghost_ (is_answer_def rule c i a); a in
  if not (T.numbers b) then begin
    ghost_ (T.right_def rule c b (T.Refused T.Numbers); of_areas_def T.Numbers; refusal_right_def rule c b (Not T.Numbers));
    refuse (Not T.Numbers)
  end else match find_both rule c b with
    | None_for r -> refuse r
    | Both (w, g, v, own) ->
      let s = with_grounds i g own in
      let a = Terrain_join.labels rule c s in
      ghost_ (
        bare_def i; with_grounds_def i (nothing ()) (nothing ());
        match a with
        | Refused r -> refusal_carried (paired i w v g own) rule c r
        | Figures x -> same_figures rule c i w v g own x);
      match a with Refused r -> refuse (refusal_of r) | Figures x -> Figures x
