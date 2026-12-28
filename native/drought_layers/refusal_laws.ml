(* The reason that [refusal] of question_spec.ml gives is the first that holds in the words of plain.ml, and it gives none when none holds. *)
open Bigint
open Figure_spec
open Geometry_spec
open Map_spec
open Question_spec
open Plain
open Read_laws

(* {1 Corners} *)

let (far_is @ total) (v : t) : {u : unit | position v === not (far_off v)} = position_def v; far_off_def v
let rec (corners_far @ total) (r : ring) : {u : unit | corners_right r === not (far_corner r)} =
  corners_right_def r; far_corner_def r; match r with [] -> () | c :: rest -> far_is c.Area_spec.x; far_is c.Area_spec.y; corners_far rest
let rec (rings_far @ total) (p : part) : {u : unit | rings_right p === not (far_ring p)} = rings_right_def p; far_ring_def p; match p with [] -> () | r :: rest -> corners_far r; rings_far rest
let rec (parts_far @ total) (o : outline) : {u : unit | parts_right o === not (far_part o)} = parts_right_def o; far_part_def o; match o with [] -> () | p :: rest -> rings_far p; parts_far rest
let rec (outlines_far @ total) (l : outline list) : {u : unit | outlines_right l === not (far_outline l)} = outlines_right_def l; far_outline_def l; match l with [] -> () | o :: rest -> parts_far o; outlines_far rest
let rec (counted @ total) (l : t list) (p : t) (n : t) : {u : unit | how_many (outlines_from l p n) = (if n < 1Z then 0Z else n)} =
  let r = outlines_from l p n in outlines_from_def l p n; how_many_def r; if n < 1Z then () else counted l (parts_end l (p + 1Z) (number_at l p)) (n - 1Z)
[@@decreases if n < 0Z then 0Z else n]
let (grid_is @ total) (g : grid) : {u : unit | side_right g === not (odd_grid g.side g.x0 g.y0)} = side_right_def g; odd_grid_def g.side g.x0 g.y0; far_is g.x0; far_is g.y0

(* {1 The part of the grid for the mask}  [shape_box] of area_spec.ml goes through the corners from the last to the first. *)

let[@def] boxed (r : ring) (b : Area_spec.box) : bool =
  match r, b with
  | [], Area_spec.Nothing -> true
  | c :: rest, Area_spec.Box (w, e, s, n) -> w = west_most c.Area_spec.x rest && e = east_most c.Area_spec.x rest && s = south_most c.Area_spec.y rest && n = north_most c.Area_spec.y rest
  | _ -> false
let rec (west_least @ total) (v : t) (w : t) (r : ring) : {u : unit | west_most (if w < v then w else v) r = (let m = west_most w r in if m < v then m else v)
    && south_most (if w < v then w else v) r = (let m = south_most w r in if m < v then m else v)
    && east_most (if v < w then w else v) r = (let m = east_most w r in if v < m then m else v) && north_most (if v < w then w else v) r = (let m = north_most w r in if v < m then m else v)} =
  let a = if w < v then w else v in let b = if v < w then w else v in
  west_most_def w r; west_most_def a r; south_most_def w r; south_most_def a r; east_most_def w r; east_most_def b r; north_most_def w r; north_most_def b r;
  match r with
  | [] -> ()
  | c :: rest ->
    let x = c.Area_spec.x in let y = c.Area_spec.y in
    west_least v (if x < w then x else w) rest; west_least v (if w < x then x else w) rest; west_least v (if y < w then y else w) rest; west_least v (if w < y then y else w) rest;
    west_least a x rest; west_least b x rest; west_least a y rest; west_least b y rest; west_least w x rest; west_least w y rest
let (with_corner_is @ total) (c : corner) (r : ring) (b : {b : Area_spec.box | boxed r b}) : {u : unit | boxed (c :: r) (Area_spec.with_corner c b)} =
  let d = Area_spec.with_corner c b in
  boxed_def r b; boxed_def (c :: r) d; Area_spec.with_corner_def c b;
  let x = c.Area_spec.x in let y = c.Area_spec.y in
  west_most_def x r; east_most_def x r; south_most_def y r; north_most_def y r;
  match r, b with
  | f :: rest, Area_spec.Box (w, e, s, n) ->
    let fx = f.Area_spec.x in let fy = f.Area_spec.y in
    Area_spec.least_def x w; Area_spec.most_def x e; Area_spec.least_def y s; Area_spec.most_def y n; west_least x fx rest; west_least y fy rest
  | _ -> ()
let rec (ring_box_is @ total) (r : ring) (more : ring) (b : {b : Area_spec.box | boxed more b}) : {u : unit | boxed (joined r more) (Area_spec.ring_box r b)} =
  joined_def r more; Area_spec.ring_box_def r b; match r with [] -> () | c :: rest -> ring_box_is rest more b; with_corner_is c (joined rest more) (Area_spec.ring_box rest b)
let rec (joins @ total) (a : ring) (b : ring) (c : ring) : {u : unit | joined a (joined b c) === joined (joined a b) c} =
  joined_def a (joined b c); joined_def a b; joined_def (joined a b) c; match a with [] -> () | _ :: rest -> joins rest b c
let rec (part_box_is @ total) (p : part) (more : ring) (b : {b : Area_spec.box | boxed more b}) : {u : unit | boxed (joined (part_corners p) more) (Area_spec.part_box p b)} =
  part_corners_def p; Area_spec.part_box_def p b; joined_def [] more;
  match p with [] -> () | r :: rest -> part_box_is rest more b; ring_box_is r (joined (part_corners rest) more) (Area_spec.part_box rest b); joins r (part_corners rest) more
let rec (shape_box_is @ total) (o : outline) : {u : unit | boxed (all_corners o) (Area_spec.shape_box o Area_spec.Nothing)} =
  all_corners_def o; Area_spec.shape_box_def o Area_spec.Nothing; boxed_def [] Area_spec.Nothing;
  match o with [] -> () | p :: rest -> shape_box_is rest; part_box_is p (all_corners rest) (Area_spec.shape_box rest Area_spec.Nothing)

let rec (no_corner_in @ total) (p : part) : {u : unit | cornerless p === (match part_corners p with [] -> true | _ -> false)} =
  cornerless_def p; part_corners_def p; match p with [] -> () | r :: rest -> no_corner_in rest; joined_def r (part_corners rest)
let rec (no_corner @ total) (o : outline) : {u : unit | empty o === (match all_corners o with [] -> true | _ -> false)} =
  empty_def o; all_corners_def o; match o with [] -> () | p :: rest -> no_corner rest; no_corner_in p; joined_def (part_corners p) (all_corners rest)

let (up_is @ total) (a : t) (s : {s : t | 1Z <= s}) : {u : unit | up a s = (a + s - 1Z) / s} =
  up_def a s; let q = (0Z - a) / s in let p = (a + s - 1Z) / s in
  let _ : {u : unit | q * s <= 0Z - a && 0Z - a < q * s + s && p * s <= a + s - 1Z && a + s - 1Z < p * s + s} = () in
  let _ : {u : unit | (p + q) * s = p * s + q * s} = () in
  let _ : {u : unit | 0Z - s < (p + q) * s && (p + q) * s < s} = () in
  if p + q <= -1Z then (let _ : {u : unit | (p + q) * s <= -1Z * s} = () in ()) else if 1Z <= p + q then (let _ : {u : unit | 1Z * s <= (p + q) * s} = () in ()) else ()
(* The numbers 0 to 3 of the answer for the mask, from the corners. *)
let (extent_is @ total) (l : t list) (o : outline) (c : corner) (r : {r : ring | all_corners o === c :: r && 1Z <= number_at l 1Z}) :
    {u : unit | let e = extent (number_at l 2Z) (number_at l 3Z) (number_at l 1Z) (number_at l 4Z) o in
      e.row = first_row l c r && e.col = first_column l c r && e.rows = next_row l c r - first_row l c r && e.cols = next_column l c r - first_column l c r} =
  let x0 = number_at l 2Z in let y0 = number_at l 3Z in let side = number_at l 1Z in let reach = number_at l 4Z in
  extent_def x0 y0 side reach o; shape_box_is o; boxed_def (c :: r) (Area_spec.shape_box o Area_spec.Nothing); first_row_def l c r; first_column_def l c r; next_row_def l c r; next_column_def l c r;
  match Area_spec.shape_box o Area_spec.Nothing with
  | Area_spec.Nothing -> ()
  | Area_spec.Box (_, b, s, _) -> up_is (y0 - s + reach) side; up_is (b + reach - x0) side

(* {1 Members and tiles} *)

let rec (odd_groups @ total) (last : t) (l : member list) : {u : unit | groups_right last l === not (odd_group last l)} = groups_right_def last l; odd_group_def last l; match l with [] -> () | _ :: rest -> odd_groups last rest
let rec (odd_weights @ total) (l : member list) : {u : unit | weights_right l === not (odd_weight l)} = weights_right_def l; odd_weight_def l; match l with [] -> () | _ :: rest -> odd_weights rest
let rec (odd_values @ total) (l : member list) : {u : unit | values_right l === not (some_odd_value l)} =
  values_right_def l; some_odd_value_def l; match l with [] -> () | m :: rest -> value_right_def m.first; value_right_def m.second; odd_value_def m.first; odd_value_def m.second; odd_values rest
let rec (members_are @ total) (l : t list) (w : t) (p : t) (n : t) : {u : unit | members (members_from l w p n) = (if n < 1Z then 0Z else n)} =
  let r = members_from l w p n in members_from_def l w p n; members_def r; if n < 1Z then () else members_are l w (p + w) (n - 1Z)
[@@decreases if n < 0Z then 0Z else n]
let rec (odd_bits @ total) (l : t list) : {u : unit | bits l === not (odd_bit l)} = bits_def l; odd_bit_def l; match l with [] -> () | _ :: rest -> odd_bits rest
let (wide_is @ total) (v : t) : {u : unit | small v === not (is_wide v) && far v === not (is_huge v)} = small_def v; is_wide_def v; far_def v; is_huge_def v
let rec (wides @ total) (l : t list) : {u : unit | all_small l === not (some_wide l)} = all_small_def l; some_wide_def l; match l with [] -> () | v :: rest -> wide_is v; wides rest
let rec (odd_tiles @ total) (size : t) (l : tile list) : {u : unit | tiles_right size l === not (odd_tile size l)} =
  tiles_right_def size l; odd_tile_def size l; match l with [] -> () | k :: rest -> wide_is k.h; wide_is k.v; wide_is k.made; wides k.values; odd_tiles size rest

(* {1 The first reason} *)

let (refused_told @ total) (l : t list) (q : {q : question | stands l q}) : {u : unit | let why = refusal q in if why = 0Z then is_accepted l else is_refused l why} =
  let why = refusal q in let kind = number_at l 0Z in let first = 10Z * kind in
  stands_def l q; refusal_def q; is_accepted_def l; is_refused_def l why; last_reason_def kind;
  wrong_def l first; wrong_def l (first + 1Z); wrong_def l (first + 2Z); wrong_def l (first + 3Z); wrong_def l (first + 4Z);
  let last = last_reason kind in let before = why - 1Z in
  none_holds_def l first last; none_holds_def l (first + 1Z) last; none_holds_def l (first + 2Z) last; none_holds_def l (first + 3Z) last; none_holds_def l (first + 4Z) last; none_holds_def l (first + 5Z) last;
  none_holds_def l first before; none_holds_def l (first + 1Z) before; none_holds_def l (first + 2Z) before; none_holds_def l (first + 3Z) before; none_holds_def l (first + 4Z) before; none_holds_def l (first + 5Z) before;
  match q with
  | Areas o -> outlines_far o; counted l 2Z (number_at l 1Z)
  | Pixels (_, g, o) -> grid_is g; outlines_far o; counted l 8Z (number_at l 7Z)
  | Figures (_, _, _, groups, m) -> members_are l (width_of l) 6Z (number_at l 5Z); odd_groups groups m; odd_weights m; odd_values m
  | Stored _ -> ()
  | Mask (g, _, o) -> grid_is g; parts_far o; no_corner o; (match all_corners o with [] -> () | c :: r -> if side_right g then begin side_right_def g; extent_is l o c r end else ())
  | Tiles (p, mask, k) -> odd_bits mask; wide_is p.gap; odd_tiles p.size k
