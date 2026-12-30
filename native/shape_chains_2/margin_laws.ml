(* Two laws of the answers of section 5: the margin that is given out, and what other values in the maps do. A reviewer of this folder wrote and proved them. At the end they are said of the values that the
   program gives. The places in an answer, behind its 0, are: 0 to 2 and 3 to 5 the largest value, the pixels and those with a value of each map, 6 the area,
   7 the margin, 8 and 9 the centre, 10 and 11 the millimetres in a degree. *)
open Bigint
open Land_spec
open Body_spec
open Answer_plain

let (places @ total) (n : {n : t | 0Z <= n && n <= 11Z}) (a : t option list) : {u : unit | value_at n a === (if n <= 0Z then (match a with [] -> None | v :: _ -> v) else match a with [] -> None | _ :: r -> value_at (n - 1Z) r)} =
  value_at_def n a; behind_def n a; match a with [] -> () | _ :: r -> value_at_def (n - 1Z) r
let (eleven @ total) (n : {n : t | 0Z <= n && n <= 11Z}) (a : t option) (b : t option) (c : t option) (d : t option) (e : t option) (f : t option) (g : t option) (h : t option) (i : t option) (j : t option) (k : t option) (l : t option) :
    {u : unit | value_at n (a :: b :: c :: d :: e :: f :: g :: h :: i :: j :: k :: l :: []) === (if n = 0Z then a else if n = 1Z then b else if n = 2Z then c else if n = 3Z then d else if n = 4Z then e else if n = 5Z then f else if n = 6Z then g else if n = 7Z then h
      else if n = 8Z then i else if n = 9Z then j else if n = 10Z then k else l)} =
  let l1 = l :: [] in let l2 = k :: l1 in let l3 = j :: l2 in let l4 = i :: l3 in let l5 = h :: l4 in let l6 = g :: l5 in let l7 = f :: l6 in let l8 = e :: l7 in let l9 = d :: l8 in let l10 = c :: l9 in let l11 = b :: l10 in let l12 = a :: l11 in
  places n l12; if 1Z <= n then places (n - 1Z) l11; if 2Z <= n then places (n - 2Z) l10; if 3Z <= n then places (n - 3Z) l9; if 4Z <= n then places (n - 4Z) l8; if 5Z <= n then places (n - 5Z) l7; if 6Z <= n then places (n - 6Z) l6;
  if 7Z <= n then places (n - 7Z) l5; if 8Z <= n then places (n - 8Z) l4; if 9Z <= n then places (n - 9Z) l3; if 10Z <= n then places (n - 10Z) l2; (if 11Z <= n then places (n - 11Z) l1 else ())

(* The margin that is given out is `grow` when the exact area is below `small`, and else 0, for each body that has scales. *)
let (margin_is_grow_below_small @ total) (p : {p : pond | match scales_of p.land_ with None -> false | Some _ -> true}) :
    {u : unit | let a = body_answer p in let f = field p.land_ in match value_at 7Z a, value_at 10Z a, value_at 11Z a with
      | Some g, Some kx, Some ky -> g = (if kx * ky * f.In_shapes.Cell_spec.n < p.small_ * (100_000_000_000_000_000_000_000_000_000_000Z * f.In_shapes.Cell_spec.d) then p.grow else 0Z) | _ -> false} =
  body_answer_def p; match scales_of p.land_ with
  | None -> ()
  | Some k ->
    let f = field p.land_ in Body_laws.field_right p.land_; let w = whole_cm2 k.kx k.ky f in whole_cm2_def k.kx k.ky f; Body_laws.size_told (k.kx * k.ky * f.In_shapes.Cell_spec.n) (100_000_000_000_000_000_000_000_000_000_000Z * f.In_shapes.Cell_spec.d) p.small_;
    let b = asked_body p k w in asked_body_def p k w; In_shapes.Map_spec.margin_def b; let o = shape_land p.land_ in let r = In_shapes.Map_spec.map_found b o p.order in let s = In_shapes.Map_spec.map_found b o p.catchment in
    let last = [ Some (In_shapes.Cell_spec.in_cm2 k.kx k.ky f); Some (In_shapes.Map_spec.margin b); Some k.east; Some k.north; Some k.kx; Some k.ky ] in found_out_def s last; found_out_def r (found_out s last);
    let at (n : {n : t | 0Z <= n && n <= 11Z}) : {u : unit | value_at n (found_out r (found_out s last)) === (if n = 7Z then Some (In_shapes.Map_spec.margin b) else if n = 10Z then Some k.kx else if n = 11Z then Some k.ky else value_at n (found_out r (found_out s last)))} =
      eleven n r.In_shapes.Map_spec.best (Some r.In_shapes.Map_spec.taken) (Some r.In_shapes.Map_spec.known) s.In_shapes.Map_spec.best (Some s.In_shapes.Map_spec.taken) (Some s.In_shapes.Map_spec.known) (Some (In_shapes.Cell_spec.in_cm2 k.kx k.ky f))
        (Some (In_shapes.Map_spec.margin b)) (Some k.east) (Some k.north) (Some k.kx) (Some k.ky) in at 7Z; at 10Z; at 11Z

(* [k] more in each known value of a map. *)
let[@def] more (k : t) (v : t option) : t option = match v with None -> None | Some v -> Some (v + k)
let[@def] rec row_more (k : t) (l : t option list) : t option list = match l with [] -> [] | v :: r -> more k v :: row_more k r
let[@def] rec rows_more (k : t) (l : t option list list) : t option list list = match l with [] -> [] | v :: r -> row_more k v :: rows_more k r
let[@def] map_more (k : t) (m : In_shapes.Map_spec.map) : In_shapes.Map_spec.map =
  { In_shapes.Map_spec.x0 = m.In_shapes.Map_spec.x0; y0 = m.In_shapes.Map_spec.y0; dx = m.In_shapes.Map_spec.dx; dy = m.In_shapes.Map_spec.dy; rows = rows_more k m.In_shapes.Map_spec.rows }
let[@def] found_more (k : t) (f : In_shapes.Map_spec.found) : In_shapes.Map_spec.found = { In_shapes.Map_spec.best = more k f.In_shapes.Map_spec.best; taken = f.In_shapes.Map_spec.taken; known = f.In_shapes.Map_spec.known }
let[@def] with_more (k : t) (j : t) (p : pond) : pond = { grow = p.grow; small_ = p.small_; touched = p.touched; land_ = p.land_; order = map_more k p.order; catchment = map_more j p.catchment }
let rec (row_is @ total) (k : t) (b : In_shapes.Map_spec.body) (o : In_shapes.Shape_spec.outline) (m : In_shapes.Map_spec.map) (r : t) (c : t) (l : t option list) (f : In_shapes.Map_spec.found) :
    {u : unit | In_shapes.Map_spec.row_found b o (map_more k m) r c (row_more k l) (found_more k f) === found_more k (In_shapes.Map_spec.row_found b o m r c l f)} =
  let n = map_more k m in map_more_def k m; row_more_def k l; In_shapes.Map_spec.row_found_def b o m r c l f; In_shapes.Map_spec.row_found_def b o n r c (row_more k l) (found_more k f); In_shapes.Map_spec.takes_def b o m r c; In_shapes.Map_spec.takes_def b o n r c;
  match l with
  | [] -> ()
  | v :: s ->
    row_is k b o m r (c + 1Z) s f; let g = In_shapes.Map_spec.row_found b o m r (c + 1Z) s f in let t = In_shapes.Map_spec.takes b o m r c in In_shapes.Map_spec.with_pixel_def t v g; In_shapes.Map_spec.with_pixel_def t (more k v) (found_more k g);
    let h = g.In_shapes.Map_spec.best in In_shapes.Map_spec.largest_of_def v h; In_shapes.Map_spec.largest_of_def (more k v) (more k h); more_def k v; more_def k h; more_def k (In_shapes.Map_spec.largest_of v h); found_more_def k g; found_more_def k (In_shapes.Map_spec.with_pixel t v g)
let rec (rows_are @ total) (k : t) (b : In_shapes.Map_spec.body) (o : In_shapes.Shape_spec.outline) (m : In_shapes.Map_spec.map) (r : t) (l : t option list list) :
    {u : unit | In_shapes.Map_spec.rows_found b o (map_more k m) r (rows_more k l) === found_more k (In_shapes.Map_spec.rows_found b o m r l)} =
  rows_more_def k l; In_shapes.Map_spec.rows_found_def b o m r l; In_shapes.Map_spec.rows_found_def b o (map_more k m) r (rows_more k l); found_more_def k (In_shapes.Map_spec.rows_found b o m r l); more_def k None;
  match l with [] -> () | v :: s -> rows_are k b o m (r + 1Z) s; row_is k b o m r 0Z v (In_shapes.Map_spec.rows_found b o m (r + 1Z) s)
let (map_is_more @ total) (k : t) (b : In_shapes.Map_spec.body) (o : In_shapes.Shape_spec.outline) (m : In_shapes.Map_spec.map) : {u : unit | In_shapes.Map_spec.map_found b o (map_more k m) === found_more k (In_shapes.Map_spec.map_found b o m)} =
  In_shapes.Map_spec.map_found_def b o m; In_shapes.Map_spec.map_found_def b o (map_more k m); map_more_def k m; rows_are k b o m 0Z m.In_shapes.Map_spec.rows
(* With [k] more in each known order and [j] more in each known catchment the largest values are [k] and [j] more, or missing as before, and nothing else in the answer changes. So no value stands for "missing",
   and none is too large or too small to count. *)
let (values_only_move @ total) (k : t) (j : t) (p : pond) :
    {u : unit | match body_answer p with
      | best :: a :: b :: best' :: l -> body_answer (with_more k j p) === more k best :: a :: b :: more j best' :: l
      | _ -> body_answer (with_more k j p) === []} =
  let q = with_more k j p in with_more_def k j p; body_answer_def p; body_answer_def q;
  match scales_of p.land_ with
  | None -> ()
  | Some s ->
    let f = field p.land_ in let w = whole_cm2 s.kx s.ky f in let b = asked_body p s w in asked_body_def p s w; asked_body_def q s w; let o = shape_land p.land_ in map_is_more k b o p.order; map_is_more j b o p.catchment;
    let x = In_shapes.Map_spec.map_found b o p.order in let y = In_shapes.Map_spec.map_found b o p.catchment in found_more_def k x; found_more_def j y;
    let last = [ Some (In_shapes.Cell_spec.in_cm2 s.kx s.ky f); Some (In_shapes.Map_spec.margin b); Some s.east; Some s.north; Some s.kx; Some s.ky ] in
    found_out_def y last; found_out_def x (found_out y last); found_out_def (found_more j y) last; found_out_def (found_more k x) (found_out (found_more j y) last)

(* {1 The same of what is given for a question} *)

let (body_reply @ total) (p : pond) :
    {u : unit | let r = Question_spec.reply (Asked_form.asked (Asked_form.Body p)) in if body_refusal p = 0Z then r === Some 0Z :: body_answer p && not (scales_of p.land_ === None) else r === [ Some (body_refusal p) ]} =
  let q = Asked_form.Body p in Asked_form.is_said_def q; Reading.question_back q; Question_spec.reply_def (Asked_form.asked q); Question_spec.answered_def q; Question_spec.answer_def q; Question_spec.refusal_def q; Cell_spec.refuse_def (body_refusal p); body_refusal_def p
let (margin_said @ total) (p : pond) :
    {u : unit | match Question_spec.reply (Asked_form.asked (Asked_form.Body p)) with
      | Some z :: a -> z <> 0Z || (let f = field p.land_ in match value_at 7Z a, value_at 10Z a, value_at 11Z a with
        | Some g, Some kx, Some ky -> g = (if kx * ky * f.In_shapes.Cell_spec.n < p.small_ * (100_000_000_000_000_000_000_000_000_000_000Z * f.In_shapes.Cell_spec.d) then p.grow else 0Z) | _ -> false) | _ -> false} =
  body_reply p; body_refusal_def p; if body_refusal p = 0Z then margin_is_grow_below_small p else ()
let (moved_said @ total) (k : t) (j : t) (p : pond) :
    {u : unit | match Question_spec.reply (Asked_form.asked (Asked_form.Body p)), Question_spec.reply (Asked_form.asked (Asked_form.Body (with_more k j p))) with
      | Some x :: a, Some y :: b -> x <> 0Z || y <> 0Z || (match a with best :: n :: v :: best' :: l -> b === more k best :: n :: v :: more j best' :: l | _ -> false) | _ -> false} =
  body_reply p; body_reply (with_more k j p); body_refusal_def p; body_refusal_def (with_more k j p);
  if body_refusal p = 0Z && body_refusal (with_more k j p) = 0Z then begin values_only_move k j p; body_answer_def p; (match scales_of p.land_ with None -> () | Some s ->
    let w = whole_cm2 s.kx s.ky (field p.land_) in let b = asked_body p s w in let o = shape_land p.land_ in let y = In_shapes.Map_spec.map_found b o p.catchment in
    let last = [ Some (In_shapes.Cell_spec.in_cm2 s.kx s.ky (field p.land_)); Some (In_shapes.Map_spec.margin b); Some s.east; Some s.north; Some s.kx; Some s.ky ] in
    found_out_def y last; found_out_def (In_shapes.Map_spec.map_found b o p.order) (found_out y last)) end else ()
