(* The code for points, edges and areas. Positions are compared as numbers of the machine, and as numbers without a bound only where that is not
   enough. An outline goes with a box around its corners. *)
open Form_spec
open Shape_spec
open Shape_laws

(* {1 Boxes} *)

let[@def] in_box (a : box) (b : box) : bool = b.w <= a.w && a.e <= b.e && b.s <= a.s && a.n <= b.n
let rec (corners_wider @ total) (a : box) (b : {b : box | in_box a b}) (l : {l : corner list | corners_in a l}) : {u : unit | corners_in b l} =
  corners_in_def a l; corners_in_def b l; in_box_def a b; match l with [] -> () | p :: later -> corner_in_def a p; corner_in_def b p; corners_wider a b later
let rec (rings_wider @ total) (a : box) (b : {b : box | in_box a b}) (l : {l : corner list list | rings_in a l}) : {u : unit | rings_in b l} =
  rings_in_def a l; rings_in_def b l; match l with [] -> () | r :: later -> corners_wider a b r; rings_wider a b later
let rec (corners_box @ total) (l : corner list) (b : box) : {r : box | in_box b r && corners_in r l} =
  match l with
  | [] -> ghost_ (corners_in_def b l; in_box_def b b); b
  | p :: later ->
    let c = { w = (if p.x < b.w then p.x else b.w); e = (if b.e < p.x then p.x else b.e); s = (if p.y < b.s then p.y else b.s); n = (if b.n < p.y then p.y else b.n) } in
    let r = corners_box later c in ghost_ (corners_in_def r l; corner_in_def r p; in_box_def b r; in_box_def c r); r
let rec (rings_box @ total) (l : corner list list) (b : box) : {r : box | in_box b r && rings_in r l} =
  match l with
  | [] -> ghost_ (rings_in_def b l; in_box_def b b); b
  | p :: later -> let c = corners_box p b in let r = rings_box later c in ghost_ (rings_in_def r l; corners_wider c r p; in_box_def b r; in_box_def c r; in_box_def b c); r
let rec (parts_box @ total) (l : outline) (b : box) : {r : box | in_box b r && parts_in r l} =
  match l with
  | [] -> ghost_ (parts_in_def b l; in_box_def b b); b
  | p :: later -> let c = rings_box p b in let r = parts_box later c in ghost_ (parts_in_def r l; rings_wider c r p; in_box_def b r; in_box_def c r; in_box_def b c); r
type boxed = { o : outline; box : box }
let[@def] is_boxed (b : boxed) : bool = parts_in b.box b.o
let (boxed @ total) (o : outline) : {b : boxed | is_boxed b && b.o === o} =
  let box = parts_box o { w = Bytes_spec.largest; e = Bytes_spec.lowest; s = Bytes_spec.largest; n = Bytes_spec.lowest } in let b = { o; box } in ghost_ (is_boxed_def b); b

(* {1 A point in an outline} *)

let[@inline] (crosses_of @ total) (a : corner) (b : corner) (p : corner) : {r : bool | r = Outline_spec.crosses (point a) (point b) (big p.x) (big p.y)} =
  ghost_ (counts a b p);
  if (p.y < a.y) = (p.y < b.y) then false else if p.x < a.x && p.x < b.x then true else if a.x <= p.x && b.x <= p.x then false
  else Outline_spec.crosses (point a) (point b) (big p.x) (big p.y)
let[@def] around (first : corner) (a : corner) (l : corner list) (p : corner) : bool =
  Outline_spec.odd_path (point a) (points l) (big p.x) (big p.y) <> Outline_spec.crosses (Outline_spec.last (point a) (points l)) (point first) (big p.x) (big p.y)
let rec (around_of @ total) (first : corner) (a : corner) (l : corner list) (p : corner) (odd : bool) : {r : bool | r = (odd <> around first a l p)} =
  ghost_ (around_def first a l p; points_def l; Outline_spec.odd_path_def (point a) (points l) (big p.x) (big p.y); Outline_spec.last_def (point a) (points l));
  match l with
  | [] -> odd <> crosses_of a first p
  | b :: later -> ghost_ (around_def first b later p); around_of first b later p (odd <> crosses_of a b p)
let (ring_of @ total) (r : corner list) (p : corner) (odd : bool) : {o : bool | o = (odd <> Outline_spec.in_ring (points r) (big p.x) (big p.y))} =
  ghost_ (points_def r; Outline_spec.in_ring_def (points r) (big p.x) (big p.y));
  match r with [] -> odd | a :: later -> ghost_ (around_def a a later p); around_of a a later p odd
let rec (rings_of @ total) (l : corner list list) (p : corner) (odd : bool) : {o : bool | o = (odd <> Outline_spec.in_part (point_rings l) (big p.x) (big p.y))} =
  ghost_ (point_rings_def l; Outline_spec.in_part_def (point_rings l) (big p.x) (big p.y));
  match l with [] -> odd | r :: later -> rings_of later p (ring_of r p odd)
let rec (parts_of @ total) (l : outline) (p : corner) : {o : bool | o = Outline_spec.in_region (region l) (big p.x) (big p.y)} =
  ghost_ (region_def l; Outline_spec.in_region_def (region l) (big p.x) (big p.y));
  match l with [] -> false | r :: later -> rings_of r p false || parts_of later p
let[@inline] (inside_of @ total) (p : corner) (b : {b : boxed | is_boxed b}) : {r : bool | r = inside p b.o} =
  ghost_ (is_boxed_def b; beside_def b.box p; inside_def p b.o); let q = b.box in
  if p.x < q.w || q.e <= p.x || p.y < q.s || q.n <= p.y then begin ghost_ (beside_told q b.o p); false end else parts_of b.o p

(* {1 Edges that meet} *)

(* The edge and the box have no point in common. *)
let[@inline] (is_far @ total) (b : box) (f : edge) : {r : bool | r = far b (edge_box f)} =
  ghost_ (far_def b (edge_box f); edge_box_def f; let l = least_def in let m = most_def in l f.from.x f.upto.x; m f.from.x f.upto.x; l f.from.y f.upto.y; m f.from.y f.upto.y);
  let p = f.from in let q = f.upto in (b.e < p.x && b.e < q.x) || (p.x < b.w && q.x < b.w) || (b.n < p.y && b.n < q.y) || (p.y < b.s && q.y < b.s)
let (box_of @ total) (e : edge) : {b : box | b === edge_box e} =
  ghost_ (edge_box_def e; let l = least_def in let m = most_def in l e.from.x e.upto.x; m e.from.x e.upto.x; l e.from.y e.upto.y; m e.from.y e.upto.y);
  let p = e.from in let q = e.upto in { w = (if q.x < p.x then q.x else p.x); e = (if p.x < q.x then q.x else p.x); s = (if q.y < p.y then q.y else p.y); n = (if p.y < q.y then q.y else p.y) }
let rec (meets_of @ total) (e : edge) (b : {b : box | b === edge_box e}) (l : edge list) : {r : bool | r = meets_some e l} =
  ghost_ (meets_some_def e l);
  match l with [] -> false | f :: later -> if is_far b f then begin ghost_ (far_meet e f); meets_of e b later end else meet e f || meets_of e b later
(* An edge that is far from the box of the other outline meets none of its edges. *)
let rec (far_meets @ total) (e : edge) (b : {b : box | far b (edge_box e)}) (l : {l : edge list | edges_in b l}) : {u : unit | not (meets_some e l)} =
  meets_some_def e l; edges_in_def b l;
  match l with [] -> () | f :: later ->
    far_def b (edge_box e); far_def (edge_box e) (edge_box f); edge_box_def f; corner_in_def b f.from; corner_in_def b f.upto; let l = least_def in let m = most_def in
    l f.from.x f.upto.x; m f.from.x f.upto.x; l f.from.y f.upto.y; m f.from.y f.upto.y; far_meet e f; far_meets e b later
let rec (some_meet_of @ total) (l : edge list) (b : box) (m : {m : edge list | edges_in b m}) : {r : bool | r = some_meet l m} =
  ghost_ (some_meet_def l m);
  match l with [] -> false | e :: later -> if is_far b e then begin ghost_ (far_meets e b m); some_meet_of later b m end else meets_of e (box_of e) m || some_meet_of later b m
let rec (some_inside_of @ total) (l : edge list) (o : {b : boxed | is_boxed b}) : {r : bool | r = some_inside l o.o} =
  ghost_ (some_inside_def l o.o); match l with [] -> false | e :: later -> inside_of e.from o || some_inside_of later o
let (touch_of @ total) (o : {b : boxed | is_boxed b}) (r : {b : boxed | is_boxed b}) : {t : bool | t = touch o.o r.o} =
  let a = o.box in let b = r.box in ghost_ (is_boxed_def o; is_boxed_def r; far_def a b);
  if a.e < b.w || b.e < a.w || a.n < b.s || b.n < a.s then begin ghost_ (far_touch a b o.o r.o); false end
  else begin
    ghost_ (touch_def o.o r.o; edges_in_def b []; outline_in b r.o []);
    let l = edges o.o [] in let m = edges r.o [] in some_meet_of l b m || some_inside_of l r || some_inside_of m o end
let rec (on_some_of @ total) (p : corner) (l : edge list) : {r : bool | r = on_some p l} =
  ghost_ (on_some_def p l);
  match l with
  | [] -> false
  | e :: later ->
    ghost_ (on_box p e; edge_box_def e; corner_in_def (edge_box e) p; let l = least_def in let m = most_def in l e.from.x e.upto.x; m e.from.x e.upto.x; l e.from.y e.upto.y; m e.from.y e.upto.y);
    let a = e.from in let b = e.upto in
    if (p.x < a.x && p.x < b.x) || (a.x < p.x && b.x < p.x) || (p.y < a.y && p.y < b.y) || (a.y < p.y && b.y < p.y) then on_some_of p later else on_edge p e || on_some_of p later
let rec (off_all @ total) (p : corner) (b : box) (l : {l : edge list | edges_in b l && not (corner_in b p)}) : {u : unit | not (on_some p l)} =
  on_some_def p l; edges_in_def b l;
  match l with [] -> () | e :: later ->
    on_box p e; edge_box_def e; corner_in_def (edge_box e) p; corner_in_def b p; corner_in_def b e.from; corner_in_def b e.upto; let l = least_def in let m = most_def in
    l e.from.x e.upto.x; m e.from.x e.upto.x; l e.from.y e.upto.y; m e.from.y e.upto.y; off_all p b later
let (point_touches_of @ total) (p : corner) (o : {b : boxed | is_boxed b}) : {r : bool | r = point_touches p o.o} =
  let b = o.box in ghost_ (point_touches_def p o.o; is_boxed_def o; corner_in_def b p);
  if p.x < b.w || b.e < p.x || p.y < b.s || b.n < p.y then begin ghost_ (beside_def b p; beside_told b o.o p; edges_in_def b []; outline_in b o.o []; off_all p b (edges o.o [])); false end
  else inside_of p o || on_some_of p (edges o.o [])

(* {1 Areas} *)

let (shared_of @ total) (o : {b : boxed | is_boxed b}) (r : {b : boxed | is_boxed b}) : {f : Area_spec.fraction | f === shared o.o r.o} =
  let a = o.box in let b = r.box in ghost_ (is_boxed_def o; is_boxed_def r; parted_def a b);
  if a.e <= b.w || b.e <= a.w || a.n <= b.s || b.n <= a.s then begin ghost_ (parted_told a b o.o r.o); nothing () end else shared o.o r.o
