(* A point far from the frame of an outline is not near it: used for the census in section 6, and edge by edge for the rows of a map in section 4. *)
open Bigint
open Shape_spec
open Point_laws
open Distance_laws
open Frame_laws

let[@def transparent] units (reach : t) (n : t) : t = n * reach * 1_000_000_000_000_000Z
(* The point (x / n, y / n) is within the frame made wider by the reach. *)
let[@def] in_wide (f : box) (kx : t) (ky : t) (reach : t) (n : t) (x : t) (y : t) : bool =
  let r = units reach n in n * kx * f.west - r <= kx * x && kx * x <= n * kx * f.east + r && n * ky * f.south - r <= ky * y && ky * y <= n * ky * f.north + r
(* One direction: the foot is at [at] / m, not further than r from v. *)
let (one_way @ total) (m : above_0) (v : t) (at : t) (r : up_0) (other : up_0) (a : t) (b : t) (sum : {s : unit | square (m * v - at) + other <= square (m * r) && m * least a b <= at && at <= m * most a b}) : {u : unit | least a b - r <= v && v <= most a b + r} =
  not_below m r; squares (m * v - at) (m * r); scaled m (least a b - r) v; scaled m v (most a b + r); let _ : {u : unit | m * (least a b - r) = m * least a b - m * r && m * (most a b + r) = m * most a b + m * r} = () in ()
let (near_edge @ total) (f : box) (kx : up_0) (ky : up_0) (reach : up_0) (n : above_0) (e : {e : edge | frames f e}) (x : t) (y : {y : t | is_near kx ky reach n e x y}) : {u : unit | in_wide f kx ky reach n x y} =
  let g = on_ground kx ky n e in let r = units reach n in is_near_def kx ky reach n e x y; on_ground_def kx ky n e; not_below n reach; frames_def f e; in_wide_def f kx ky reach n x y;
  let s = foot g r (kx * x) (ky * y) in let m = s.n in let u = m * (kx * x) - x_at g s.k m in let v = m * (ky * y) - y_at g s.k m in squares u u; squares v v; between g.a.x g.b.x s.k m; between g.a.y g.b.y s.k m;
  one_way m (kx * x) (x_at g s.k m) r (square v) g.a.x g.b.x (); one_way m (ky * y) (y_at g s.k m) r (square u) g.a.y g.b.y ();
  least_def g.a.x g.b.x; most_def g.a.x g.b.x; least_def g.a.y g.b.y; most_def g.a.y g.b.y; not_below n kx; not_below n ky;
  let up (k : up_0) (p : t) (q : {q : t | p <= q}) : {u : unit | k * p <= k * q} = let _ : {u : unit | k * (q - p) = k * q - k * p} = () in not_below k (q - p) in
  up (n * kx) f.west e.a.x; up (n * kx) f.west e.b.x; up (n * kx) e.a.x f.east; up (n * kx) e.b.x f.east; up (n * ky) f.south e.a.y; up (n * ky) f.south e.b.y; up (n * ky) e.a.y f.north; up (n * ky) e.b.y f.north
let rec (near_frame @ total) (f : box) (kx : up_0) (ky : up_0) (reach : up_0) (n : above_0) (l : {l : edge list | frames_all f l}) (x : t) (y : {y : t | one_near kx ky reach n l x y}) : {u : unit | in_wide f kx ky reach n x y} =
  one_near_def kx ky reach n l x y; frames_all_def f l; match l with [] -> () | e :: rest -> if is_near kx ky reach n e x y then near_edge f kx ky reach n e x y else near_frame f kx ky reach n rest x y

(* {1 Section 6} *)
open Census_spec
open Quick_meet

let (framed_wide @ total) (f : box) (kx : up_0) (ky : up_0) (reach : up_0) (x : t) (y : {y : t | f.west <= x && x <= f.east && f.south <= y && y <= f.north}) : {u : unit | in_wide f kx ky reach 1Z x y} =
  in_wide_def f kx ky reach 1Z x y; not_below kx (x - f.west); not_below kx (f.east - x); not_below ky (y - f.south); not_below ky (f.north - y);
  let _ : {u : unit | kx * (x - f.west) = kx * x - kx * f.west && kx * (f.east - x) = kx * f.east - kx * x && ky * (y - f.south) = ky * y - ky * f.south && ky * (f.north - y) = ky * f.north - ky * y} = () in ()
let (quick_near @ total) (reach : up_0) (r : {r : ready | is_ready r}) (p : {p : point | 0Z <= p.pkx && 0Z <= p.pky}) : {b : bool | b === near reach r.of_o p} =
  let o = r.of_o in ghost_ (is_ready_def r; near_def reach o p);
  match r.frame with
  | None -> ghost_ (nothing_there o p.px p.py; one_near_def p.pkx p.pky reach 1Z [] p.px p.py); false
  | Some f ->
    if in_wide f p.pkx p.pky reach 1Z p.px p.py then belongs o p.px p.py || one_near p.pkx p.pky reach 1Z r.edges p.px p.py
    else begin ghost_ (
      (if belongs o p.px p.py then begin belongs_in_frame o f p.px p.py; framed_wide f p.pkx p.pky reach p.px p.py end else ());
      if one_near p.pkx p.pky reach 1Z r.edges p.px p.py then near_frame f p.pkx p.pky reach 1Z r.edges p.px p.py else ()); false end
type ready_water = { outline_ : ready; water : water }
let[@def] rec same_waters (k : ready_water list) (l : water list) : bool @ ghost = ghost_ (match k, l with [], [] -> true | r :: k, w :: l -> is_ready r.outline_ && r.outline_.of_o === w.land_ && r.water === w && same_waters k l | _ -> false)
let rec (ready_waters @ total) (l : water list) : {r : ready_water list | same_waters r l} =
  match l with [] -> ghost_ (same_waters_def [] l); [] | w :: rest -> let r = { outline_ = make_ready w.land_; water = w } in let later = ready_waters rest in ghost_ (same_waters_def (r :: later) l); r :: later
let rec (quick_keys @ total) (reach : up_0) (size : t) (k : ready_water list) (l : {l : water list | same_waters k l} @ ghost) (p : {p : point | 0Z <= p.pkx && 0Z <= p.pky}) : {r : key option list | r === near_keys reach size l p} =
  ghost_ (same_waters_def k l; near_keys_def reach size l p);
  match k with [] -> [] | r :: later -> let rest = ghost_ (match l with [] -> [] | _ :: rest -> rest) in (if quick_near reach r.outline_ p then Some { rank = 0Z; far = gap r.water.size_ size } else None) :: quick_keys reach size later rest p
let (quick_choice @ total) (c : {c : census | 0Z <= c.reach}) (k : {k : ready_water list | same_waters k c.waters}) (p : {p : point | 0Z <= p.pkx && 0Z <= p.pky}) : {r : t | r = choice c p} =
  ghost_ (choice_def c p);
  match p.psize with
  | Some s -> (best_of 1Z (quick_keys c.reach s k (ghost_ c.waters) p)).at_
  | None -> let l = quick_keys c.reach 0Z k (ghost_ c.waters) p in (match c.noarea with Zero -> (best_of 1Z l).at_ | Only -> if candidates l = 1Z then (best_of 1Z l).at_ else 0Z)
let rec (quick_choices @ total) (c : {c : census | 0Z <= c.reach}) (k : {k : ready_water list | same_waters k c.waters}) (l : {l : point list | Question_spec.scales_right l}) : {r : t list | r === choices c l} =
  ghost_ (choices_def c l; Question_spec.scales_right_def l);
  match l with [] -> [] | p :: rest -> ghost_ (Question_spec.is_scale_def p.pkx p.pky; Question_spec.within_limits_def 1Z p.pkx 120_000_000Z; Question_spec.within_limits_def 1Z p.pky 120_000_000Z); let v = quick_choice c k p in v :: quick_choices c k rest
