(* Two outlines that touch have a point in common, and it is given: (x_ / n_, y_ / n_) belongs to both. A cell between the same two sides, cut at a height, has areas
   that add up, and each is between two rectangles. *)
open Bigint
open Shape_spec
open Point_laws
open Parity_laws
open Sort_laws

(* The point lies on an edge of the list, or is in the outline: what "belongs" means for a point with fractions. *)
let[@def] rec on_one_at (w : height_spot) (l : edge list) : bool = match l with [] -> false | e :: rest -> on_edge (times w.n_ e) w.x_ w.y_ || on_one_at w rest
let[@def] belongs_at (o : outline) (w : height_spot) : bool = Plain.by_odd (outline_times w.n_ o) w.x_ w.y_ || on_one_at w (all_edges o)

let (whole @ total) (x : t) (y : t) : {w : height_spot | w.x_ = x && w.y_ = y && w.n_ = 1Z} = { x_ = x; y_ = y; n_ = 1Z }
let (whole_edge @ total) (e : edge) (x : t) (y : t) : {u : unit | on_edge (times 1Z e) x y === on_edge e x y} =
  times_def 1Z e; let _ : {u : unit | times 1Z e === e} = () in ()
let rec (whole_edges @ total) (l : edge list) (x : t) (y : t) : {u : unit | on_one_at (whole x y) l === on_one l x y} =
  let w = whole x y in on_one_at_def w l; on_one_def l x y; match l with [] -> () | e :: rest -> whole_edge e x y; whole_edges rest x y
let (whole_point @ total) (o : outline) (x : t) (y : t) : {u : unit | belongs_at o (whole x y) === belongs o x y} =
  let w = whole x y in belongs_at_def o w; belongs_def o x y; whole_edges (all_edges o) x y;
  Plain_laws.there_told Odd (outline_times 1Z o) x y; Plain.is_there_def Odd (outline_times 1Z o) x y; is_filled_def Odd (outline_times 1Z o) x y; In_laws.outline_in w o; Parity_laws.outline_whole 1Z o x y

(* A point k / n of the way along an edge is on it when all is taken n times. *)
let (on_scaled @ total) (e : edge) (k : t) (n : {n : t | on_way k n}) : {u : unit | on_edge (times n e) (x_at e k n) (y_at e k n)} =
  times_def n e; let g = times n e in
  let _ : {u : unit | n * x_at e k n = x_at g k n && n * y_at e k n = y_at g k n} = () in Touch_laws.on_edge_by g (x_at e k n) (y_at e k n) k n

type crossing_ = { one_ : edge; two_ : edge }
let rec (which_of @ total) (e : edge) (l : {l : edge list | meets_one e l}) : {f : edge | share_point e f && has_edge l f} =
  ghost_ (meets_one_def e l); match l with [] -> e | f :: rest -> ghost_ (has_edge_def l f); if share_point e f then f else begin let g = which_of e rest in ghost_ (has_edge_def l g); g end
let rec (which_two @ total) (k : edge list) (l : {l : edge list | edges_meet k l}) : {c : crossing_ | share_point c.one_ c.two_ && has_edge k c.one_ && has_edge l c.two_} =
  ghost_ (edges_meet_def k l); match k with [] -> let e = { a = { x = 0Z; y = 0Z }; b = { x = 0Z; y = 0Z } } in { one_ = e; two_ = e }
  | e :: rest -> if meets_one e l then begin let f = which_of e l in ghost_ (has_edge_def k e); { one_ = e; two_ = f } end else begin let c = which_two rest l in ghost_ (has_edge_def k c.one_); c end
let rec (is_on_one @ total) (w : height_spot) (l : edge list) (e : {e : edge | has_edge l e && on_edge (times w.n_ e) w.x_ w.y_}) : {u : unit | on_one_at w l} =
  has_edge_def l e; on_one_at_def w l; match l with [] -> () | f :: rest -> if on_edge (times w.n_ f) w.x_ w.y_ then () else begin times_def w.n_ e; times_def w.n_ f; is_on_one w rest e end
let rec (corner_of @ total) (k : edge list) (o : {o : outline | corner_in k o}) : {e : edge | has_edge k e && belongs o e.a.x e.a.y} =
  ghost_ (corner_in_def k o); match k with [] -> { a = { x = 0Z; y = 0Z }; b = { x = 0Z; y = 0Z } }
  | e :: rest -> if belongs o e.a.x e.a.y then begin ghost_ (has_edge_def k e); e end else begin let f = corner_of rest o in ghost_ (has_edge_def k f); f end
let (corner_there @ total) (o : outline) (e : {e : edge | has_edge (all_edges o) e}) : {u : unit | belongs_at o (whole e.a.x e.a.y)} =
  let w = whole e.a.x e.a.y in on_scaled e 0Z 1Z; is_on_one w (all_edges o) e; belongs_at_def o w

let (point_in_common @ total) (o : outline) (p : {p : outline | touches o p}) : {w : height_spot | 0Z < w.n_ && belongs_at o w && belongs_at p w} =
  ghost_ (touches_def o p);
  if edges_meet (all_edges o) (all_edges p) then begin
    let c = which_two (all_edges o) (all_edges p) in let m = Touch_laws.shared_point c.one_ c.two_ in ghost_ (is_meeting_def c.one_ c.two_ m);
    let w = { x_ = x_at c.one_ m.on_g m.over; y_ = y_at c.one_ m.on_g m.over; n_ = m.over } in
    ghost_ (on_scaled c.one_ m.on_g m.over; on_scaled c.two_ m.on_e m.over; is_on_one w (all_edges o) c.one_; is_on_one w (all_edges p) c.two_; belongs_at_def o w; belongs_at_def p w); w end
  else if corner_in (all_edges o) p then begin let e = corner_of (all_edges o) p in ghost_ (corner_there o e; whole_point p e.a.x e.a.y); whole e.a.x e.a.y end
  else begin let e = corner_of (all_edges p) o in ghost_ (corner_there p e; whole_point o e.a.x e.a.y); whole e.a.x e.a.y end
