(* Section 2 for many points without looking at each edge for each point. The edges are put on shelves, each for a range of y: an edge is on a shelf when it
   can count for a point of the range. A shelf has lists of edges, one list for each part. *)
open Bigint
open Land_spec
open Half_planes
open Squares
open Gap_spec
open Meaning_laws

(* {1 The edges of each part} *)

type pieces = edge list list
let[@def] rec shed_pieces (o : shed) (more : pieces) : pieces = match o with [] -> more | p :: rest -> part_edges p :: shed_pieces rest more
let[@def] rec land_pieces (l : shed list) : pieces = match l with [] -> [] | o :: rest -> shed_pieces o (land_pieces rest)
let[@def] rec on_pieces (l : pieces) (x : t) (y : t) : bool = match l with [] -> false | p :: rest -> on_one p x y || on_pieces rest x y
let[@def] rec in_pieces (l : pieces) (x : t) (y : t) : bool = match l with [] -> false | p :: rest -> odd_crossed p x y || in_pieces rest x y
let[@def] rec missed (s : t) (l : pieces) (w : spot) : bool = match l with [] -> true | p :: rest -> misses_all s p w && missed s rest w

let rec (joined_odd @ total) (a : edge list) (b : edge list) (x : t) (y : t) :
    {o : unit | odd_crossed (joined a b) x y === differ (odd_crossed a x y) (odd_crossed b x y) && on_one (joined a b) x y === (on_one a x y || on_one b x y)} =
  joined_def a b; odd_crossed_def a x y; odd_crossed_def (joined a b) x y; on_one_def a x y; on_one_def (joined a b) x y; match a with [] -> () | _ :: rest -> joined_odd rest b x y
let rec (part_is @ total) (p : part) (x : t) (y : t) : {o : unit | odd_crossed (part_edges p) x y === in_part p x y && on_one (part_edges p) x y === on_part p x y} =
  part_edges_def p; in_part_def p x y; on_part_def p x y; odd_crossed_def [] x y; on_one_def [] x y; match p with [] -> () | r :: rest -> joined_odd (ring_edges r) (part_edges rest) x y; part_is rest x y
let rec (shed_is @ total) (s : t) (o : shed) (more : pieces) (x : t) (y : t) (w : spot) :
    {u : unit | let l = shed_pieces o more in in_pieces l x y === (in_shed o x y || in_pieces more x y) && on_pieces l x y === (on_shed o x y || on_pieces more x y)
      && missed s l w === (misses_all s (shed_edges o) w && missed s more w)} =
  let l = shed_pieces o more in shed_pieces_def o more; in_shed_def o x y; on_shed_def o x y; in_pieces_def l x y; on_pieces_def l x y; missed_def s l w; shed_edges_def o; misses_all_def s [] w;
  match o with [] -> () | p :: rest -> part_is p x y; joined_misses s (part_edges p) (shed_edges rest) w; shed_is s rest more x y w
let rec (land_is @ total) (s : t) (l : shed list) (x : t) (y : t) (w : spot) :
    {u : unit | let k = land_pieces l in on_land l x y === (on_pieces k x y || in_pieces k x y) && missed s k w === misses_all s (land_edges l) w} =
  let k = land_pieces l in land_pieces_def l; on_land_def l x y; in_pieces_def k x y; on_pieces_def k x y; missed_def s k w; land_edges_def l; misses_all_def s [] w;
  match l with [] -> () | o :: rest -> shed_is s o (land_pieces rest) x y w; joined_misses s (shed_edges o) (land_edges rest) w; land_is s rest x y w

(* {1 Edges that cannot count for a range of y} *)

(* Both ends are more than [s] outside of [low] to [high]. *)
let[@def] far (s : t) (a : t) (b : t) (low : t) (high : t) : bool = (high + s < a && high + s < b) || (a < low - s && b < low - s)
let[@def] rec edges_of (s : t) (l : edge list) (low : t) (high : t) : edge list = match l with [] -> [] | e :: rest -> if far s e.a.y e.b.y low high then edges_of s rest low high else e :: edges_of s rest low high
(* A part without edges has no point, and is left out. *)
let[@def] rec shelf (s : t) (l : pieces) (low : t) (high : t) : pieces =
  match l with [] -> [] | p :: rest -> (match edges_of s p low high with [] -> shelf s rest low high | e -> e :: shelf s rest low high)

type square_of = {w : spot | 0Z < w.n}
let[@def transparent] has (s : t) (w : spot) (p : corner) : bool = in_square s w (whole p)
let (far_away @ total) (s : up_0) (e : edge) (low : t) (high : t) (p : {p : corner | low <= p.y && p.y <= high && far s e.a.y e.b.y low high}) (w : {w : square_of | has s w p}) :
    {o : unit | misses s e w && not (crosses e p.x p.y) && not (on_edge e p.x p.y)} =
  far_def s e.a.y e.b.y low high; crosses_def e p.x p.y; on_edge_def e p.x p.y; in_square_def s w (whole p); misses_def s e w; north_def e; south_def s e; holds_def (north e) w; holds_def (south s e) w;
  least_def e.a.y e.b.y; most_def e.a.y e.b.y;
  Point_laws.product w.n (p.y - s - most e.a.y e.b.y); Point_laws.product w.n (least e.a.y e.b.y - s - p.y);
  let _ : {o : unit | w.n * (p.y - s - most e.a.y e.b.y) = w.n * p.y - s * w.n - most e.a.y e.b.y * w.n && w.n * (least e.a.y e.b.y - s - p.y) = (least e.a.y e.b.y - s) * w.n - w.n * p.y} = () in ()
let rec (edges_same @ total) (s : up_0) (l : edge list) (low : t) (high : t) (p : {p : corner | low <= p.y && p.y <= high}) (w : {w : square_of | has s w p}) :
    {o : unit | let k = edges_of s l low high in odd_crossed k p.x p.y === odd_crossed l p.x p.y && on_one k p.x p.y === on_one l p.x p.y && misses_all s k w === misses_all s l w} =
  let k = edges_of s l low high in edges_of_def s l low high; odd_crossed_def l p.x p.y; on_one_def l p.x p.y; misses_all_def s l w; odd_crossed_def k p.x p.y; on_one_def k p.x p.y; misses_all_def s k w;
  match l with [] -> () | e :: rest -> edges_same s rest low high p w; if far s e.a.y e.b.y low high then far_away s e low high p w else ()
let rec (shelf_same @ total) (s : up_0) (l : pieces) (low : t) (high : t) (p : {p : corner | low <= p.y && p.y <= high}) (w : {w : square_of | has s w p}) :
    {o : unit | let k = shelf s l low high in in_pieces k p.x p.y === in_pieces l p.x p.y && on_pieces k p.x p.y === on_pieces l p.x p.y && missed s k w === missed s l w} =
  let k = shelf s l low high in shelf_def s l low high; in_pieces_def l p.x p.y; on_pieces_def l p.x p.y; missed_def s l w; in_pieces_def k p.x p.y; on_pieces_def k p.x p.y; missed_def s k w;
  odd_crossed_def [] p.x p.y; on_one_def [] p.x p.y; misses_all_def s [] w;
  match l with [] -> () | e :: rest -> shelf_same s rest low high p w; edges_same s e low high p w

(* {1 The shelves}  Points up to [middle] are on the first side, and all others on the second. *)

type rack = Shelf of pieces | Halves of t * rack * rack [@@inductive]
let[@def] rec made (s : t) (l : pieces) (low : t) (high : t) (k : rack) : bool @ ghost = ghost_ (
  match k with
  | Shelf p -> p === shelf s l low high
  | Halves (m, a, b) -> low <= m && m <= high && made s (shelf s l low high) low m a && made s (shelf s l low high) m high b)
let[@def] rec find (k : rack) (y : t) : pieces = match k with Shelf p -> p | Halves (m, a, b) -> if y <= m then find a y else find b y
let rec (find_same @ total) (s : up_0) (l : pieces) (low : t) (high : t) (k : {k : rack | made s l low high k}) (p : {p : corner | low <= p.y && p.y <= high}) (w : {w : square_of | has s w p}) :
    {o : unit | let f = find k p.y in in_pieces f p.x p.y === in_pieces l p.x p.y && on_pieces f p.x p.y === on_pieces l p.x p.y && missed s f w === missed s l w} =
  made_def s l low high k; find_def k p.y; shelf_same s l low high p w;
  match k with Shelf _ -> () | Halves (m, a, b) -> let l2 = shelf s l low high in if p.y <= m then find_same s l2 low m a p w else find_same s l2 m high b p w

let rec (size @ total) (l : edge list) (so_far : t) : t = match l with [] -> so_far | _ :: rest -> size rest (so_far + 1Z)
let rec (all_sizes @ total) (l : pieces) (so_far : t) : t = match l with [] -> so_far | p :: rest -> all_sizes rest (size p so_far)
(* A shelf with more than 16 edges is halved, up to [rounds] times, unless the halves together have more than 5 edges for each 4. *)
let rec (put_up @ total) (s : t) (l : pieces) (low : t) (high : {h : t | low <= h}) (rounds : t) : {k : rack | made s l low high k} =
  let p = shelf s l low high in let n = all_sizes p 0Z in let m = (low + high) / 2Z in
  let stop (u : unit) : {k : rack | made s l low high k} = let k = Shelf p in ghost_ (made_def s l low high k); k in
  if rounds <= 0Z || n <= 16Z then stop () else if 5Z * n < 4Z * (all_sizes (shelf s p low m) 0Z + all_sizes (shelf s p m high) 0Z) then stop ()
  else begin
    let a = put_up s p low m (rounds - 1Z) in let b = put_up s p m high (rounds - 1Z) in let k = Halves (m, a, b) in ghost_ (made_def s l low high k); k
  end
[@@decreases if 0Z < rounds then rounds else 0Z]

(* {1 One point} *)

(* The edges that are not far from the point in x or in y, in front of [more]. *)
let[@def] beside (s : t) (e : edge) (p : corner) : bool = not (far s e.a.x e.b.x p.x p.x) && not (far s e.a.y e.b.y p.y p.y)
let[@def] rec close (s : t) (l : edge list) (p : corner) (more : edge list) : edge list = match l with [] -> more | e :: rest -> if beside s e p then e :: close s rest p more else close s rest p more
let[@def] rec all_close (s : t) (l : pieces) (p : corner) : edge list = match l with [] -> [] | e :: rest -> close s e p (all_close s rest p)
let (turned @ total) (s : up_0) (e : edge) (p : {p : corner | far s e.a.x e.b.x p.x p.x}) (w : {w : square_of | has s w p}) : {o : unit | misses s e w} =
  far_def s e.a.x e.b.x p.x p.x; in_square_def s w (whole p); misses_def s e w; east_def e; west_def s e; holds_def (east e) w; holds_def (west s e) w; least_def e.a.x e.b.x; most_def e.a.x e.b.x;
  Point_laws.product w.n (p.x - s - most e.a.x e.b.x); Point_laws.product w.n (least e.a.x e.b.x - s - p.x);
  let _ : {o : unit | w.n * (p.x - s - most e.a.x e.b.x) = w.n * p.x - s * w.n - most e.a.x e.b.x * w.n && w.n * (least e.a.x e.b.x - s - p.x) = (least e.a.x e.b.x - s) * w.n - w.n * p.x} = () in ()
let rec (close_same @ total) (s : up_0) (l : edge list) (p : corner) (more : edge list) (w : {w : square_of | has s w p}) : {o : unit | misses_all s (close s l p more) w === (misses_all s l w && misses_all s more w)} =
  close_def s l p more; misses_all_def s l w;
  match l with [] -> () | e :: rest ->
    close_same s rest p more w; beside_def s e p;
    if beside s e p then misses_all_def s (e :: close s rest p more) w else if far s e.a.x e.b.x p.x p.x then turned s e p w else far_away s e p.y p.y p w
let rec (all_close_same @ total) (s : up_0) (l : pieces) (p : corner) (w : {w : square_of | has s w p}) : {o : unit | misses_all s (all_close s l p) w === missed s l w} =
  all_close_def s l p; missed_def s l w; misses_all_def s [] w; match l with [] -> () | e :: rest -> all_close_same s rest p w; close_same s e p (all_close s rest p) w

(* The square of [free_square] is found with all edges, and here with those on the shelf: the corners can differ, but when there is one of the first kind
   there is one of the second. *)
let (point_kind @ total) (t : up_0) (l : shed list) (low : t) (high : t) (k : {k : rack | made (2Z * t) (land_pieces l) low high k}) (p : {p : corner | low <= p.y && p.y <= high}) : {r : t | r = kind_of t l p} =
  let s = 2Z * t in let f = find k p.y in
  ghost_ (kind_of_def t l p; let w = { a = p.x; b = p.y; n = 1Z } in in_square_def s w (whole p); find_same s (land_pieces l) low high k p w; land_is s l p.x p.y w);
  if on_pieces f p.x p.y || in_pieces f p.x p.y then 1Z
  else begin
    let e = all_close s f p in let r = search s (around s p) e in
    ghost_ (free_square_def t l p; found s (around s p) e; found s (around s p) (land_edges l);
      let same (w : {w : square_of | has s w p}) : {o : unit | misses_all s e w === misses_all s (land_edges l) w} =
        all_close_same s f p w; find_same s (land_pieces l) low high k p w; land_is s l p.x p.y w in
      match r, free_square t l p with
      | Some w, None -> around_is s p w; same w; none_found s (around s p) (land_edges l) w
      | None, Some w -> around_is s p w; same w; none_found s (around s p) e w
      | _ -> ());
    match r with Some _ -> 0Z | None -> 2Z
  end
