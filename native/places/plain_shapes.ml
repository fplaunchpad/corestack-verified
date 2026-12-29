(* The two statements about points, outlines, shares and regions say the same. *)
open Form_spec
open Shapes_plain
module S = Shape_spec
module O = Outline_spec

let (big_told @ total) (v : int) : {u : unit | big v = S.big v && S.big v = Bigint.of_int v} = big_def v; S.big_def v

(* {1 In} *)

(* The two directions of a side give opposite numbers. *)
let (opposite_ways @ total) (px : Bigint.t) (py : Bigint.t) (ax : Bigint.t) (ay : Bigint.t) (bx : Bigint.t) (by_ : Bigint.t) :
    {u : unit | let m = Bigint.sub in let t = Bigint.mul in m (t (m px ax) (m by_ ay)) (t (m py ay) (m bx ax)) = Bigint.neg (m (t (m px bx) (m ay by_)) (t (m py by_) (m ax bx)))} = ()
let (counts_told @ total) (p : corner) (a : corner) (b : corner) : {u : unit | counts p a b = O.crosses (S.point a) (S.point b) (S.big p.x) (S.big p.y)} =
  counts_def p a b; big_told p.x; big_told p.y; big_told a.x; big_told a.y; big_told b.x; big_told b.y; S.point_def a; S.point_def b;
  let m = S.point a in let n = S.point b in let x = S.big p.x in let y = S.big p.y in
  O.crosses_def m n x y; O.east_of_def m n x y; O.east_of_def n m x y; opposite_ways (big p.x) (big p.y) (big a.x) (big a.y) (big b.x) (big b.y)
let (one_more @ total) (n : Bigint.t) : {u : unit | odd (Bigint.add n 1Z) = not (odd n) && odd (Bigint.add n 0Z) = odd n && not (odd 0Z)} = odd_def (Bigint.add n 1Z); odd_def (Bigint.add n 0Z); odd_def n; odd_def 0Z
let rec (path_told @ total) (p : corner) (first : corner) (a : corner) (l : corner list) :
    {u : unit | odd (how_many p (a :: l) (turned l first)) = (O.odd_path (S.point a) (S.points l) (S.big p.x) (S.big p.y) <> O.crosses (O.last (S.point a) (S.points l)) (S.point first) (S.big p.x) (S.big p.y))} =
  turned_def l first; how_many_def p (a :: l) (turned l first); S.points_def l; O.odd_path_def (S.point a) (S.points l) (S.big p.x) (S.big p.y); O.last_def (S.point a) (S.points l);
  match l with
  | [] -> counts_told p a first; how_many_def p [] []; one_more 0Z
  | b :: later -> counts_told p a b; path_told p first b later; one_more (how_many p l (turned later first)); O.differ_def (O.crosses (S.point a) (S.point b) (S.big p.x) (S.big p.y)) (O.odd_path (S.point b) (S.points later) (S.big p.x) (S.big p.y))
let (ring_told @ total) (p : corner) (r : corner list) : {u : unit | odd (how_many p r (ends r)) = O.in_ring (S.points r) (S.big p.x) (S.big p.y)} =
  ends_def r; S.points_def r; O.in_ring_def (S.points r) (S.big p.x) (S.big p.y); how_many_def p [] []; one_more 0Z; match r with [] -> () | a :: later -> path_told p a a later
let rec (part_told @ total) (p : corner) (l : corner list list) : {u : unit | odd (rings_with p l) = O.in_part (S.point_rings l) (S.big p.x) (S.big p.y)} =
  rings_with_def p l; S.point_rings_def l; O.in_part_def (S.point_rings l) (S.big p.x) (S.big p.y); one_more 0Z; match l with [] -> () | r :: later -> part_told p later; ring_told p r; one_more (rings_with p later)
let rec (parts_told @ total) (p : corner) (o : outline) : {u : unit | is_in p o = O.in_region (S.region o) (S.big p.x) (S.big p.y)} =
  is_in_def p o; S.region_def o; O.in_region_def (S.region o) (S.big p.x) (S.big p.y); match o with [] -> () | l :: later -> part_told p l; parts_told p later
let (in_told @ total) (p : corner) (o : outline) : {u : unit | is_in p o = S.inside p o} = S.inside_def p o; parts_told p o

(* {1 Touch}  The list of sides and the list of edges are the same corners, two by two. *)

let[@def] rec same_sides (l : side list) (m : S.edge list) : bool @ ghost = ghost_ (
  match l with [] -> (match m with [] -> true | _ -> false) | s :: l -> (match m with [] -> false | e :: m -> s.a === e.S.from && s.b === e.S.upto && same_sides l m))
let rec (path_sides @ total) (first : corner) (a : corner) (l : corner list) (r : side list) (t : {t : S.edge list | same_sides r t}) : {u : unit | same_sides (between (a :: l) (turned l first) r) (S.edges_on first a l t)} =
  turned_def l first; between_def (a :: l) (turned l first) r; S.edges_on_def first a l t; same_sides_def (between (a :: l) (turned l first) r) (S.edges_on first a l t);
  match l with [] -> between_def [] [] r | b :: later -> path_sides first b later r t
let rec (rings_sides @ total) (l : corner list list) (r : side list) (t : {t : S.edge list | same_sides r t}) : {u : unit | same_sides (ring_sides l r) (S.part_edges l t)} =
  ring_sides_def l r; S.part_edges_def l t;
  match l with [] -> () | c :: later ->
    rings_sides later r t; ends_def c; let r = ring_sides later r in let t = S.part_edges later t in S.ring_edges_def c t; between_def c (ends c) r; (match c with [] -> () | a :: more -> path_sides a a more r t)
let rec (sides_told @ total) (o : outline) : {u : unit | same_sides (sides o) (S.edges o [])} =
  sides_def o; S.edges_def o []; same_sides_def [] []; match o with [] -> () | l :: later -> sides_told later; rings_sides l (sides later) (S.edges later [])
let (corner_told @ total) (p : corner) : {u : unit | big p.x = S.big p.x && big p.y = S.big p.y} = big_told p.x; big_told p.y
let (on_told @ total) (p : corner) (s : side) (e : {e : S.edge | s.a === e.S.from && s.b === e.S.upto}) : {u : unit | lies_on p s = S.on_edge p e} =
  lies_on_def p s; S.on_edge_def p e; corner_told p; corner_told s.a; corner_told s.b
let (common_told @ total) (s : side) (e : {e : S.edge | s.a === e.S.from && s.b === e.S.upto}) (t : side) (f : {f : S.edge | t.a === f.S.from && t.b === f.S.upto}) : {u : unit | common s t = S.meet e f} =
  common_def s t; S.meet_def e f; S.cross_def e f; on_told t.a s e; on_told t.b s e; on_told s.a t f; on_told s.b t f; corner_told s.a; corner_told s.b; corner_told t.a; corner_told t.b
let rec (some_common_told @ total) (s : side) (e : {e : S.edge | s.a === e.S.from && s.b === e.S.upto}) (l : side list) (m : {m : S.edge list | same_sides l m}) : {u : unit | some_common s l = S.meets_some e m} =
  same_sides_def l m; some_common_def s l; S.meets_some_def e m; match l with [] -> () | t :: later -> (match m with [] -> () | f :: more -> common_told s e t f; some_common_told s e later more)
let rec (pairs_told @ total) (l : side list) (m : {m : S.edge list | same_sides l m}) (k : side list) (n : {n : S.edge list | same_sides k n}) : {u : unit | some_pair l k = S.some_meet m n} =
  same_sides_def l m; some_pair_def l k; S.some_meet_def m n; match l with [] -> () | s :: later -> (match m with [] -> () | e :: more -> some_common_told s e k n; pairs_told later more k n)
let rec (corners_told @ total) (l : side list) (m : {m : S.edge list | same_sides l m}) (o : outline) : {u : unit | some_corner_in l o = S.some_inside m o} =
  same_sides_def l m; some_corner_in_def l o; S.some_inside_def m o; match l with [] -> () | s :: later -> (match m with [] -> () | _ :: more -> in_told s.a o; corners_told later more o)
let (touching_told @ total) (o : outline) (r : outline) : {u : unit | touching o r = S.touch o r} =
  touching_def o r; S.touch_def o r; sides_told o; sides_told r; let l = sides o in let m = S.edges o [] in let k = sides r in let n = S.edges r [] in pairs_told l m k n; corners_told l m r; corners_told k n o
let rec (with_told @ total) (p : corner) (l : side list) (m : {m : S.edge list | same_sides l m}) : {u : unit | some_side_with p l = S.on_some p m} =
  same_sides_def l m; some_side_with_def p l; S.on_some_def p m; match l with [] -> () | s :: later -> (match m with [] -> () | e :: more -> on_told p s e; with_told p later more)
let (point_touching_told @ total) (p : corner) (o : outline) : {u : unit | point_touching p o = S.point_touches p o} =
  point_touching_def p o; S.point_touches_def p o; in_told p o; sides_told o; with_told p (sides o) (S.edges o [])

(* {1 Areas and shares} *)

let rec (ring_at_told @ total) (l : corner list) : {u : unit | ring_at l === S.area_ring l} = ring_at_def l; S.area_ring_def l; match l with [] -> () | p :: later -> at_def p; S.area_corner_def p; corner_told p; ring_at_told later
let rec (rings_at_told @ total) (l : corner list list) : {u : unit | rings_at l === S.area_part l} = rings_at_def l; S.area_part_def l; match l with [] -> () | r :: later -> ring_at_told r; rings_at_told later
let rec (parts_at_told @ total) (l : outline) : {u : unit | parts_at l === S.area_shape l} = parts_at_def l; S.area_shape_def l; match l with [] -> () | r :: later -> rings_at_told r; parts_at_told later
let[@def] good (f : Area_spec.fraction) : bool = Bigint.( < ) 0Z f.Area_spec.d && Bigint.( <= ) 0Z f.Area_spec.n
let (size_told @ total) (o : outline) : {u : unit | size_of o === S.area o && good (S.area o)} =
  size_of_def o; S.area_def o; parts_at_told o; hundredth_def (); S.units_def (); let f = Area_spec.area Area_spec.Degrees (hundredth ()) (parts_at o) in sound_def f; S.fit_def f; S.nothing_def (); good_def (S.area o)
let (both_told @ total) (o : outline) (r : outline) : {u : unit | both o r === S.shared o r && good (S.shared o r)} =
  both_def o r; S.shared_def o r; parts_at_told o; parts_at_told r; hundredth_def (); S.units_def (); let f = Area_spec.shared Area_spec.Degrees (hundredth ()) (parts_at o) (parts_at r) in sound_def f; S.fit_def f; S.nothing_def (); good_def (S.shared o r)
let (is_some_told @ total) (f : Area_spec.fraction) : {u : unit | is_some f = S.positive f} = is_some_def f; S.positive_def f
let (is_more_told @ total) (f : Area_spec.fraction) (g : Area_spec.fraction) : {u : unit | is_more f g = S.larger f g} = is_more_def f g; S.larger_def f g
let (nearest_one @ total) (a : Bigint.t) (b : {b : Bigint.t | Bigint.( < ) 0Z b}) (v : Bigint.t) : {u : unit | is_nearest a b v = (v = S.nearest a b)} =
  is_nearest_def a b v; S.nearest_def a b; let n = Bigint.add (Bigint.mul 2Z a) b in let q = Bigint.div n (Bigint.mul 2Z b) in
  let _ : {u : unit | Bigint.( <= ) (Bigint.mul (Bigint.mul 2Z b) q) n && Bigint.( < ) n (Bigint.add (Bigint.mul (Bigint.mul 2Z b) q) (Bigint.mul 2Z b))} = () in
  let products (i : Bigint.t) (j : {j : Bigint.t | Bigint.( <= ) (Bigint.add i 1Z) j}) : {u : unit | Bigint.( <= ) (Bigint.add (Bigint.mul b i) b) (Bigint.mul b j)} = () in
  if Bigint.( < ) v q then products v q else if Bigint.( < ) q v then products q v else ()
let (share_told @ total) (c : cell) (f : {f : Area_spec.fraction | good f}) (g : {f : Area_spec.fraction | good f}) : {u : unit | is_share c f g = (c === S.share f g)} =
  is_share_def c f g; S.share_def f g; good_def f; good_def g; let n = Bigint.mul in
  let _ : {u : unit | (Bigint.( < ) 0Z (n f.Area_spec.d g.Area_spec.n)) = not (Bigint.equal g.Area_spec.n 0Z) && n 1_000_000Z (n f.Area_spec.n g.Area_spec.d) = n (n 1_000_000Z f.Area_spec.n) g.Area_spec.d} = () in
  match c with S.M -> () | S.N v -> if Bigint.equal g.Area_spec.n 0Z then () else nearest_one (n 1_000_000Z (n f.Area_spec.n g.Area_spec.d)) (n f.Area_spec.d g.Area_spec.n) v
