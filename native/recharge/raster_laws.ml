(* Section 3: the definition is right by the second statement, which allows one answer only, and what the grid and "a point strictly within the
   square" mean. *)
open Bigint
open Fraction_spec
open Region_spec
open Raster_spec
open Real_laws
module P = Raster_plain

(* {1 A place in an outline} *)

(* The same with u and v from one end to the place, and p and q from one end to the other. *)
let (less_times @ total) (a : t) (b : t) (c : t) : {u : unit | (a - b) * c = a * c - b * c && a * (b - c) = a * b - a * c} = ()
let (minus_times @ total) (a : t) (b : t) : {u : unit | - a * b = - (a * b) && a * - b = - (a * b)} = ()
let (inward @ total) (k : t) (a : t) (b : t) : {u : unit | k * (a * b) = a * (k * b)} = ()
let (same_product @ total) (a : t) (b : {b : t | a = b}) (c : t) (d : {d : t | c = d}) : {u : unit | a * c = b * d} = ()
let (area_from @ total) (u : t) (v : t) (k : t) (p : t) (q : t) : {x : unit | k * (u * q - v * p) = - (- u * (k * q - v) - (k * p - u) * - v)} =
  less_times k (u * q) (v * p); inward k u q; inward k v p; less_times u (k * q) v; less_times (k * p) u v; minus_times u (k * q - v); minus_times (k * p - u) v;
  let _ : {x : unit | u * v = v * u && k * p * v = v * (k * p)} = () in ()
let (area @ total) (x : t) (y : t) (k : t) (ax : t) (ay : t) (bx : t) (by : t) : {u : unit | k * ((x - ax * k) * (by - ay) - (y - ay * k) * (bx - ax)) = - ((ax * k - x) * (by * k - y) - (bx * k - x) * (ay * k - y))} = 
  area_from (x - ax * k) (y - ay * k) k (bx - ax) (by - ay); less_times k bx ax; less_times k by ay; let _ : {u : unit | k * bx = bx * k && k * ax = ax * k && k * by = by * k && k * ay = ay * k} = () in
  same_product (- (x - ax * k)) (ax * k - x) (k * (by - ay) - (y - ay * k)) (by * k - y); same_product (k * (bx - ax) - (x - ax * k)) (bx * k - x) (- (y - ay * k)) (ay * k - y)
let (sign_kept @ total) (k : {k : t | 0Z < k}) (v : t) : {u : unit | (0Z < k * v) === (0Z < v) && (k * v < 0Z) === (v < 0Z)} =
  if 0Z < v then (let _ : {u : unit | 0Z < k * v} = () in ()) else if v < 0Z then (let _ : {u : unit | k * v < 0Z} = () in ()) else ()
let (passes_is @ total) (e : edge) (s : spot) : {u : unit | P.passes e.a e.b s === counts e s} =
  let k : t = s.size in P.passes_def e.a e.b s; counts_def e s; is_north_def e.a s; is_north_def e.b s; is_east_def e.a e.b s; is_east_def e.b e.a s; Share_laws.turn_back e.a e.b s; turn_def e.a e.b s;
  area s.sx s.sy k e.a.x e.a.y e.b.x e.b.y; sign_kept k (turn e.a e.b s)
let (odd_more @ total) (n : t) (b : bool) : {u : unit | P.is_odd (n + (if b then 1Z else 0Z)) === differ b (P.is_odd n)} = P.is_odd_def n; P.is_odd_def (n + (if b then 1Z else 0Z))
let rec (around_is @ total) (first : point) (from : point) (rest : path) (s : spot) :
    {u : unit | P.is_odd (P.around first from rest s) === differ (counts { a = last from rest; b = first } s) (odd_edges (path_edges from rest []) s)} =
  P.around_def first from rest s; last_def from rest; path_edges_def from rest []; odd_edges_def [] s; P.is_odd_def 0Z;
  match rest with
  | [] -> let e = { a = from; b = first } in passes_is e s; odd_more 0Z (counts e s)
  | next :: more -> let e = { a = from; b = next } in passes_is e s; around_is first next more s; odd_edges_def (e :: path_edges next more []) s; odd_more (P.around first next more s) (counts e s)
let (ring_is @ total) (p : path) (s : spot) : {u : unit | P.ring_has p s === in_ring p s} =
  P.ring_has_def p s; in_ring_def p s; ring_edges_def p []; odd_edges_def [] s;
  match p with [] -> () | first :: rest -> around_is first first rest s; odd_edges_def ({ a = last first rest; b = first } :: path_edges first rest []) s
let rec (rings_are @ total) (p : part) (s : spot) : {u : unit | P.is_odd (P.rings_with p s) === in_part p s} =
  P.rings_with_def p s; in_part_def p s; P.is_odd_def 0Z; match p with [] -> () | r :: rest -> ring_is r s; rings_are rest s; odd_more (P.rings_with rest s) (P.ring_has r s)
let rec (has_is @ total) (l : region) (s : spot) : {u : unit | P.has l s === in_region l s} = P.has_def l s; in_region_def l s; match l with [] -> () | p :: rest -> rings_are p s; has_is rest s

(* {1 The pixels} *)

let (for_is @ total) (t : take) (g : grid) (r : t) (c : t) (o : outline) : {u : unit | P.is_for t g r c o === takes t g o r c} =
  P.is_for_def t g r c o; takes_def t g o r c; P.heart_def g r c; centre_def g r c; let s : t = g.side in
  let _ : {u : unit | (g.left + c * s) + (g.left + (c + 1Z) * s) = 2Z * g.left + (2Z * c + 1Z) * s && (g.top - (r + 1Z) * s) + (g.top - r * s) = 2Z * g.top - (2Z * r + 1Z) * s} = () in
  has_is o.parts (centre g r c)
let rec (none_changes @ total) (t : take) (g : grid) (r : t) (c : t) (l : {l : outline list | P.for_none t g r c l}) (v : t) : {u : unit | value_after t g l r c v = v} =
  P.for_none_def t g r c l; value_after_def t g l r c v; match l with [] -> () | o :: rest -> for_is t g r c o; none_changes t g r c rest v
let rec (some_changes @ total) (t : take) (g : grid) (r : t) (c : t) (l : {l : outline list | not (P.for_none t g r c l)}) (v : t) (w : t) : {u : unit | value_after t g l r c v = value_after t g l r c w} =
  P.for_none_def t g r c l; value_after_def t g l r c v; value_after_def t g l r c w;
  match l with [] -> () | o :: rest -> for_is t g r c o; if takes t g o r c then () else if P.for_none t g r c rest then () else some_changes t g r c rest v w
let rec (value_told @ total) (t : take) (g : grid) (r : t) (c : t) (l : outline list) : {u : unit | P.value_right t g r c l (pixel t g l r c)} =
  let m = missing () in missing_def (); pixel_def t g l r c; P.value_right_def t g r c l (pixel t g l r c); value_after_def t g l r c m;
  match l with
  | [] -> ()
  | o :: rest ->
    for_is t g r c o; value_told t g r c rest; pixel_def t g rest r c; let v = if takes t g o r c then o.value else m in
    if P.for_none t g r c rest then none_changes t g r c rest v else some_changes t g r c rest v m
let rec (row_told @ total) (t : take) (g : {g : grid | 1Z <= g.cols}) (l : outline list) (r : {r : t | r < g.rows}) (c : {c : t | 0Z <= c && c < g.cols}) (onto : {a : t list | P.values_from t g l (r + 1Z) 0Z a}) : {u : unit | P.values_from t g l r c (row_from t g l r c onto)} =
  row_from_def t g l r c onto; P.values_from_def t g l r c (row_from t g l r c onto); value_told t g r c l; row_from_def t g l r (c + 1Z) onto; if c + 1Z = g.cols then () else row_told t g l r (c + 1Z) onto
[@@decreases if c < g.cols then g.cols - c else 0Z]
let rec (rows_told @ total) (t : take) (g : {g : grid | 1Z <= g.cols}) (l : outline list) (r : {r : t | r <= g.rows}) : {u : unit | P.values_from t g l r 0Z (rows_from t g l r)} =
  rows_from_def t g l r; if r < g.rows then begin rows_told t g l (r + 1Z); row_told t g l r 0Z (rows_from t g l (r + 1Z)) end else P.values_from_def t g l r 0Z []
[@@decreases if r < g.rows then g.rows - r else 0Z]
let (map_told @ total) (m : {m : map | map_refusal m = 0Z}) : {u : unit | P.map_right m (map_figures m)} =
  map_refusal_def m; map_figures_def m; P.map_right_def m (map_figures m); match grid_of m with Grid g -> rows_told m.take g m.outlines 0Z | _ -> ()

let rec (one_pixel @ total) (t : take) (g : grid) (r : t) (c : t) (l : outline list) (v : {v : t | P.value_right t g r c l v}) (w : {w : t | P.value_right t g r c l w}) : {u : unit | v = w} =
  P.value_right_def t g r c l v; P.value_right_def t g r c l w; match l with [] -> () | o :: rest -> if P.for_none t g r c rest && P.is_for t g r c o then () else one_pixel t g r c rest v w
let rec (one_list @ total) (t : take) (g : grid) (l : outline list) (r : t) (c : t) (a : {a : t list | P.values_from t g l r c a}) (b : {b : t list | P.values_from t g l r c b}) : {u : unit | a === b} =
  P.values_from_def t g l r c a; P.values_from_def t g l r c b;
  match a, b with v :: a, w :: b -> one_pixel t g r c l v w; if c + 1Z = g.cols then one_list t g l (r + 1Z) 0Z a b else one_list t g l r (c + 1Z) a b | _ -> ()
let (one_map @ total) (m : map) (a : {a : t list | P.map_right m a}) (b : {b : t list | P.map_right m b}) : {u : unit | a === b} =
  P.map_right_def m a; P.map_right_def m b; match grid_of m, a, b with Grid g, _ :: _ :: a, _ :: _ :: b -> one_list m.take g m.outlines 0Z 0Z a b | _ -> ()

(* {1 What the grid is}  All corners are in the box, and on each of its sides there is one. *)

type face = West | South | East | North
let[@def] on_face (f : face) (b : sides) (c : point) : bool = match f with West -> c.x = b.west | South -> c.y = b.south | East -> c.x = b.east | North -> c.y = b.north
let[@def] in_box (b : sides) (c : point) : bool = b.west <= c.x && c.x <= b.east && b.south <= c.y && c.y <= b.north
type ask = All | On of face
let[@def] corner_is (k : ask) (b : sides) (c : point) : bool = match k with All -> in_box b c | On f -> on_face f b c
(* Of [All] each corner has to be so, of a face some corner. *)
let[@def transparent] both (k : ask) (a : bool) (b : bool) : bool = match k with All -> a && b | On _ -> a || b
let[@def transparent] nothing (k : ask) : bool = match k with All -> true | On _ -> false
let[@def] rec path_is (k : ask) (b : sides) (p : path) : bool = match p with [] -> nothing k | c :: rest -> both k (corner_is k b c) (path_is k b rest)
let[@def] rec part_is (k : ask) (b : sides) (p : part) : bool = match p with [] -> nothing k | r :: rest -> both k (path_is k b r) (part_is k b rest)
let[@def] rec region_is (k : ask) (b : sides) (l : region) : bool = match l with [] -> nothing k | p :: rest -> both k (part_is k b p) (region_is k b rest)
let[@def] rec outlines_are (k : ask) (b : sides) (l : outline list) : bool = match l with [] -> nothing k | o :: rest -> both k (region_is k b o.parts) (outlines_are k b rest)

(* [b] is around [a], or there is no [a]. *)
let[@def] is_around (a : box) (b : box) : bool =
  match a, b with No_corner, _ -> true | Box a, Box b -> b.west <= a.west && b.south <= a.south && a.east <= b.east && a.north <= b.north | _ -> false
(* For a box around: a face that it shares with the smaller one. *)
let[@def] shares (f : face) (a : box) (b : sides) : bool =
  match a with No_corner -> false | Box a -> (match f with West -> a.west = b.west | South -> a.south = b.south | East -> a.east = b.east | North -> a.north = b.north)
let (corner_grows @ total) (p : point) (a : box) : {u : unit | is_around a (with_corner p a)} =
  with_corner_def p a; is_around_def a (with_corner p a); match a with No_corner -> () | Box a -> least_def p.x a.west; least_def p.y a.south; most_def p.x a.east; most_def p.y a.north
let (around_more @ total) (a : box) (b : {b : box | is_around a b}) (c : {c : box | is_around b c}) : {u : unit | is_around a c} = is_around_def a b; is_around_def b c; is_around_def a c
let (around_self @ total) (a : box) : {u : unit | is_around a a} = is_around_def a a
let rec (path_grows @ total) (p : path) (a : box) : {u : unit | is_around a (box_of_path p a)} =
  box_of_path_def p a; around_self a; match p with [] -> () | c :: rest -> path_grows rest a; corner_grows c (box_of_path rest a); around_more a (box_of_path rest a) (box_of_path p a)
let rec (part_grows @ total) (p : part) (a : box) : {u : unit | is_around a (box_of_part p a)} =
  box_of_part_def p a; around_self a; match p with [] -> () | r :: rest -> part_grows rest a; path_grows r (box_of_part rest a); around_more a (box_of_part rest a) (box_of_part p a)
let rec (region_grows @ total) (l : region) (a : box) : {u : unit | is_around a (box_of_region l a)} =
  box_of_region_def l a; around_self a; match l with [] -> () | p :: rest -> region_grows rest a; part_grows p (box_of_region rest a); around_more a (box_of_region rest a) (box_of_region l a)

(* In the box [z] around the one that has been made: with [All] each corner is in it; a face of [z] that the made box shares is shared by [a], or
   a corner is on it. *)
let[@def transparent] holds (k : ask) (a : box) (z : sides) (now : bool) : bool = match k with All -> now | On f -> now || shares f a z
let[@def transparent] asked (k : ask) (a : box) (z : sides) : bool = is_around a (Box z) && (match k with All -> true | On f -> shares f a z)
let (corner_right @ total) (k : ask) (c : point) (a : box) (z : {z : sides | asked k (with_corner c a) z}) : {u : unit | holds k a z (corner_is k z c)} =
  corner_is_def k z c; in_box_def z c; with_corner_def c a; is_around_def (with_corner c a) (Box z);
  (match a with No_corner -> () | Box a -> least_def c.x a.west; least_def c.y a.south; most_def c.x a.east; most_def c.y a.north);
  match k with All -> () | On f -> on_face_def f z c; shares_def f (with_corner c a) z; shares_def f a z
let rec (path_right_ @ total) (k : ask) (p : path) (a : box) (z : {z : sides | asked k (box_of_path p a) z}) : {u : unit | holds k a z (path_is k z p)} =
  path_is_def k z p; box_of_path_def p a;
  match p with [] -> () | c :: rest -> let b = box_of_path rest a in corner_right k c b z; corner_grows c b; around_more b (with_corner c b) (Box z); (match k with All -> path_right_ k rest a z | On f -> if shares f b z then path_right_ k rest a z else ())
let rec (part_right_ @ total) (k : ask) (p : part) (a : box) (z : {z : sides | asked k (box_of_part p a) z}) : {u : unit | holds k a z (part_is k z p)} =
  part_is_def k z p; box_of_part_def p a;
  match p with [] -> () | r :: rest -> let b = box_of_part rest a in path_right_ k r b z; path_grows r b; around_more b (box_of_path r b) (Box z); (match k with All -> part_right_ k rest a z | On f -> if shares f b z then part_right_ k rest a z else ())
let rec (region_right_ @ total) (k : ask) (l : region) (a : box) (z : {z : sides | asked k (box_of_region l a) z}) : {u : unit | holds k a z (region_is k z l)} =
  region_is_def k z l; box_of_region_def l a;
  match l with [] -> () | p :: rest -> let b = box_of_region rest a in part_right_ k p b z; part_grows p b; around_more b (box_of_part p b) (Box z); (match k with All -> region_right_ k rest a z | On f -> if shares f b z then region_right_ k rest a z else ())
let rec (outlines_right @ total) (k : ask) (l : outline list) (z : {z : sides | asked k (box_of l) z}) : {u : unit | outlines_are k z l} =
  outlines_are_def k z l; box_of_def l;
  match l with
  | [] -> (match k with All -> () | On f -> shares_def f No_corner z)
  | o :: rest -> let b = box_of rest in region_right_ k o.parts b z; region_grows o.parts b; around_more b (box_of_region o.parts b) (Box z); (match k with All -> outlines_right k rest z | On f -> if shares f b z then outlines_right k rest z else ())

(* The number of pixels along a length: the whole ones in it, or those that are needed to cover it. *)
let[@def] is_count (e : ends) (length : t) (s : t) (n : t) : bool = match e with Cut -> n * s <= length && length < (n + 1Z) * s | Whole -> (n - 1Z) * s < length && length <= n * s
let (count_is @ total) (e : ends) (length : t) (s : above) : {u : unit | is_count e length s (sides_in e length s)} =
  sides_in_def e length s; is_count_def e length s (sides_in e length s); let d : t = s in
  match e with
  | Cut -> let q = length / d in let _ : {u : unit | q * d <= length && length < q * d + d && (q + 1Z) * d = q * d + d} = () in ()
  | Whole -> let q = (length + d - 1Z) / d in let _ : {u : unit | q * d <= length + d - 1Z && length + d - 1Z < q * d + d && (q - 1Z) * d = q * d - d} = () in ()
let (one_count @ total) (e : ends) (length : t) (s : {s : t | 0Z < s}) (n : {n : t | is_count e length s n}) (m : {m : t | is_count e length s m}) : {u : unit | n = m} =
  is_count_def e length s n; is_count_def e length s m;
  let less (n : t) (m : {m : t | n < m}) : {u : unit | n * s + s <= m * s} = let _ : {u : unit | 0Z <= (m - n - 1Z) * s} = () in () in if n < m then less n m else if m < n then less m n else ()

(* The box of a map, and its grid: its north-west corner is that of the box, and it has as many rows and columns as its sides ask for. *)
let[@def] is_laid (m : map) (b : sides) (g : grid) : bool @ ghost = ghost_ (
  outlines_are All b m.outlines && outlines_are (On West) b m.outlines && outlines_are (On South) b m.outlines && outlines_are (On East) b m.outlines && outlines_are (On North) b m.outlines
  && g.left = b.west && g.top = b.north && (let s : t = g.side in s = m.pixel_side && is_count m.ends (b.north - b.south) s g.rows && is_count m.ends (b.east - b.west) s g.cols))
let (grid_is @ total) (m : map) (g : {g : grid | grid_of m === Grid g}) : {b : sides | is_laid m b g} =
  ghost_ (grid_of_def m);
  match box_of m.outlines with
  | No_corner -> { west = 0Z; south = 0Z; east = 0Z; north = 0Z }
  | Box b ->
    ghost_ (is_laid_def m b g; let l = m.outlines in let a = Box b in around_self a; shares_def West a b; shares_def South a b; shares_def East a b; shares_def North a b;
      outlines_right All l b; outlines_right (On West) l b; outlines_right (On South) l b; outlines_right (On East) l b; outlines_right (On North) l b;
      count_is m.ends (b.north - b.south) g.side; count_is m.ends (b.east - b.west) g.side); b

(* {1 Refusals} *)

let rec (path_stray @ total) (p : path) : {u : unit | P.stray_corner p === not (path_right p)} =
  P.stray_corner_def p; path_right_def p; match p with [] -> () | c :: rest -> is_place_def c; P.beyond_def (-180_000_000_000_000_000Z) c.x 180_000_000_000_000_000Z; P.beyond_def (-60_000_000_000_000_000Z) c.y 60_000_000_000_000_000Z; path_stray rest
let rec (part_stray @ total) (p : part) : {u : unit | P.stray_ring p === not (part_right p)} = P.stray_ring_def p; part_right_def p; match p with [] -> () | r :: rest -> path_stray r; part_stray rest
let rec (region_stray @ total) (l : region) : {u : unit | P.stray_part l === not (region_right l)} = P.stray_part_def l; region_right_def l; match l with [] -> () | p :: rest -> part_stray p; region_stray rest
let rec (outline_stray @ total) (l : outline list) : {u : unit | P.stray_outline l === not (places_right l)} = P.stray_outline_def l; places_right_def l; match l with [] -> () | o :: rest -> region_stray o.parts; outline_stray rest
let rec (value_stray @ total) (l : outline list) : {u : unit | P.stray_value l === not (values_right l)} =
  P.stray_value_def l; values_right_def l; missing_def (); match l with [] -> () | o :: rest -> P.beyond_def (-1_000_000_000_000_000Z) o.value 1_000_000_000_000_000Z; value_stray rest
let[@def transparent] is_none (b : box) : bool = match b with No_corner -> true | Box _ -> false
let (path_none @ total) (p : path) (b : box) : {u : unit | is_none (box_of_path p b) === ((match p with [] -> true | _ -> false) && is_none b)} = box_of_path_def p b; match p with [] -> () | c :: rest -> with_corner_def c (box_of_path rest b)
let rec (part_none @ total) (p : part) (b : box) : {u : unit | is_none (box_of_part p b) === (P.no_ring p && is_none b)} = box_of_part_def p b; P.no_ring_def p; match p with [] -> () | r :: rest -> path_none r (box_of_part rest b); part_none rest b
let rec (region_none @ total) (l : region) (b : box) : {u : unit | is_none (box_of_region l b) === (P.no_part l && is_none b)} = box_of_region_def l b; P.no_part_def l; match l with [] -> () | p :: rest -> part_none p (box_of_region rest b); region_none rest b
let rec (outline_none @ total) (l : outline list) : {u : unit | is_none (box_of l) === P.no_outline l} = box_of_def l; P.no_outline_def l; match l with [] -> () | o :: rest -> region_none o.parts (box_of rest); outline_none rest
(* There is a grid when a pixel has a side and there is a corner. *)
let (grid_there @ total) (m : map) :
    {u : unit | match grid_of m with
      | No_side -> m.pixel_side <= 0Z
      | Empty -> 1Z <= m.pixel_side && P.no_outline m.outlines
      | Grid _ -> 1Z <= m.pixel_side && not (P.no_outline m.outlines)} = grid_of_def m; outline_none m.outlines
(* The first reason that holds, in the order of the rule. *)
let (map_refused @ total) (m : map) :
    {u : unit | let why = map_refusal m in
      if why = 0Z then not (P.map_wrong m 32Z) && not (P.map_wrong m 33Z) && not (P.map_wrong m 34Z) && not (P.map_wrong m 35Z) && not (P.map_wrong m 36Z) && not (P.map_wrong m 37Z)
      else 32Z <= why && why <= 37Z && P.map_wrong m why && (why = 32Z || not (P.map_wrong m 32Z)) && (why <= 33Z || not (P.map_wrong m 33Z)) && (why <= 34Z || not (P.map_wrong m 34Z)) && (why <= 35Z || not (P.map_wrong m 35Z)) && (why <= 36Z || not (P.map_wrong m 36Z))} =
  map_refusal_def m; P.map_wrong_def m 32Z; P.map_wrong_def m 33Z; P.map_wrong_def m 34Z; P.map_wrong_def m 35Z; P.map_wrong_def m 36Z; P.map_wrong_def m 37Z;
  P.beyond_def 1Z m.pixel_side 1_000_000_000_000_000Z; outline_stray m.outlines; value_stray m.outlines; outline_none m.outlines; grid_of_def m;
  match grid_of m with Grid g -> let _ : {u : unit | g.cols * g.rows = g.rows * g.cols} = () in () | _ -> ()
