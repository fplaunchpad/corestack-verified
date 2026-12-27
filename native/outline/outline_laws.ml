(* Laws of the definition that do not repeat it. *)
open Bigint
open Outline_spec

(* {1 Edges} *)

(* The direction of an edge does not matter. *)
let (either_way @ total) (a : point) (b : point) (x : number) (y : number) :
    {u : unit | crosses a b x y === crosses b a x y} =
  crosses_def a b x y; crosses_def b a x y

(* A product with a positive number has the sign of the other factor. *)
let (signs @ total) (a : number) (d : number) :
    {u : unit | d <= 0Z || ((a * d > 0Z) === (a > 0Z) && (a * d < 0Z) === (a < 0Z))} = ()

(* For a number [q * a + m] with [m] less than [a]: it is less than [d * a] exactly when [q]
   is less than [d]. *)
let (fewer @ total) (q : number) (a : number) (m : {m : number | 0Z <= m && m < a}) (d : number) :
    {u : unit | (q * a + m < d * a) === (q < d)} =
  let share (q : number) (a : number) (d : number) :
      {u : unit | (d - q) * a = d * a - q * a && (d - q - 1Z) * a = d * a - q * a - a} = () in
  share q a d; signs (d - q) a; signs (d - q - 1Z) a

(* {1 A rectangle} *)
let (rectangle @ total) (w : number) (e : {e : number | (w < e)}) (s : number) (n : {n : number | (s < n)})
    (x : number) (y : number) :
    {u : unit | in_ring [{x = w; y = s}; {x = e; y = s}; {x = e; y = n}; {x = w; y = n}] x y
      === ((w <= x) && (x < e) && (s <= y) && (y < n))} =
  let a = {x = w; y = s} in let b = {x = e; y = s} in let c = {x = e; y = n} in let d = {x = w; y = n} in
  in_ring_def [a; b; c; d] x y;
  odd_path_def a [b; c; d] x y; odd_path_def b [c; d] x y; odd_path_def c [d] x y; odd_path_def d [] x y;
  last_def a [b; c; d]; last_def b [c; d]; last_def c [d]; last_def d [];
  crosses_def a b x y; crosses_def b c x y; crosses_def c d x y; crosses_def d a x y;
  east_of_def b c x y; east_of_def a d x y;
  let h = (n - s) in
  signs (x - e) h; signs (x - w) h

(* {1 Even-odd is about a number of crossings} *)

let[@def] rec crossings (from : point) (path : point list) (x : number) (y : number) =
  match path with
  | [] -> 0Z
  | next :: rest -> (if crosses from next x y then 1Z else 0Z) + crossings next rest x y

(* The number of edges of the ring that the ray crosses. *)
let[@def] ring_crossings (ring : ring) (x : number) (y : number) =
  match ring with
  | [] -> 0Z
  | first :: rest -> crossings first rest x y + (if crosses (last first rest) first x y then 1Z else 0Z)

let rec (odd_number @ total) (from : point) (path : point list) (x : number) (y : number) :
    {u : unit | odd_path from path x y === (crossings from path x y mod 2Z = 1Z) && crossings from path x y >= 0Z} =
  odd_path_def from path x y; crossings_def from path x y;
  match path with [] -> () | next :: rest -> odd_number next rest x y

let (odd_ring @ total) (ring : ring) (x : number) (y : number) :
    {u : unit | in_ring ring x y === (ring_crossings ring x y mod 2Z = 1Z)} =
  in_ring_def ring x y; ring_crossings_def ring x y;
  match ring with [] -> () | first :: rest -> odd_number first rest x y

(* {1 Where a ring starts, and which way it goes} *)

let[@def] rec join (a : point list) (b : point list) : point list =
  match a with [] -> b | p :: rest -> p :: join rest b

let rec (join_last @ total) (from : point) (a : point list) (b : point list) :
    {u : unit | last from (join a b) === last (last from a) b} =
  join_def a b; last_def from a; last_def from (join a b);
  match a with [] -> () | p :: rest -> join_last p rest b

let rec (join_odd @ total) (from : point) (a : point list) (b : point list) (x : number) (y : number) :
    {u : unit | odd_path from (join a b) x y === differ (odd_path from a x y) (odd_path (last from a) b x y)} =
  join_def a b; last_def from a; odd_path_def from a x y; odd_path_def from (join a b) x y;
  match a with [] -> () | p :: rest -> join_odd p rest b x y

(* The ring that starts one corner later. *)
let (next_start @ total) (first : point) (rest : point list) (x : number) (y : number) :
    {u : unit | in_ring (join rest [first]) x y === in_ring (first :: rest) x y} =
  let one = [first] in
  in_ring_def (first :: rest) x y; in_ring_def (join rest one) x y; join_def rest one;
  odd_path_def first rest x y; last_def first rest;
  match rest with
  | [] -> odd_path_def first [] x y; last_def first []
  | p :: more ->
    join_odd p more one x y; join_last p more one;
    odd_path_def (last p more) one x y; odd_path_def first [] x y;
    last_def (last p more) one; last_def first []

(* The first corner given once more at the end, as files do. *)
let (closed @ total) (first : point) (rest : point list) (x : number) (y : number) :
    {u : unit | in_ring (first :: join rest [first]) x y === in_ring (first :: rest) x y} =
  let one = [first] in
  in_ring_def (first :: rest) x y; in_ring_def (first :: join rest one) x y;
  join_odd first rest one x y; join_last first rest one;
  odd_path_def (last first rest) one x y; odd_path_def first [] x y;
  last_def (last first rest) one; last_def first []; crosses_def first first x y

(* Any corner can be the first. *)
let (start @ total) (a : point) (before : point list) (b : point) (after : point list) (x : number) (y : number) :
    {u : unit | in_ring (b :: join after (a :: before)) x y === in_ring (a :: join before (b :: after)) x y} =
  let l = a :: before in let r = b :: after in
  in_ring_def (b :: join after l) x y; in_ring_def (a :: join before r) x y;
  join_odd b after l x y; join_last b after l; join_odd a before r x y; join_last a before r;
  odd_path_def (last b after) l x y; odd_path_def (last a before) r x y;
  last_def (last b after) l; last_def (last a before) r

let[@def] rec reverse_onto (a : point list) (b : point list) : point list =
  match a with [] -> b | p :: rest -> reverse_onto rest (p :: b)

let[@def] reverse (ring : ring) : ring = reverse_onto ring []

let[@def] odd_list (l : point list) (x : number) (y : number) =
  match l with [] -> false | p :: rest -> odd_path p rest x y

let[@def] first_of (l : point list) (other : point) = match l with [] -> other | p :: _ -> p

let[@def] last_of (l : point list) (other : point) = match l with [] -> other | p :: rest -> last p rest

let rec (reversed @ total) (a : point) (path : point list) (b : point) (after : point list) (other : point) (x : number) (y : number) :
    {u : unit | odd_list (reverse_onto (a :: path) (b :: after)) x y
        === differ (odd_path a path x y) (differ (crosses a b x y) (odd_path b after x y))
      && first_of (reverse_onto (a :: path) (b :: after)) other === last a path
      && last_of (reverse_onto (a :: path) (b :: after)) other === last b after
      && (reverse_onto (a :: path) (b :: after) === []) === false} =
  let old = b :: after in let more = a :: old in
  reverse_onto_def (a :: path) old; reverse_onto_def path more;
  odd_path_def a path x y; last_def a path;
  odd_list_def more x y; odd_path_def a old x y; first_of_def more other; last_of_def more other; last_def a old;
  match path with
  | [] -> ()
  | c :: rest ->
    reversed c rest a old other x y; either_way a c x y

(* The ring drawn the other way round. *)
let (backwards @ total) (ring : ring) (x : number) (y : number) :
    {u : unit | in_ring (reverse ring) x y === in_ring ring x y} =
  let nil : point list = [] in
  reverse_def ring; in_ring_def ring x y; reverse_onto_def ring nil; in_ring_def nil x y;
  match ring with
  | [] -> ()
  | a :: path ->
    let one = [a] in
    reverse_onto_def path one; odd_path_def a path x y; last_def a path;
    match path with
    | [] -> in_ring_def one x y; odd_path_def a nil x y; last_def a nil
    | c :: rest ->
      reversed c rest a nil c x y; odd_path_def a nil x y; last_def a nil;
      let r = reverse_onto path one in
      in_ring_def r x y; odd_list_def r x y; first_of_def r c; last_of_def r c;
      either_way a c x y; either_way (last c rest) a x y

(* {1 Position and unit} *)

(* East by [e] and north by [n], after the unit of x is made [j] times and that of y [k]
   times as fine. *)
type change = { j : positive; k : positive; e : number; n : number }

let[@def] new_x (t : change) (x : number) = let j : number = t.j in j * x + t.e
let[@def] new_y (t : change) (y : number) = let k : number = t.k in k * y + t.n
let[@def] new_point (t : change) (p : point) : point = { x = new_x t p.x; y = new_y t p.y }

let[@def] rec new_ring (t : change) (ring : ring) : ring =
  match ring with [] -> [] | p :: rest -> new_point t p :: new_ring t rest
let[@def] rec new_part (t : change) (part : part) : part =
  match part with [] -> [] | r :: rest -> new_ring t r :: new_part t rest
let[@def] rec new_region (t : change) (region : region) : region =
  match region with [] -> [] | p :: rest -> new_part t p :: new_region t rest

let (positive_product @ total) (a : positive) (b : positive) : {p : positive | let u : number = a in let v : number = b in p = u * v} =
  let u : number = a in let v : number = b in signs u v; u * v

let[@def] new_grid (t : change) (g : grid) : grid =
  { west = new_x t g.west; north = new_y t g.north;
    half_width = positive_product t.j g.half_width; half_height = positive_product t.k g.half_height }

let (difference @ total) (t : change) (u : number) (v : number) :
    {o : unit | let j : number = t.j in let k : number = t.k in
      new_x t u - new_x t v = j * (u - v) && new_y t u - new_y t v = k * (u - v)} =
  new_x_def t u; new_x_def t v; new_y_def t u; new_y_def t v

let (regroup @ total) (j : number) (k : number) (u : number) (v : number) :
    {o : unit | (j * u) * (k * v) = (u * v) * (j * k) && (k * u) * (j * v) = (u * v) * (j * k)} = ()

(* The comparison of two products under one name, so that equal factors can be exchanged. *)
let[@def] less (a : number) (b : number) (c : number) (d : number) = a * b < c * d

let (east_less @ total) (a : point) (b : point) (x : number) (y : number) :
    {u : unit | east_of a b x y === less (x - a.x) (b.y - a.y) (y - a.y) (b.x - a.x)} =
  east_of_def a b x y; less_def (x - a.x) (b.y - a.y) (y - a.y) (b.x - a.x)

let (compare_scaled @ total) (j : positive) (k : positive) (a : number) (b : number) (c : number) (d : number) :
    {o : unit | let j : number = j in let k : number = k in less (j * a) (k * b) (k * c) (j * d) === less a b c d} =
  less_def a b c d; (let j : number = j in let k : number = k in less_def (j * a) (k * b) (k * c) (j * d));
  let m : number = positive_product j k in let j : number = j in let k : number = k in
  regroup j k a b; regroup j k c d;
  let p = a * b in let q = c * d in
  let share (p : number) (q : number) (m : number) : {o : unit | (p - q) * m = p * m - q * m} = () in
  share p q m; signs (p - q) m

let (same_side @ total) (t : change) (a : point) (b : point) (x : number) (y : number) :
    {u : unit | east_of (new_point t a) (new_point t b) (new_x t x) (new_y t y) === east_of a b x y} =
  new_point_def t a; new_point_def t b;
  east_less a b x y; east_less (new_point t a) (new_point t b) (new_x t x) (new_y t y);
  difference t x a.x; difference t b.y a.y; difference t y a.y; difference t b.x a.x;
  compare_scaled t.j t.k (x - a.x) (b.y - a.y) (y - a.y) (b.x - a.x)

let (same_crossing @ total) (t : change) (a : point) (b : point) (x : number) (y : number) :
    {u : unit | crosses (new_point t a) (new_point t b) (new_x t x) (new_y t y) === crosses a b x y} =
  let k : number = t.k in
  crosses_def a b x y; crosses_def (new_point t a) (new_point t b) (new_x t x) (new_y t y);
  same_side t a b x y; same_side t b a x y;
  new_point_def t a; new_point_def t b; difference t a.y y; difference t b.y y;
  signs (a.y - y) k; signs (b.y - y) k

let rec (same_path @ total) (t : change) (from : point) (path : point list) (x : number) (y : number) :
    {u : unit | odd_path (new_point t from) (new_ring t path) (new_x t x) (new_y t y) === odd_path from path x y
      && last (new_point t from) (new_ring t path) === new_point t (last from path)} =
  let p = new_point t from in let r = new_ring t path in
  new_ring_def t path; odd_path_def from path x y; odd_path_def p r (new_x t x) (new_y t y); last_def from path; last_def p r;
  match path with [] -> () | next :: rest -> same_crossing t from next x y; same_path t next rest x y

let (same_ring @ total) (t : change) (ring : ring) (x : number) (y : number) :
    {u : unit | in_ring (new_ring t ring) (new_x t x) (new_y t y) === in_ring ring x y} =
  new_ring_def t ring; in_ring_def ring x y; in_ring_def (new_ring t ring) (new_x t x) (new_y t y);
  match ring with
  | [] -> ()
  | first :: rest -> same_path t first rest x y; same_crossing t (last first rest) first x y

let rec (same_part @ total) (t : change) (part : part) (x : number) (y : number) :
    {u : unit | in_part (new_part t part) (new_x t x) (new_y t y) === in_part part x y} =
  new_part_def t part; in_part_def part x y; in_part_def (new_part t part) (new_x t x) (new_y t y);
  match part with [] -> () | r :: rest -> same_ring t r x y; same_part t rest x y

let rec (same_region @ total) (t : change) (region : region) (x : number) (y : number) :
    {u : unit | in_region (new_region t region) (new_x t x) (new_y t y) === in_region region x y} =
  new_region_def t region; in_region_def region x y; in_region_def (new_region t region) (new_x t x) (new_y t y);
  match region with [] -> () | p :: rest -> same_part t p x y; same_region t rest x y

(* Outline and grid moved together, or written in another unit, have the same pixels. *)
let (moved @ total) (t : change) (g : grid) (region : region) (r : int) (c : int) :
    {u : unit | belongs (new_grid t g) (new_region t region) r c === belongs g region r c} =
  belongs_def g region r c; belongs_def (new_grid t g) (new_region t region) r c;
  same_region t region (centre_x g c) (centre_y g r);
  new_grid_def t g; centre_x_def g c; centre_y_def g r; centre_x_def (new_grid t g) c; centre_y_def (new_grid t g) r;
  new_x_def t g.west; new_y_def t g.north; new_x_def t (centre_x g c); new_y_def t (centre_y g r);
  let j : number = t.j in let k : number = t.k in let w : number = g.half_width in let h : number = g.half_height in
  let _wide = positive_product t.j g.half_width in let _high = positive_product t.k g.half_height in
  let shift (a : number) (o : number) (i : number) (s : number) : {u : unit | a * (o + i * s) = a * o + i * (a * s) && a * (o - i * s) = a * o - i * (a * s)} = () in
  shift j g.west (2Z * of_int c + 1Z) w; shift k g.north (2Z * of_int r + 1Z) h

(* {1 A corner on an edge} *)

(* [m] lies on the edge between [a] and [b], ends included. *)
let[@def] on_edge (a : point) (m : point) (b : point) =
  (m.x - a.x) * (b.y - a.y) = (m.y - a.y) * (b.x - a.x)
  && ((a.y <= m.y && m.y <= b.y) || (b.y <= m.y && m.y <= a.y))

let (same_line @ total) (a : point) (m : point) (b : point) (x : number) (y : number) :
    {u : unit | let e = b.y - a.y in let w = b.x - a.x in
      (m.x - a.x) * e <> (m.y - a.y) * w
      || (((x - a.x) * (m.y - a.y) - (y - a.y) * (m.x - a.x)) * e = ((x - a.x) * e - (y - a.y) * w) * (m.y - a.y)
        && ((x - m.x) * (b.y - m.y) - (y - m.y) * (b.x - m.x)) * e = ((x - a.x) * e - (y - a.y) * w) * (b.y - m.y))} =
  let e = b.y - a.y in let w = b.x - a.x in let u = m.y - a.y in let v = m.x - a.x in
  let p = x - a.x in let s = y - a.y in
  let first (p : number) (s : number) (u : number) (v : number) (e : number) (w : number) :
      {o : unit | v * e <> u * w || (p * u - s * v) * e = (p * e - s * w) * u} =
    let expand (p : number) (s : number) (u : number) (v : number) (e : number) (w : number) :
        {o : unit | (p * u - s * v) * e = (p * u) * e - s * (v * e) && (p * e - s * w) * u = (p * u) * e - s * (u * w)} = () in
    expand p s u v e w in
  let second (p : number) (s : number) (u : number) (v : number) (e : number) (w : number) :
      {o : unit | v * e <> u * w || ((p - v) * (e - u) - (s - u) * (w - v)) * e = (p * e - s * w) * (e - u)} =
    let spread (a : number) (b : number) (c : number) (d : number) (e : number) (g : number) (h : number) :
        {o : unit | a * e <> g || d * e <> h || (a * b - c * d) * e = b * g - c * h} =
      let apart (a : number) (b : number) (c : number) (d : number) (e : number) :
          {o : unit | (a * b - c * d) * e = b * (a * e) - c * (d * e)} = () in
      apart a b c d e in
    let collect (q : number) (s : number) (u : number) (w : number) (f : number) :
        {o : unit | f * (q - u * w) - (s - u) * (w * f) = (q - s * w) * f} = () in
    let less_ (a : number) (b : number) (e : number) (g : number) (h : number) :
        {o : unit | a * e <> g || b * e <> h || (a - b) * e = g - h} =
      let apart (a : number) (b : number) (c : number) : {o : unit | (a - b) * c = a * c - b * c} = () in apart a b e in
    let back (w : number) (e : number) (u : number) : {o : unit | w * e - u * w = w * (e - u)} = () in
    less_ p v e (p * e) (u * w); less_ w v e (w * e) (u * w); back w e u;
    spread (p - v) (e - u) (s - u) (w - v) e (p * e - u * w) (w * (e - u)); collect (p * e) s u w (e - u) in
  first p s u v e w; second p s u v e w

let (upward @ total) (a : point) (b : {b : point | a.y < b.y}) (m : {m : point | on_edge a m b}) (x : number) (y : number) :
    {u : unit | crosses a b x y === differ (crosses a m x y) (crosses m b x y)} =
  on_edge_def a m b; same_line a m b x y;
  crosses_def a b x y; crosses_def a m x y; crosses_def m b x y;
  east_of_def a b x y; east_of_def a m x y; east_of_def m b x y; east_of_def m a x y; east_of_def b m x y;
  let e = b.y - a.y in let whole = (x - a.x) * e - (y - a.y) * (b.x - a.x) in
  signs ((x - a.x) * (m.y - a.y) - (y - a.y) * (m.x - a.x)) e; signs whole (m.y - a.y);
  signs ((x - m.x) * (b.y - m.y) - (y - m.y) * (b.x - m.x)) e; signs whole (b.y - m.y)

let (other_way @ total) (a : point) (m : {m : point | true}) (b : point) :
    {u : unit | on_edge a m b === on_edge b m a} =
  on_edge_def a m b; on_edge_def b m a;
  let turn (a1 : number) (a2 : number) (m1 : number) (m2 : number) (b1 : number) (b2 : number) :
      {o : unit | (m1 - a1) * (b2 - a2) - (m2 - a2) * (b1 - a1) = (m2 - b2) * (a1 - b1) - (m1 - b1) * (a2 - b2)} = () in
  turn a.x a.y m.x m.y b.x b.y

(* A corner in the middle of an edge splits it into two edges, with the same crossing. *)
let (split @ total) (a : point) (b : point) (m : {m : point | on_edge a m b}) (x : number) (y : number) :
    {u : unit | crosses a b x y === differ (crosses a m x y) (crosses m b x y)} =
  if a.y < b.y then upward a b m x y
  else if b.y < a.y then begin
    other_way a m b; upward b a m x y; either_way a b x y; either_way a m x y; either_way m b x y
  end else begin on_edge_def a m b; crosses_def a b x y; crosses_def a m x y; crosses_def m b x y end

(* A corner put on the last edge of a ring changes nothing. By [start] this is any edge. *)
let (corner_added @ total) (first : point) (rest : point list) (m : {m : point | on_edge (last first rest) m first})
    (x : number) (y : number) :
    {u : unit | in_ring (first :: join rest [m]) x y === in_ring (first :: rest) x y} =
  let one = [m] in let l = last first rest in
  in_ring_def (first :: rest) x y; in_ring_def (first :: join rest one) x y;
  join_odd first rest one x y; join_last first rest one;
  odd_path_def l one x y; odd_path_def m [] x y; last_def l one; last_def m [];
  split l first m x y

(* {1 An outline cut by a line} *)

(* A chord between the corners [a] and [b] of a ring makes two rings. A point is in the ring
   when it is in exactly one of the two. *)
let (chord @ total) (a : point) (p : point list) (b : point) (q : point list) (x : number) (y : number) :
    {u : unit | in_ring (a :: join p (b :: q)) x y
      === differ (in_ring (a :: join p [b]) x y) (in_ring (b :: join q [a]) x y)} =
  let one = [b] in let two = [a] in let more = b :: q in
  in_ring_def (a :: join p more) x y; in_ring_def (a :: join p one) x y; in_ring_def (b :: join q two) x y;
  join_odd a p more x y; join_odd a p one x y; join_odd b q two x y;
  join_last a p more; join_last a p one; join_last b q two;
  let l = last a p in let k = last b q in
  odd_path_def l more x y; odd_path_def l one x y; odd_path_def b [] x y; odd_path_def k two x y; odd_path_def a [] x y;
  last_def l more; last_def l one; last_def b []; last_def k two; last_def a [];
  either_way a b x y

(* {1 An outline cut by a line} *)

(* How far [p] is west of the line through [l] in the direction [d], times a positive
   number. The line is not horizontal: [d.y] is positive. *)
let[@def] west_of (l : point) (d : point) (p : point) = (p.y - l.y) * d.x - (p.x - l.x) * d.y

type slope = {d : point | d.y > 0Z}

let (gap @ total) (l : point) (d : point) (a : point) (b : point) :
    {u : unit | west_of l d a - west_of l d b = (b.x - a.x) * d.y - (b.y - a.y) * d.x} =
  west_of_def l d a; west_of_def l d b;
  let apart (h : number) (k : number) (u : number) (v : number) (dx : number) (dy : number) :
      {o : unit | (h * dx - u * dy) - (k * dx - v * dy) = (v - u) * dy - (k - h) * dx} = () in
  apart (a.y - l.y) (b.y - l.y) (a.x - l.x) (b.x - l.x) d.x d.y

(* [q] and [s] lead from the lower end of an edge to a point, [w] and [e] to the upper end,
   and the three numbers [wa], [wb] and [wp] say how far these are west of a line. *)
let (combine @ total) (wa : number) (wb : number) (wp : number) (q : number) (s : number) (w : number) (e : number)
    (dx : number) (dy : {dy : number | wa - wp = q * dy - s * dx && wb - wa = e * dx - w * dy}) :
    {u : unit | (q * e - s * w) * dy = wa * e + s * (wb - wa) - wp * e} =
  let one (q : number) (s : number) (w : number) (e : number) (dx : number) (dy : number) :
      {o : unit | (q * e - s * w) * dy = (q * dy - s * dx) * e + s * (e * dx - w * dy)} = () in
  let two (wa : number) (wb : number) (wp : number) (s : number) (e : number) (g : number) (h : number) :
      {o : unit | wa - wp <> g || wb - wa <> h || g * e + s * h = wa * e + s * (wb - wa) - wp * e} =
    let three (wa : number) (wp : number) (e : number) : {o : unit | (wa - wp) * e = wa * e - wp * e} = () in
    three wa wp e in
  one q s w e dx dy; two wa wb wp s e (q * dy - s * dx) (e * dx - w * dy)

let (between @ total) (l : point) (d : slope) (a : point) (b : point) (p : point) :
    {u : unit | ((p.x - a.x) * (b.y - a.y) - (p.y - a.y) * (b.x - a.x)) * d.y
      = west_of l d a * (b.y - a.y) + (p.y - a.y) * (west_of l d b - west_of l d a) - west_of l d p * (b.y - a.y)} =
  gap l d a p; gap l d a b;
  let wa = west_of l d a in let wb = west_of l d b in let wp = west_of l d p in
  let flip (w : number) (e : number) (dx : number) (dy : number) : {o : unit | 0Z - (w * dy - e * dx) = e * dx - w * dy} = () in
  flip (b.x - a.x) (b.y - a.y) d.x d.y;
  combine wa wb wp (p.x - a.x) (p.y - a.y) (b.x - a.x) (b.y - a.y) d.x d.y

let (weighed @ total) (wa : number) (wb : number) (s : number) (h : number) (wp : number) :
    {u : unit | (s < 0Z || h <= s)
      || ((wa < 0Z || wb < 0Z || 0Z < wp || 0Z <= wa * h + s * (wb - wa) - wp * h)
        && (0Z < wa || 0Z < wb || wp <= 0Z || wa * h + s * (wb - wa) - wp * h < 0Z))} =
  let expand (wa : number) (wb : number) (s : number) (h : number) (wp : number) :
      {u : unit | wa * h + s * (wb - wa) - wp * h = wa * (h - s) + wb * s - wp * h} = () in
  expand wa wb s h wp; signs wa (h - s); signs wb s; signs wp h

(* An edge with both ends west of the line or on it is not crossed from a point east of the
   line or on it. One with both ends east of the line or on it is crossed from every point
   west of the line at a height between its ends. *)
let (one_side_up @ total) (l : point) (d : slope) (a : point) (b : point) (p : {p : point | a.y <= p.y && p.y < b.y}) :
    {u : unit | (west_of l d a < 0Z || west_of l d b < 0Z || 0Z < west_of l d p || east_of a b p.x p.y === false)
      && (0Z < west_of l d a || 0Z < west_of l d b || west_of l d p <= 0Z || east_of a b p.x p.y)} =
  between l d a b p; weighed (west_of l d a) (west_of l d b) (p.y - a.y) (b.y - a.y) (west_of l d p);
  east_of_def a b p.x p.y; signs ((p.x - a.x) * (b.y - a.y) - (p.y - a.y) * (b.x - a.x)) d.y

let (one_side @ total) (l : point) (d : slope) (a : point) (b : point) (p : point) :
    {u : unit | (west_of l d a < 0Z || west_of l d b < 0Z || 0Z < west_of l d p || crosses a b p.x p.y === false)
      && (0Z < west_of l d a || 0Z < west_of l d b || west_of l d p <= 0Z
        || crosses a b p.x p.y === differ (p.y < a.y) (p.y < b.y))} =
  crosses_def a b p.x p.y;
  if a.y <= p.y && p.y < b.y then one_side_up l d a b p
  else if b.y <= p.y && p.y < a.y then one_side_up l d b a p else ()

(* All corners are west of the line or on it, or all are east of it or on it. *)
let[@def] rec all_west (l : point) (d : point) (ps : point list) =
  match ps with [] -> true | p :: rest -> 0Z <= west_of l d p && all_west l d rest
let[@def] rec all_east (l : point) (d : point) (ps : point list) =
  match ps with [] -> true | p :: rest -> west_of l d p <= 0Z && all_east l d rest

let rec (path_west @ total) (l : point) (d : slope) (a : {a : point | 0Z <= west_of l d a})
    (path : {q : point list | all_west l d q}) (p : {p : point | west_of l d p <= 0Z}) :
    {u : unit | odd_path a path p.x p.y === false && 0Z <= west_of l d (last a path)} =
  odd_path_def a path p.x p.y; last_def a path; all_west_def l d path;
  match path with [] -> () | b :: rest -> one_side l d a b p; path_west l d b rest p

let rec (path_east @ total) (l : point) (d : slope) (a : {a : point | west_of l d a <= 0Z})
    (path : {q : point list | all_east l d q}) (p : {p : point | 0Z < west_of l d p}) :
    {u : unit | odd_path a path p.x p.y === differ (p.y < a.y) (p.y < (last a path).y) && west_of l d (last a path) <= 0Z} =
  odd_path_def a path p.x p.y; last_def a path; all_east_def l d path;
  match path with [] -> () | b :: rest -> one_side l d a b p; path_east l d b rest p

(* A ring lies on the side of its corners. A point on the line is on the east side. *)
let (ring_west @ total) (l : point) (d : slope) (ring : {r : ring | all_west l d r}) (p : point) :
    {u : unit | in_ring ring p.x p.y === false || 0Z < west_of l d p} =
  in_ring_def ring p.x p.y; all_west_def l d ring;
  match ring with
  | [] -> ()
  | a :: path -> if west_of l d p <= 0Z then begin path_west l d a path p; one_side l d (last a path) a p end else ()

let (ring_east @ total) (l : point) (d : slope) (ring : {r : ring | all_east l d r}) (p : point) :
    {u : unit | in_ring ring p.x p.y === false || west_of l d p <= 0Z} =
  in_ring_def ring p.x p.y; all_east_def l d ring;
  match ring with
  | [] -> ()
  | a :: path -> if 0Z < west_of l d p then begin path_east l d a path p; one_side l d (last a path) a p end else ()

(* A ring cut along a line from corner to corner, with one piece on each side: every point
   of the ring is in one piece and not in both, and no other point is in a piece. This
   holds for points on the line as well. *)
let (cut @ total) (l : point) (d : slope) (a : point) (p : point list) (b : point) (q : point list)
    (west : {r : ring | r === (a :: join p [b]) && all_west l d r})
    (east : {r : ring | r === (b :: join q [a]) && all_east l d r}) (o : point) :
    {u : unit | in_ring (a :: join p (b :: q)) o.x o.y === (in_ring west o.x o.y || in_ring east o.x o.y)
      && (in_ring west o.x o.y && in_ring east o.x o.y) === false} =
  chord a p b q o.x o.y; ring_west l d west o; ring_east l d east o

(* The same for a horizontal line at the height [h]. A point on the line is on the north
   side. *)
let[@def] rec all_below (h : number) (ps : point list) =
  match ps with [] -> true | p :: rest -> p.y <= h && all_below h rest
let[@def] rec all_above (h : number) (ps : point list) =
  match ps with [] -> true | p :: rest -> h <= p.y && all_above h rest

let rec (path_level @ total) (h : number) (a : point) (path : point list) (x : number) (y : number) :
    {u : unit | (h < a.y || h > y || all_below h path === false || (odd_path a path x y === false && (last a path).y <= h))
      && (a.y < h || h <= y || all_above h path === false || (odd_path a path x y === false && h <= (last a path).y))} =
  odd_path_def a path x y; last_def a path; all_below_def h path; all_above_def h path;
  match path with [] -> () | b :: rest -> crosses_def a b x y; path_level h b rest x y

let (ring_level @ total) (h : number) (ring : ring) (x : number) (y : number) :
    {u : unit | (all_below h ring === false || in_ring ring x y === false || y < h)
      && (all_above h ring === false || in_ring ring x y === false || h <= y)} =
  in_ring_def ring x y; all_below_def h ring; all_above_def h ring;
  match ring with
  | [] -> ()
  | a :: path -> path_level h a path x y; crosses_def (last a path) a x y

let (cut_level @ total) (h : number) (a : point) (p : point list) (b : point) (q : point list)
    (south : {r : ring | r === (a :: join p [b]) && all_below h r})
    (north : {r : ring | r === (b :: join q [a]) && all_above h r}) (x : number) (y : number) :
    {u : unit | in_ring (a :: join p (b :: q)) x y === (in_ring south x y || in_ring north x y)
      && (in_ring south x y && in_ring north x y) === false} =
  chord a p b q x y; ring_level h south x y; ring_level h north x y

(* {1 Rectangles of pixels} *)

(* The west side of column [c] and the north side of row [r]. *)
let[@def] side_x (g : grid) (c : int) = let w : number = g.half_width in g.west + 2Z * of_int c * w
let[@def] side_y (g : grid) (r : int) = let h : number = g.half_height in g.north - 2Z * of_int r * h

(* Column 0 begins at the west side of the grid and row 0 at its north side. The next one
   begins a whole pixel further east or south, and the centre is halfway. *)
let (sides_of_pixels @ total) (g : grid) (r : int) (s : {s : int | of_int s = of_int r + 1Z})
    (c : int) (d : {d : int | of_int d = of_int c + 1Z}) :
    {u : unit | let w : number = g.half_width in let h : number = g.half_height in
      side_x g 0 = g.west && side_x g d = side_x g c + 2Z * w && centre_x g c = side_x g c + w
      && side_y g 0 = g.north && side_y g s = side_y g r - 2Z * h && centre_y g r = side_y g r - h} =
  side_x_def g 0; side_x_def g c; side_x_def g d; centre_x_def g c;
  side_y_def g 0; side_y_def g r; side_y_def g s; centre_y_def g r;
  let expand (k : number) (w : number) :
      {u : unit | 2Z * (k + 1Z) * w = 2Z * k * w + 2Z * w && (2Z * k + 1Z) * w = 2Z * k * w + w} = () in
  expand (of_int c) g.half_width; expand (of_int r) g.half_height

(* A line [m] away from the west side of column [k], and less than half a pixel, has the
   centres of the columns from [k] on to its east, or on it. The same for rows. *)
let (at_side @ total) (half : positive) (k : number) (c : number)
    (m : {m : number | let w : number = half in 0Z - w < m && m < w}) :
    {u : unit | let w : number = half in (2Z * k * w + m <= (2Z * c + 1Z) * w) === (k <= c)
      && 2Z * k * w + m <> (2Z * c + 1Z) * w} =
  let w : number = half in
  signs (c - k) w; signs (c - k + 1Z) w;
  let expand (k : number) (c : number) (w : number) :
      {u : unit | (2Z * c + 1Z) * w - 2Z * k * w = 2Z * ((c - k) * w) + w
        && (c - k + 1Z) * w = (c - k) * w + w} = () in
  expand k c w

(* A rectangle along the sides of pixels has the pixels between them. It may be up to half
   a pixel larger or smaller on each side, so the centre is exactly in the middle. *)
let (pixel_rectangle @ total) (g : grid) (r0 : int) (r1 : {r : int | of_int r0 < of_int r}) (c0 : int) (c1 : {c : int | of_int c0 < of_int c})
    (w : {m : number | let h : number = g.half_width in 0Z - h < m && m < h})
    (e : {m : number | let h : number = g.half_width in 0Z - h < m && m < h && side_x g c0 + w < side_x g c1 + m})
    (n : {m : number | let h : number = g.half_height in 0Z - h < m && m < h})
    (s : {m : number | let h : number = g.half_height in 0Z - h < m && m < h && side_y g r1 - m < side_y g r0 - n})
    (r : int) (c : int) :
    {u : unit | let west = side_x g c0 + w in let east = side_x g c1 + e in
      let north = side_y g r0 - n in let south = side_y g r1 - s in
      belongs g [[[{x = west; y = south}; {x = east; y = south}; {x = east; y = north}; {x = west; y = north}]]] r c
      === (of_int r0 <= of_int r && of_int r < of_int r1 && of_int c0 <= of_int c && of_int c < of_int c1)} =
  let west = side_x g c0 + w in let east = side_x g c1 + e in
  let north = side_y g r0 - n in let south = side_y g r1 - s in
  let x = centre_x g c in let y = centre_y g r in
  let ring = [{x = west; y = south}; {x = east; y = south}; {x = east; y = north}; {x = west; y = north}] in
  let nil : region = [] in let none : part = [] in
  belongs_def g [[ring]] r c; in_region_def [[ring]] x y; in_region_def nil x y; in_part_def [ring] x y; in_part_def none x y;
  rectangle west east south north x y;
  side_x_def g c0; side_x_def g c1; side_y_def g r0; side_y_def g r1; centre_x_def g c; centre_y_def g r;
  at_side g.half_width (of_int c0) (of_int c) w; at_side g.half_width (of_int c1) (of_int c) e;
  at_side g.half_height (of_int r0) (of_int r) n; at_side g.half_height (of_int r1) (of_int r) s

(* {1 Holes and parts} *)

(* How many rings of the part have the point. *)
let[@def] rec rings_with (part : part) (x : number) (y : number) =
  match part with [] -> 0Z | ring :: rest -> (if in_ring ring x y then 1Z else 0Z) + rings_with rest x y

(* How many parts have the point in an odd number of their rings. *)
let[@def] rec parts_with (region : region) (x : number) (y : number) =
  match region with
  | [] -> 0Z
  | part :: rest -> (if rings_with part x y mod 2Z = 1Z then 1Z else 0Z) + parts_with rest x y

let rec (count_rings @ total) (part : part) (x : number) (y : number) :
    {u : unit | in_part part x y === (rings_with part x y mod 2Z = 1Z) && rings_with part x y >= 0Z} =
  in_part_def part x y; rings_with_def part x y;
  match part with [] -> () | _ :: rest -> count_rings rest x y

let rec (count_parts @ total) (region : region) (x : number) (y : number) :
    {u : unit | in_region region x y === (parts_with region x y > 0Z) && parts_with region x y >= 0Z} =
  in_region_def region x y; parts_with_def region x y;
  match region with [] -> () | part :: rest -> count_rings part x y; count_parts rest x y

(* For any number of parts, and of rings of any shape in each. *)
let (counted @ total) (g : grid) (region : region) (r : int) (c : int) :
    {u : unit | belongs g region r c === (parts_with region (centre_x g c) (centre_y g r) > 0Z)} =
  belongs_def g region r c; count_parts region (centre_x g c) (centre_y g r)

(* Holes of any number and shape that lie in the outer ring and do not overlap: a pixel
   belongs to the outline when its centre is in the outer ring and in no hole. *)
let (holes @ total) (g : grid) (outer : ring) (holes : part) (r : int)
    (c : {c : int | let n = rings_with holes (centre_x g c) (centre_y g r) in
      n <= 1Z && (n = 0Z || in_ring outer (centre_x g c) (centre_y g r))}) :
    {u : unit | belongs g [outer :: holes] r c
      === (in_ring outer (centre_x g c) (centre_y g r) && rings_with holes (centre_x g c) (centre_y g r) = 0Z)} =
  let x = centre_x g c in let y = centre_y g r in let none : region = [] in
  counted g [outer :: holes] r c; count_rings holes x y;
  parts_with_def [outer :: holes] x y; parts_with_def none x y; rings_with_def (outer :: holes) x y
