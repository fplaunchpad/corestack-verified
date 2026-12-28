(* The pixels of a map without looking at each edge for each pixel. A range of rows is halved until it is one row, and the row is halved until all its
   pixels are alike or it is one pixel. On the way down an edge is left out where it cannot count. *)
open Bigint
open Geometry_spec
open Map_spec

(* {1 What is asked}  For the place [p] the row is [row] + p / wide and the column [col] + p mod wide. The pixel holds when its centre is in one of the
   pieces of [own] or one of [hits] comes to it, and its centre is in none of [later]. *)

type piece = { odd : bool; edges : edge list }
type test = Enter | Reach of t
type state = { own : piece list; hits : edge list; later : piece list }
type frame = { g : grid; row : t; col : t; wide : t; test : test; bits : bool }

let[@def transparent] cx (g : grid) (c : t) : t = g.x0 + c * g.side + g.side / 2Z
let[@def transparent] cy (g : grid) (r : t) : t = g.y0 - r * g.side - g.side / 2Z
let[@def] rec any_in (l : piece list) (x : t) (y : t) : bool = match l with [] -> false | p :: rest -> differ p.odd (odd_crossed p.edges x y) || any_in rest x y
let[@def] hit (test : test) (e : edge) (q : box) : bool = match test with Enter -> enters e q | Reach reach -> near e reach q
let[@def] rec any_hit (test : test) (l : edge list) (q : box) : bool = match l with [] -> false | e :: rest -> hit test e q || any_hit test rest q
let[@def] holds (f : frame) (s : state) (r : t) (c : t) : bool =
  (any_in s.own (cx f.g c) (cy f.g r) || any_hit f.test s.hits (pixel f.g r c)) && not (any_in s.later (cx f.g c) (cy f.g r))
(* The places that hold, or a 1 or 0 for each place. *)
let[@def] put (bits : bool) (b : bool) (p : t) (rest : t list) : t list = if bits then one_if b :: rest else if b then p :: rest else rest
let[@def] rec out (f : frame) (s : state) (p : t) (stop : t) (rest : t list) : t list =
  if p < stop then (let later = out f s (p + 1Z) stop rest in put f.bits (holds f s (f.row + p / f.wide) (f.col + p mod f.wide)) p later) else rest
[@@decreases if p < stop then stop - p else 0Z]

let[@def transparent] fine (f : frame) : bool = 0Z < f.g.side && f.g.side mod 2Z = 0Z && 0Z < f.wide && (match f.test with Enter -> true | Reach r -> 0Z <= r)
type good = {f : frame | fine f}

(* {1 Ranges of places} *)

let rec (split_at @ total) (f : frame) (s : state) (p : t) (m : {m : t | p <= m}) (stop : {e : t | m <= e}) (rest : t list) : {u : unit | out f s p stop rest === out f s p m (out f s m stop rest)} =
  out_def f s p stop rest; out_def f s p m (out f s m stop rest); if p < m then split_at f s (p + 1Z) m stop rest else ()
[@@decreases m - p]
let (place_is @ total) (w : {w : t | 0Z < w}) (i : t) (j : {j : t | 0Z <= j && j < w}) : {u : unit | (i * w + j) / w = i && (i * w + j) mod w = j} = ()
(* All pixels from [p] on are alike. *)
let[@def] rec fill (bits : bool) (b : bool) (p : t) (stop : t) (rest : t list) : t list = if p < stop then fill bits b p (stop - 1Z) (put bits b (stop - 1Z) rest) else rest
[@@decreases if p < stop then stop - p else 0Z]
let rec (none_put @ total) (p : t) (stop : t) (rest : t list) : {u : unit | fill false false p stop rest === rest} =
  fill_def false false p stop rest; put_def false false (stop - 1Z) rest; if p < stop then none_put p (stop - 1Z) rest else ()
[@@decreases if p < stop then stop - p else 0Z]

(* {1 Fewer edges for a range of rows}  [low] and [high] are the centres of the last row and of the first. *)

let[@def] beyond (e : edge) (low : t) (high : t) : bool = (high < e.a.y && high < e.b.y) || (e.a.y <= low && e.b.y <= low)
let[@def] rec row_edges (l : edge list) (low : t) (high : t) : edge list = match l with [] -> [] | e :: rest -> if beyond e low high then row_edges rest low high else e :: row_edges rest low high
let rec (row_edges_same @ total) (l : edge list) (low : t) (high : t) (x : t) (y : {y : t | low <= y && y <= high}) : {u : unit | odd_crossed (row_edges l low high) x y === odd_crossed l x y} =
  row_edges_def l low high; odd_crossed_def l x y;
  match l with [] -> () | e :: rest -> row_edges_same rest low high x y; beyond_def e low high; crosses_def e x y; odd_crossed_def (e :: row_edges rest low high) x y
(* A piece without edges and without [odd] has no point. *)
let[@def] rec row_pieces (l : piece list) (low : t) (high : t) : piece list =
  match l with [] -> [] | p :: rest -> let more = row_pieces rest low high in (match row_edges p.edges low high with [] when not p.odd -> more | edges -> { odd = p.odd; edges } :: more)
let rec (row_pieces_same @ total) (l : piece list) (low : t) (high : t) (x : t) (y : {y : t | low <= y && y <= high}) : {u : unit | any_in (row_pieces l low high) x y === any_in l x y} =
  row_pieces_def l low high; any_in_def l x y;
  match l with [] -> () | p :: rest ->
    row_pieces_same rest low high x y; row_edges_same p.edges low high x y; let e = row_edges p.edges low high in odd_crossed_def [] x y; any_in_def ({ odd = p.odd; edges = e } :: row_pieces rest low high) x y

let[@def] margin (test : test) : t = match test with Enter -> 0Z | Reach r -> r
(* Every point of the edge is more than the margin outside of [low] to [high], in x or in y. *)
let[@def] apart (a : t) (b : t) (low : t) (high : t) : bool = (high < a && high < b) || (a < low && b < low)
let[@def] rec near_rows (l : edge list) (low : t) (high : t) : edge list = match l with [] -> [] | e :: rest -> if apart e.a.y e.b.y low high then near_rows rest low high else e :: near_rows rest low high
let[@def] rec near_cols (l : edge list) (low : t) (high : t) : edge list = match l with [] -> [] | e :: rest -> if apart e.a.x e.b.x low high then near_cols rest low high else e :: near_cols rest low high

(* {1 Fewer edges for a range of columns of one row}  [x1] and [x2] are the centres of the first column and of the last. *)

type sure = { odd_ : bool; open_ : edge list }
let[@def] rec col_edges (l : edge list) (y : t) (x1 : t) (x2 : t) : sure =
  match l with
  | [] -> { odd_ = false; open_ = [] }
  | e :: rest -> let r = col_edges rest y x1 x2 in if crosses e x2 y then { r with odd_ = not r.odd_ } else if crosses e x1 y then { r with open_ = e :: r.open_ } else r
let (crosses_west @ total) (e : edge) (y : t) (x : t) (x2 : {b : t | x <= b}) : {u : unit | not (crosses e x2 y) || crosses e x y} =
  crosses_def e x y; crosses_def e x2 y; left_def e x y; left_def e x2 y; Point_laws.product (e.b.y - e.a.y) (x2 - x); let _ : {u : unit | (e.b.y - e.a.y) * (x2 - e.a.x) = (e.b.y - e.a.y) * (x - e.a.x) + (e.b.y - e.a.y) * (x2 - x)} = () in ()
let rec (col_edges_same @ total) (l : edge list) (y : t) (x1 : t) (x2 : t) (x : {x : t | x1 <= x && x <= x2}) :
    {u : unit | let r = col_edges l y x1 x2 in odd_crossed l x y === differ r.odd_ (odd_crossed r.open_ x y)} =
  col_edges_def l y x1 x2; odd_crossed_def l x y; odd_crossed_def [] x y;
  match l with [] -> () | e :: rest -> col_edges_same rest y x1 x2 x; crosses_west e y x x2; crosses_west e y x1 x; let r = col_edges rest y x1 x2 in odd_crossed_def (e :: r.open_) x y
let[@def] rec col_pieces (l : piece list) (y : t) (x1 : t) (x2 : t) : piece list =
  match l with
  | [] -> []
  | p :: rest ->
    let r = col_edges p.edges y x1 x2 in let odd = differ p.odd r.odd_ in let more = col_pieces rest y x1 x2 in
    (match r.open_ with [] when not odd -> more | edges -> { odd; edges } :: more)
let rec (col_pieces_same @ total) (l : piece list) (y : t) (x1 : t) (x2 : t) (x : {x : t | x1 <= x && x <= x2}) : {u : unit | any_in (col_pieces l y x1 x2) x y === any_in l x y} =
  col_pieces_def l y x1 x2; any_in_def l x y;
  match l with [] -> () | p :: rest ->
    col_pieces_same rest y x1 x2 x; col_edges_same p.edges y x1 x2 x; let r = col_edges p.edges y x1 x2 in odd_crossed_def [] x y; any_in_def ({ odd = differ p.odd r.odd_; edges = r.open_ } :: col_pieces rest y x1 x2) x y

(* A piece without edges that is [odd] has every point. *)
let[@def] rec some_whole (l : piece list) : bool = match l with [] -> false | p :: rest -> (p.odd && (match p.edges with [] -> true | _ -> false)) || some_whole rest
let rec (whole_in @ total) (l : {l : piece list | some_whole l}) (x : t) (y : t) : {u : unit | any_in l x y} =
  some_whole_def l; any_in_def l x y; match l with [] -> () | p :: rest -> odd_crossed_def [] x y; if some_whole rest then whole_in rest x y else ()

(* {1 Edges that do not come to a square}  A square between [low] and [high] in one direction, in rows or in columns. *)

let (way_between @ total) (n : t) (k : {k : t | Point_laws.on_way k n}) (a : t) (b : t) : {u : unit | let v = n * a + k * (b - a) in n * least a b <= v && v <= n * most a b} =
  least_def a b; most_def a b; Point_laws.product k (b - a); Point_laws.product (n - k) (b - a); let _ : {u : unit | n * b - (n * a + k * (b - a)) = (n - k) * (b - a)} = () in ()
let (hit_is_near @ total) (test : {t_ : test | match t_ with Enter -> true | Reach r -> 0Z <= r}) (e : edge) (q : {q : Point_laws.wide | hit test e q}) :
    {u : unit | let m = margin test in q.west <= most e.a.x e.b.x + m && least e.a.x e.b.x - m <= q.east && q.south <= most e.a.y e.b.y + m && least e.a.y e.b.y - m <= q.north} =
  hit_def test e q; margin_def test;
  match test with
  | Enter -> enters_def e q
  | Reach r ->
    let w = Distance_laws.near_point e r q in Distance_laws.is_pair_def e r q w; let n = w.at_.n in let k = w.at_.k in
    way_between n k e.a.x e.b.x; way_between n k e.a.y e.b.y; Point_laws.in_box_def q n w.px w.py;
    let ex = n * e.a.x + k * (e.b.x - e.a.x) in let ey = n * e.a.y + k * (e.b.y - e.a.y) in let far = n * r in
    Distance_laws.not_below n r; Distance_laws.squares (w.px - ex) far; Distance_laws.squares (w.py - ey) far;
    let step (p : t) (q : t) (v : {v : t | n * p <= n * v}) : {u : unit | p <= v} = Point_laws.scaled n v p in
    let _ : {u : unit | n * (most e.a.x e.b.x + r) = n * most e.a.x e.b.x + far && n * (least e.a.x e.b.x - r) = n * least e.a.x e.b.x - far
        && n * (most e.a.y e.b.y + r) = n * most e.a.y e.b.y + far && n * (least e.a.y e.b.y - r) = n * least e.a.y e.b.y - far} = () in
    step q.west 0Z (most e.a.x e.b.x + r); step (least e.a.x e.b.x - r) 0Z q.east; step q.south 0Z (most e.a.y e.b.y + r); step (least e.a.y e.b.y - r) 0Z q.north
type right_test = {t_ : test | match t_ with Enter -> true | Reach r -> 0Z <= r}
let rec (near_rows_same @ total) (test : right_test) (l : edge list) (low : t) (high : t) (q : {q : Point_laws.wide | low <= q.south && q.north <= high}) :
    {u : unit | any_hit test (near_rows l (low - margin test) (high + margin test)) q === any_hit test l q} =
  let m = margin test in near_rows_def l (low - m) (high + m); any_hit_def test l q;
  match l with [] -> () | e :: rest ->
    near_rows_same test rest low high q; any_hit_def test (e :: near_rows rest (low - m) (high + m)) q; apart_def e.a.y e.b.y (low - m) (high + m); least_def e.a.y e.b.y; most_def e.a.y e.b.y;
    if hit test e q then hit_is_near test e q else ()
let rec (near_cols_same @ total) (test : right_test) (l : edge list) (low : t) (high : t) (q : {q : Point_laws.wide | low <= q.west && q.east <= high}) :
    {u : unit | any_hit test (near_cols l (low - margin test) (high + margin test)) q === any_hit test l q} =
  let m = margin test in near_cols_def l (low - m) (high + m); any_hit_def test l q;
  match l with [] -> () | e :: rest ->
    near_cols_same test rest low high q; any_hit_def test (e :: near_cols rest (low - m) (high + m)) q; apart_def e.a.x e.b.x (low - m) (high + m); least_def e.a.x e.b.x; most_def e.a.x e.b.x;
    if hit test e q then hit_is_near test e q else ()

(* The first end of an edge is at most the reach away from every point of a large box: then the edge is near every square in it. *)
let[@def] farther (a : t) (low : t) (high : t) : t = most (most (a - low) (low - a)) (most (a - high) (high - a))
let[@def] covers (test : test) (e : edge) (q : box) : bool =
  match test with Enter -> false | Reach r -> let u = farther e.a.x q.west q.east in u <= r && (let v = farther e.a.y q.south q.north in v <= r && square u + square v <= square r)
let[@def] rec some_covers (test : test) (l : edge list) (q : box) : bool = match l with [] -> false | e :: rest -> covers test e q || some_covers test rest q
let[@def transparent] part_of_box (s : box) (q : box) : bool = q.west <= s.west && s.east <= q.east && q.south <= s.south && s.north <= q.north
let (covered @ total) (test : right_test) (e : edge) (q : {q : box | covers test e q}) (s : {s : Point_laws.wide | part_of_box s q}) : {u : unit | hit test e s} =
  covers_def test e q; hit_def test e s;
  match test with Enter -> () | Reach r ->
    let u = farther e.a.x q.west q.east in let v = farther e.a.y q.south q.north in farther_def e.a.x q.west q.east; farther_def e.a.y q.south q.north;
    let m (p : t) (q : t) : {u : unit | p <= most p q && q <= most p q && (most p q = p || most p q = q)} = most_def p q in
    m (e.a.x - q.west) (q.west - e.a.x); m (e.a.x - q.east) (q.east - e.a.x); m (most (e.a.x - q.west) (q.west - e.a.x)) (most (e.a.x - q.east) (q.east - e.a.x));
    m (e.a.y - q.south) (q.south - e.a.y); m (e.a.y - q.north) (q.north - e.a.y); m (most (e.a.y - q.south) (q.south - e.a.y)) (most (e.a.y - q.north) (q.north - e.a.y));
    Distance_laws.squares (s.west - e.a.x) u; Distance_laws.squares (s.south - e.a.y) v; Point_laws.in_box_def s 1Z s.west s.south; Distance_laws.near_by e r s 0Z 1Z s.west s.south
let rec (all_covered @ total) (test : right_test) (l : edge list) (q : {q : box | some_covers test l q}) (s : {s : Point_laws.wide | part_of_box s q}) : {u : unit | any_hit test l s} =
  some_covers_def test l q; any_hit_def test l s; match l with [] -> () | e :: rest -> if covers test e q then covered test e q s else all_covered test rest q s

(* {1 One row, from column [a] up to and without [b]}  Rows and columns are counted from those of the frame. *)

let[@def] block (g : grid) (r : t) (r2 : t) (c : t) (c2 : t) : box = { west = g.x0 + c * g.side; east = g.x0 + c2 * g.side; south = g.y0 - r2 * g.side; north = g.y0 - r * g.side }
let[@def] in_cols (f : frame) (s : state) (r : t) (c : t) (c2 : t) : state =
  let x1 = cx f.g c in let x2 = cx f.g (c2 - 1Z) in let y = cy f.g r in let q = block f.g r (r + 1Z) c c2 in let m = margin f.test in
  let hits = near_cols s.hits (q.west - m) (q.east + m) in let own = col_pieces s.own y x1 x2 in let later = col_pieces s.later y x1 x2 in
  if some_covers f.test hits q then { own = [ { odd = true; edges = [] } ]; hits = []; later } else { own; hits; later }
let (along_side @ total) (f : good) (a : t) (b : {b : t | a <= b}) : {u : unit | a * f.g.side <= b * f.g.side} = Point_laws.product (b - a) f.g.side
let (in_cols_same @ total) (f : good) (s : state) (r : t) (a : t) (b : t) (c : {c : t | a <= c && c < b}) : {u : unit | holds f (in_cols f s r a b) r c === holds f s r c} =
  let g = f.g in let q = block g r (r + 1Z) a b in let x1 = cx g a in let x2 = cx g (b - 1Z) in let y = cy g r in let p = pixel g r c in let m = margin f.test in
  in_cols_def f s r a b; holds_def f s r c; holds_def f (in_cols f s r a b) r c; block_def g r (r + 1Z) a b; pixel_def g r c;
  along_side f a c; along_side f c (b - 1Z); along_side f (c + 1Z) b;
  col_pieces_same s.own y x1 x2 (cx g c); col_pieces_same s.later y x1 x2 (cx g c); near_cols_same f.test s.hits q.west q.east p;
  let hits = near_cols s.hits (q.west - m) (q.east + m) in
  if some_covers f.test hits q then begin all_covered f.test hits q p; any_in_def [ { odd = true; edges = [] } ] (cx g c) y; odd_crossed_def [] (cx g c) y; any_in_def [] (cx g c) y; any_hit_def f.test [] p end else ()

type verdict = Out | In | Open
let[@def] verdict (s : state) : verdict =
  if some_whole s.later then Out else match s.own, s.hits with [], [] -> Out | _ -> (match s.later with [] when some_whole s.own -> In | _ -> Open)
let (verdict_right @ total) (f : frame) (s : state) (r : t) (c : t) : {u : unit | match verdict s with Out -> not (holds f s r c) | In -> holds f s r c | Open -> true} =
  verdict_def s; holds_def f s r c; let x = cx f.g c in let y = cy f.g r in any_in_def [] x y; any_hit_def f.test [] (pixel f.g r c);
  if some_whole s.later then whole_in s.later x y else if some_whole s.own then whole_in s.own x y else ()

(* The places of row [i] from column [a] to [b] when each is like [b_]. *)
let rec (alike @ total) (f : good) (s : state) (i : t) (a : {a : t | 0Z <= a}) (b : {b : t | b <= f.wide}) (all : {all : bool | match verdict s with Out -> all === false | In -> all === true | Open -> false}) (rest : t list) :
    {u : unit | fill f.bits all (i * f.wide + a) (i * f.wide + b) rest === out f s (i * f.wide + a) (i * f.wide + b) rest} =
  let p = i * f.wide in let last = p + b - 1Z in
  fill_def f.bits all (p + a) (p + b) rest;
  if a < b then begin
    place_is f.wide i (b - 1Z); verdict_right f s (f.row + i) (f.col + b - 1Z); let next = put f.bits all last rest in
    alike f s i a (b - 1Z) all next; split_at f s (p + a) last (p + b) rest; out_def f s last (p + b) rest; out_def f s (p + b) (p + b) rest
  end else out_def f s (p + a) (p + b) rest
[@@decreases if a < b then b - a else 0Z]
let rec (cols_same @ total) (f : good) (s : state) (i : t) (a : {a : t | 0Z <= a}) (b : {b : t | b <= f.wide}) (j : {j : t | a <= j}) (rest : t list) :
    {u : unit | let s2 = in_cols f s (f.row + i) (f.col + a) (f.col + b) in out f s2 (i * f.wide + j) (i * f.wide + b) rest === out f s (i * f.wide + j) (i * f.wide + b) rest} =
  let s2 = in_cols f s (f.row + i) (f.col + a) (f.col + b) in let p = i * f.wide in out_def f s (p + j) (p + b) rest; out_def f s2 (p + j) (p + b) rest;
  if j < b then begin place_is f.wide i j; in_cols_same f s (f.row + i) (f.col + a) (f.col + b) (f.col + j); cols_same f s i a b (j + 1Z) rest end else ()
[@@decreases if j < b then b - j else 0Z]

let rec (cols @ total) (f : good) (s : state) (i : t) (a : {a : t | 0Z <= a}) (b : {b : t | a <= b && b <= f.wide}) (rest : t list) : {r : t list | r === out f s (i * f.wide + a) (i * f.wide + b) rest} =
  let p = i * f.wide in
  if b <= a then begin ghost_ (out_def f s (p + a) (p + b) rest); rest end
  else begin
    let s2 = in_cols f s (f.row + i) (f.col + a) (f.col + b) in ghost_ (cols_same f s i a b a rest);
    match verdict s2 with
    | Out -> ghost_ (alike f s2 i a b false rest); if f.bits then fill true false (p + a) (p + b) rest else begin ghost_ (none_put (p + a) (p + b) rest); rest end
    | In -> ghost_ (alike f s2 i a b true rest); fill f.bits true (p + a) (p + b) rest
    | Open ->
      if b = a + 1Z then begin
        ghost_ (place_is f.wide i a; out_def f s2 (p + a) (p + b) rest; out_def f s2 (p + b) (p + b) rest); put f.bits (holds f s2 (f.row + i) (f.col + a)) (p + a) rest end
      else begin
        let m = (a + b) / 2Z in ghost_ (split_at f s2 (p + a) (p + m) (p + b) rest);
        let right = cols f s2 i m b rest in cols f s2 i a m right
      end
  end
[@@decreases b - a]

(* {1 Rows [a] up to and without [b]} *)

let[@def] in_rows (f : frame) (s : state) (r : t) (r2 : t) : state =
  let g = f.g in let low = cy g (r2 - 1Z) in let high = cy g r in let m = margin f.test in
  { own = row_pieces s.own low high; hits = near_rows s.hits (g.y0 - r2 * g.side - m) (g.y0 - r * g.side + m); later = row_pieces s.later low high }
let (in_rows_same @ total) (f : good) (s : state) (a : t) (b : t) (r : {r : t | a <= r && r < b}) (c : t) : {u : unit | holds f (in_rows f s a b) r c === holds f s r c} =
  let g = f.g in let low = cy g (b - 1Z) in let high = cy g a in in_rows_def f s a b; holds_def f s r c; holds_def f (in_rows f s a b) r c; pixel_def g r c;
  along_side f a r; along_side f r (b - 1Z); along_side f (r + 1Z) b;
  row_pieces_same s.own low high (cx g c) (cy g r); row_pieces_same s.later low high (cx g c) (cy g r); near_rows_same f.test s.hits (g.y0 - b * g.side) (g.y0 - a * g.side) (pixel g r c)
let rec (rows_same @ total) (f : good) (s : state) (a : {a : t | 0Z <= a}) (b : {b : t | a <= b}) (p : {p : t | a * f.wide <= p}) (rest : t list) :
    {u : unit | let s2 = in_rows f s (f.row + a) (f.row + b) in out f s2 p (b * f.wide) rest === out f s p (b * f.wide) rest} =
  let s2 = in_rows f s (f.row + a) (f.row + b) in let w = f.wide in out_def f s p (b * w) rest; out_def f s2 p (b * w) rest;
  if p < b * w then begin
    let i = p / w in let _ : {u : unit | p = i * w + p mod w && 0Z <= p mod w && p mod w < w} = () in
    (if i < a then Point_laws.product (a - 1Z - i) w else ()); (if b <= i then Point_laws.product (i - b) w else ());
    in_rows_same f s (f.row + a) (f.row + b) (f.row + i) (f.col + p mod w); rows_same f s a b (p + 1Z) rest end else ()
[@@decreases if p < b * f.wide then b * f.wide - p else 0Z]
let rec (all_out @ total) (f : good) (s : {s : state | verdict s === Out}) (p : t) (stop : t) (rest : t list) : {u : unit | fill f.bits false p stop rest === out f s p stop rest} =
  fill_def f.bits false p stop rest;
  if p < stop then begin
    let last = stop - 1Z in let next = put f.bits false last rest in verdict_right f s (f.row + last / f.wide) (f.col + last mod f.wide);
    all_out f s p last next; split_at f s p last stop rest; out_def f s last stop rest; out_def f s stop stop rest end
  else out_def f s p stop rest
[@@decreases if p < stop then stop - p else 0Z]

let rec (rows @ total) (f : good) (s : state) (a : {a : t | 0Z <= a}) (b : {b : t | a <= b}) (rest : t list) : {r : t list | r === out f s (a * f.wide) (b * f.wide) rest} =
  let w = f.wide in
  if b <= a then begin ghost_ (out_def f s (a * w) (b * w) rest); rest end
  else begin
    let s2 = in_rows f s (f.row + a) (f.row + b) in ghost_ (rows_same f s a b (a * w) rest);
    match verdict s2 with
    | Out -> ghost_ (all_out f s2 (a * w) (b * w) rest); if f.bits then fill true false (a * w) (b * w) rest else begin ghost_ (none_put (a * w) (b * w) rest); rest end
    | _ ->
      if b = a + 1Z then begin let _ : {u : unit | b * w = a * w + w} = () in cols f s2 a 0Z w rest end
      else begin
        let m = (a + b) / 2Z in ghost_ (Point_laws.product (m - a) w; Point_laws.product (b - m) w; split_at f s2 (a * w) (m * w) (b * w) rest);
        let below = rows f s2 m b rest in rows f s2 a m below
      end
  end
[@@decreases b - a]
(* All places from 0 on. *)
let (all_rows @ total) (f : good) (s : state) (down : {n : t | 0Z <= n}) (rest : t list) : {r : t list | r === out f s 0Z (down * f.wide) rest} = rows f s 0Z down rest
