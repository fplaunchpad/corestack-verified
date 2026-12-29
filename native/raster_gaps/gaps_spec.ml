(* The gaps of a raster, section 2 of rule_8.md. This is the definition, and also the code.

   The rows are gone through once, from the top down and up again. On the way down [seen] has for each column the last valid cell, and on the way up the
   first one below. In a row each side of a gap has a pile of these cells, the nearest column on top. A cell that is no nearer to the row than one between
   it and the gap is nearer to no gap, so it is taken off the pile. *)
open Bigint
open Word_spec

(* A raster of [wide] columns and [high] rows. No [reach] is the word [size]. [tie] is 0 for mean, 1 for column and 2 for row. *)
type asked = { low : t; reach : t option; tie : t; a : t; b : t; wide : t; high : t }

(* {1 The cells of one row} *)

(* A valid cell in a column: its row and its value. *)
type cell = { y : t; v : t }
(* A gap is None, whatever its word is. *)
let[@def] valid_in (low : t) (w : word) : t option = match w with Word (Some v) -> if low <= v then Some v else None | _ -> None
type taken = { row : t option list; behind : word list }
let[@def] rec take_row (low : t) (n : t) (l : word list) : taken =
  if n <= 0Z then { row = []; behind = l } else match l with [] -> { row = []; behind = [] } | w :: r -> let g = take_row low (n - 1Z) r in { row = valid_in low w :: g.row; behind = g.behind }
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec blanks (n : t) : cell option list = if n <= 0Z then [] else None :: blanks (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]
(* The row [y] has been passed. *)
let[@def] rec renew (y : t) (row : t option list) (seen : cell option list) : cell option list =
  match row, seen with c :: row, s :: seen -> (match c with Some v -> Some { y; v } | None -> s) :: renew y row seen | _ -> []

(* {1 The piles}  A cell in column [x] with the value [w], and the square of its distance to the row. *)

type piled = { x : t; deep : t; w : t }
let[@def] rec drop (deep : t) (pile : piled list) : piled list = match pile with [] -> [] | e :: r -> if deep <= e.deep then drop deep r else pile
let[@def] push (x : t) (j : t) (c : cell option) (pile : piled list) : piled list =
  match c with None -> pile | Some c -> let d = c.y - j in let deep = d * d in { x; deep; w = c.v } :: drop deep pile

(* {1 The nearest cells of a quarter}  The smallest squared distance so far, and the value [top] / [many] of the cells that have it. *)

type best = { n : t; top : t; many : t }
let[@def] with_cell (tie : t) (d : t) (v : t) (p : best) : best =
  if d < p.n then { n = d; top = v; many = 1Z }
  else if d = p.n then (if tie = 0Z then { n = d; top = p.top + v; many = p.many + 1Z } else if tie = 1Z then p else { n = d; top = v; many = 1Z })
  else p
(* The columns come from the nearest on, so the search ends at one that is too far away by itself. *)
let[@def] rec search (tie : t) (i : t) (pile : piled list) (p : best) : best =
  match pile with [] -> p | e :: r -> let d = e.x - i in let s = d * d in if p.n < s then p else search tie i r (with_cell tie (s + e.deep) e.w p)
(* An empty quarter has 0 for [top] and [many], and 1 for [n]. *)
let[@def] nearest_in (tie : t) (far : t) (i : t) (pile : piled list) : best =
  let p = search tie i pile { n = far + 1Z; top = 0Z; many = 0Z } in if far < p.n then { n = 1Z; top = 0Z; many = 0Z } else p

(* {1 The value of a gap} *)

type four = { p1 : best; p2 : best; p3 : best; p4 : best }
let[@def] reached (a : t) (b : t) (f : four) (k : t) : bool =
  Root_plain.reaches a b k f.p1.top f.p1.many f.p1.n f.p2.top f.p2.many f.p2.n f.p3.top f.p3.many f.p3.n f.p4.top f.p4.many f.p4.n
(* The largest number that is reached, between [lo], which is, and [hi], which is not. It begins at [guess] and goes on from there in growing steps. *)
let[@def] rec seek (a : t) (b : t) (f : four) (lo : t) (hi : t) (guess : t) (step : t) : t =
  if hi <= lo + 1Z then lo
  else
    let k = if lo < guess && guess < hi then guess else (lo + hi) / 2Z in
    if lo < k && k < hi then (if reached a b f k then seek a b f k hi (k + step) (2Z * step) else seek a b f lo k (k - step) (2Z * step)) else lo
[@@decreases if hi <= lo then 0Z else hi - lo]

(* {2 A first guess}  Nothing is proved about it. A bad one costs time only. *)

let[@def] weight (long : bool) (p : best) : t = if p.many = 0Z then 0Z else Guess_spec.weight long p.n
let[@def] share (p : best) (w : t) : t = if p.many = 1Z then p.top * w else p.top * w / p.many
let[@def] about (a : t) (b : t) (f : four) (long : bool) : t =
  let w1 = weight long f.p1 in let w2 = weight long f.p2 in let w3 = weight long f.p3 in let w4 = weight long f.p4 in
  Cell_spec.nearest (a * (share f.p1 w1 + share f.p2 w2 + share f.p3 w3 + share f.p4 w4)) (b * (w1 + w2 + w3 + w4))

let[@def] size_of (x : t) : t = if x < 0Z then 0Z - x else x
(* No value is further from 0 than this. *)
let[@def] widest (a : t) (f : four) : t = a * (size_of f.p1.top + size_of f.p2.top + size_of f.p3.top + size_of f.p4.top) + 1Z
let[@def] filled (a : t) (b : t) (f : four) : t = let m = widest a f in seek a b f (0Z - m) m (about a b f (1_000_000_000Z * b < m)) 1Z

(* {1 The answer}  Two numbers for each cell: its value and its mark. *)

let[@def] all_empty (f : four) : bool = f.p1.many = 0Z && f.p2.many = 0Z && f.p3.many = 0Z && f.p4.many = 0Z
let[@def] value_of (q : asked) (f : four) : t option = if all_empty f then None else Some (filled q.a q.b f)
let[@def] mark_of (f : four) : t = if all_empty f then 2Z else 1Z

(* From column [i] on. [ul] and [ll] are the piles of the columns in front of it, above and below. What comes back has the piles of the columns from [i] on. *)
type across = { ur : piled list; lr : piled list; told : t option list }
let[@def] rec over_row (q : asked) (far : t) (j : t) (i : t) (row : t option list) (up : cell option list) (down : cell option list) (ul : piled list) (ll : piled list) (later : t option list) : across =
  match row, up, down with
  | c :: row, u :: up, d :: down ->
    let ul = push i j u ul in let ll = push i j d ll in
    let r = over_row q far j (i + 1Z) row up down ul ll later in
    let told =
      match c with
      | Some v -> Some (Cell_spec.nearest (v * q.a) q.b) :: Some 0Z :: r.told
      | None ->
        let f = { p1 = nearest_in q.tie far i ul; p2 = nearest_in q.tie far i ll; p3 = nearest_in q.tie far i r.ur; p4 = nearest_in q.tie far i r.lr } in
        value_of q f :: Some (mark_of f) :: r.told in
    { ur = push i j u r.ur; lr = push i j d r.lr; told }
  | _ -> { ur = []; lr = []; told = later }

(* From row [j] on, whose words begin [l]. [seen] is from the rows above, and [below] from row [j] on. *)
type downward = { below : cell option list; answer : t option list }
let[@def] rec over_rows (q : asked) (far : t) (j : t) (seen : cell option list) (l : word list) : downward =
  if q.high <= j then { below = blanks q.wide; answer = [] }
  else
    let g = take_row q.low q.wide l in let up = renew j g.row seen in let r = over_rows q far (j + 1Z) up g.behind in
    { below = renew j g.row r.below; answer = (over_row q far j 0Z g.row up r.below [] [] r.answer).told }
[@@decreases if q.high <= j then 0Z else q.high - j]
(* The square of the reach. *)
let[@def] far_of (q : asked) : t = let r = match q.reach with Some r -> r | None -> if q.wide < q.high then q.high else q.wide in r * r
let[@def] figures (q : asked) (l : word list) : t option list = (over_rows q (far_of q) 0Z (blanks q.wide) l).answer
