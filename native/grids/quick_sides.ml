(* Section 2: the cells of an outline and a square from the sides near the square alone. The sides of the outline are listed once, and those that pass a row of
   the grid once for the row. Proved to give the cells of the definition. *)
open Bigint
open Outline_spec
open Cell_spec
open Grid_spec

(* {1 One list behind the other} *)

let[@def] rec both_lists (k : side list) (l : side list) : side list = match k with [] -> l | e :: rest -> e :: both_lists rest l
let rec (three_lists @ total) (a : side list) (b : side list) (c : side list) : {u : unit | both_lists (both_lists a b) c === both_lists a (both_lists b c)} =
  both_lists_def a b; both_lists_def a (both_lists b c); both_lists_def (both_lists a b) c; match a with [] -> () | _ :: rest -> three_lists rest b c
let rec (sides_behind @ total) (p : t) (l : edge list) (m : side list) (more : side list) : {u : unit | sides_of p l (both_lists m more) === both_lists (sides_of p l m) more} =
  sides_of_def p l m; sides_of_def p l (both_lists m more);
  match l with [] -> () | e :: rest ->
    sides_behind p rest m more; let k = sides_of p rest m in both_lists_def (upright p e.a e.b :: k) more; both_lists_def (upright p e.b e.a :: k) more
let rec (part_behind @ total) (p : t) (l : part) (m : side list) (more : side list) : {u : unit | part_sides p l (both_lists m more) === both_lists (part_sides p l m) more} =
  part_sides_def p l m; part_sides_def p l (both_lists m more); match l with [] -> () | g :: rest -> part_behind p rest m more; sides_behind p (ring_edges g) (part_sides p rest m) more
let rec (outline_behind @ total) (p : t) (by : t) (o : outline) (more : side list) : {u : unit | outline_sides p by o more === both_lists (outline_sides p by o []) more} =
  outline_sides_def p by o []; outline_sides_def p by o more; both_lists_def [] more; match o with [] -> () | g :: rest -> outline_behind (p + by) by rest more; part_behind p g (outline_sides (p + by) by rest []) more

(* {1 Sides that pass a strip} *)

let rec (passing_both @ total) (b : t) (t_ : t) (k : side list) (l : side list) : {u : unit | passing b t_ (both_lists k l) === both_lists (passing b t_ k) (passing b t_ l)} =
  both_lists_def k l; passing_def b t_ k; passing_def b t_ (both_lists k l); match k with [] -> both_lists_def [] (passing b t_ l) | e :: rest -> passing_both b t_ rest l; both_lists_def (e :: passing b t_ rest) (passing b t_ l)
let rec (passing_twice @ total) (low : t) (high : t) (b : {b : t | low <= b}) (t_ : {t_ : t | t_ <= high}) (k : side list) : {u : unit | passing b t_ (passing low high k) === passing b t_ k} =
  passing_def low high k; passing_def b t_ k; passing_def b t_ (passing low high k); match k with [] -> () | e :: rest -> passing_twice low high b t_ rest
let (passing_same @ total) (low : t) (high : t) (b : {b : t | low <= b}) (t_ : {t_ : t | t_ <= high}) (k : side list) (l : side list) :
    {u : unit | passing b t_ (both_lists (passing low high k) l) === passing b t_ (both_lists k l)} = passing_both b t_ k l; passing_both b t_ (passing low high k) l; passing_twice low high b t_ k
let rec (strips_same @ total) (low : t) (high : t) (k : side list) (l : side list) (u : t) (b : {b : t | low <= b}) (t_ : {t_ : t | t_ <= high}) :
    {w : unit | strips (both_lists (passing low high k) l) u b t_ === strips (both_lists k l) u b t_} =
  let near = both_lists (passing low high k) l in let all = both_lists k l in strips_def near u b t_; strips_def all u b t_;
  if 0Z < u && b < t_ then begin let next = if t_ < b + u then t_ else b + u in passing_same low high b next k l; strips_same low high k l u next t_; strip_def near b next (strips near u next t_); strip_def all b next (strips all u next t_) end else ()
[@@decreases if b < t_ then t_ - b else 0Z]

(* {1 The two upright sides of a square} *)

let (square_sides @ total) (q : box) : {l : side list | l === outline_sides (-1Z) (-1Z) (box_outline q) [] && (q.north <= q.south || (match l with f :: rest -> q.south = lowest f.low rest && q.north = highest f.high rest | [] -> false))} =
  let c1 = { x = q.west; y = q.south } in let c2 = { x = q.east; y = q.south } in let c3 = { x = q.east; y = q.north } in let c4 = { x = q.west; y = q.north } in
  ghost_ (box_outline_def q; outline_sides_def (-1Z) (-1Z) (box_outline q) []; outline_sides_def (-2Z) (-1Z) [] []; part_sides_def (-1Z) [ [ c1; c2; c3; c4 ] ] []; part_sides_def (-1Z) [] []; ring_edges_def [ c1; c2; c3; c4 ];
    path_def c1 c1 [ c2; c3; c4 ]; path_def c1 c2 [ c3; c4 ]; path_def c1 c3 [ c4 ]; path_def c1 c4 []; let e1 = { a = c1; b = c2 } in let e2 = { a = c2; b = c3 } in let e3 = { a = c3; b = c4 } in let e4 = { a = c4; b = c1 } in
    sides_of_def (-1Z) [ e1; e2; e3; e4 ] []; sides_of_def (-1Z) [ e2; e3; e4 ] []; sides_of_def (-1Z) [ e3; e4 ] []; sides_of_def (-1Z) [ e4 ] []; sides_of_def (-1Z) [] []);
  if q.south < q.north then begin
    let s = upright (-1Z) c2 c3 in let r = upright (-1Z) c1 c4 in ghost_ (upright_def (-1Z) c2 c3; upright_def (-1Z) c1 c4; lowest_def s.low [ r ]; lowest_def s.low []; highest_def s.high [ r ]; highest_def s.high []; least_def r.low s.low; most_def r.high s.high); [ s; r ] end
  else outline_sides (-1Z) (-1Z) (box_outline q) []

(* {1 Cells} *)

(* The sides of an outline, with the height where they begin and the height where they end. *)
type sided = { all_sides : side list; begin_at : t; end_at : t }
let (sided_of @ total) (o : outline) : {s : sided | s.all_sides === outline_sides 0Z 1Z o [] && (match s.all_sides with [] -> true | e :: rest -> s.begin_at = lowest e.low rest && s.end_at = highest e.high rest)} =
  let l = outline_sides 0Z 1Z o [] in match l with [] -> { all_sides = l; begin_at = 0Z; end_at = 0Z } | e :: rest -> { all_sides = l; begin_at = lowest e.low rest; end_at = highest e.high rest }
let (quick_cells @ total) (o : outline @ ghost) (s : {s : sided | s.all_sides === outline_sides 0Z 1Z o [] && (match s.all_sides with [] -> true | e :: rest -> s.begin_at = lowest e.low rest && s.end_at = highest e.high rest)})
    (q : {q : box | q.south < q.north}) (near : {l : side list | l === passing q.south q.north s.all_sides}) : {l : cell list | l === cells_of_both o (box_outline q)} =
  let m = square_sides q in ghost_ (cells_of_both_def o (box_outline q); outline_behind 0Z 1Z o m);
  match s.all_sides with [] -> [] | _ :: _ ->
    let bottom = most s.begin_at q.south in let top = least s.end_at q.north in ghost_ (most_def s.begin_at q.south; least_def s.end_at q.north; passing_same q.south q.north bottom top s.all_sides m);
    let all = both_lists near m in let u = strip_height (passing bottom top all) bottom top in ghost_ (strips_same q.south q.north s.all_sides m u bottom top); strips all u bottom top
