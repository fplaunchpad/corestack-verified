(* What stands between the numbers of a question and the shape that the laws of the edges speak of, when a question is refused, and how the figures of the edges are written: in other words
   than those of the definition. *)
open Bigint

(* {1 The shape has every part, ring and corner of the question, in their order}  The way back from the shape gives the outline that was read. *)

let[@def] rec ring_back (r : In_shapes__Shape_spec.ring) : Land_spec.ring = match r with [] -> [] | c :: s -> { Area_spec.x = c.In_shapes__Shape_spec.x; y = c.In_shapes__Shape_spec.y } :: ring_back s
let[@def] rec part_back (p : In_shapes__Shape_spec.part) : Land_spec.part = match p with [] -> [] | r :: s -> ring_back r :: part_back s
let[@def] rec shape_back (o : In_shapes__Shape_spec.outline) : Land_spec.outline = match o with [] -> [] | p :: s -> part_back p :: shape_back s
let rec (ring_kept @ total) (r : Land_spec.ring) : {u : unit | ring_back (Question_spec.ring_of r) === r} = Question_spec.ring_of_def r; ring_back_def (Question_spec.ring_of r); match r with [] -> () | c :: s -> Question_spec.corner_of_def c; ring_kept s
let rec (part_kept @ total) (p : Land_spec.part) : {u : unit | part_back (Question_spec.part_of p) === p} = Question_spec.part_of_def p; part_back_def (Question_spec.part_of p); match p with [] -> () | r :: s -> ring_kept r; part_kept s
let rec (shape_kept @ total) (o : Land_spec.outline) : {u : unit | shape_back (Question_spec.shape_of o) === o} = Question_spec.shape_of_def o; shape_back_def (Question_spec.shape_of o); match o with [] -> () | p :: s -> part_kept p; shape_kept s
let (ways_are @ total) (u : unit) : {u : unit | Question_spec.fill_of 0Z === In_shapes__Shape_spec.Odd && Question_spec.fill_of 1Z === In_shapes__Shape_spec.Round && Question_spec.fill_of 2Z === In_shapes__Shape_spec.Side} = Question_spec.fill_of_def 0Z; Question_spec.fill_of_def 1Z; Question_spec.fill_of_def 2Z

(* {1 Every corner begins an edge}  A ring has as many edges as corners. *)

let[@def] rec corners_in (r : In_shapes__Shape_spec.ring) : t = match r with [] -> 0Z | _ :: s -> corners_in s + 1Z
let[@def] rec edges_in (l : In_shapes__Shape_spec.edge list) : t = match l with [] -> 0Z | _ :: s -> edges_in s + 1Z
let rec (path_long @ total) (f : In_shapes__Shape_spec.corner) (c : In_shapes__Shape_spec.corner) (r : In_shapes__Shape_spec.ring) : {u : unit | edges_in (In_shapes__Shape_spec.path f c r) = corners_in r + 1Z} =
  In_shapes__Shape_spec.path_def f c r; corners_in_def r; edges_in_def (In_shapes__Shape_spec.path f c r); let none : In_shapes__Shape_spec.edge list = [] in edges_in_def none; match r with [] -> () | d :: s -> path_long f d s
let (edges_as_corners @ total) (r : In_shapes__Shape_spec.ring) : {u : unit | edges_in (In_shapes__Shape_spec.ring_edges r) = corners_in r} =
  In_shapes__Shape_spec.ring_edges_def r; corners_in_def r; edges_in_def (In_shapes__Shape_spec.ring_edges r); match r with [] -> () | c :: s -> path_long c c s

(* {1 Parts on their own}  With odd and round a point is in the outline when it is in one of the parts alone. With side a part that has the point alone never takes it away. *)

let (odd_part_alone @ total) (p : In_shapes__Shape_spec.part) (o : In_shapes__Shape_spec.outline) (x : t) (y : t) : {u : unit | In_shapes__Shape_spec.is_filled In_shapes__Shape_spec.Odd (p :: o) x y === (In_shapes__Shape_spec.is_filled In_shapes__Shape_spec.Odd [ p ] x y || In_shapes__Shape_spec.is_filled In_shapes__Shape_spec.Odd o x y)} =
  let l = p :: o in let k : In_shapes__Shape_spec.outline = [ p ] in let none : In_shapes__Shape_spec.outline = [] in In_shapes__Shape_spec.is_filled_def In_shapes__Shape_spec.Odd l x y; In_shapes__Shape_spec.is_filled_def In_shapes__Shape_spec.Odd k x y; In_shapes__Shape_spec.is_filled_def In_shapes__Shape_spec.Odd o x y; In_shapes__Shape_spec.in_outline_def l x y; In_shapes__Shape_spec.in_outline_def k x y; In_shapes__Shape_spec.in_outline_def none x y
let (round_part_alone @ total) (p : In_shapes__Shape_spec.part) (o : In_shapes__Shape_spec.outline) (x : t) (y : t) : {u : unit | In_shapes__Shape_spec.is_filled In_shapes__Shape_spec.Round (p :: o) x y === (In_shapes__Shape_spec.is_filled In_shapes__Shape_spec.Round [ p ] x y || In_shapes__Shape_spec.is_filled In_shapes__Shape_spec.Round o x y)} =
  let l = p :: o in let k : In_shapes__Shape_spec.outline = [ p ] in let none : In_shapes__Shape_spec.outline = [] in In_shapes__Shape_spec.is_filled_def In_shapes__Shape_spec.Round l x y; In_shapes__Shape_spec.is_filled_def In_shapes__Shape_spec.Round k x y; In_shapes__Shape_spec.is_filled_def In_shapes__Shape_spec.Round o x y; In_shapes__Shape_spec.in_round_def l x y; In_shapes__Shape_spec.in_round_def k x y; In_shapes__Shape_spec.in_round_def none x y
let (side_part_adds @ total) (p : In_shapes__Shape_spec.part) (o : In_shapes__Shape_spec.outline) (x : t) (y : t) :
    {u : unit | let one = In_shapes__Shape_spec.is_filled In_shapes__Shape_spec.Side [ p ] x y in let rest = In_shapes__Shape_spec.is_filled In_shapes__Shape_spec.Side o x y in let all = In_shapes__Shape_spec.is_filled In_shapes__Shape_spec.Side (p :: o) x y in (not (one && rest) || all) && (one || rest || not all)} =
  let l = p :: o in let k : In_shapes__Shape_spec.outline = [ p ] in let none : In_shapes__Shape_spec.outline = [] in In_shapes__Shape_spec.is_filled_def In_shapes__Shape_spec.Side l x y; In_shapes__Shape_spec.is_filled_def In_shapes__Shape_spec.Side k x y; In_shapes__Shape_spec.is_filled_def In_shapes__Shape_spec.Side o x y; In_shapes__Shape_spec.side_sum_def l x y; In_shapes__Shape_spec.side_sum_def k x y; In_shapes__Shape_spec.side_sum_def none x y
(* A plain ring without holes: with round it has the points that it goes round, however often. *)
let (round_one_ring @ total) (r : In_shapes__Shape_spec.ring) (x : t) (y : t) : {u : unit | In_shapes__Shape_spec.is_filled In_shapes__Shape_spec.Round [ [ r ] ] x y === not (In_shapes__Shape_spec.turns (In_shapes__Shape_spec.ring_edges r) x y = 0Z)} =
  let p : In_shapes__Shape_spec.part = [ r ] in let o : In_shapes__Shape_spec.outline = [ p ] in let none : In_shapes__Shape_spec.outline = [] in let no : In_shapes__Shape_spec.part = [] in In_shapes__Shape_spec.is_filled_def In_shapes__Shape_spec.Round o x y; In_shapes__Shape_spec.in_round_def o x y; In_shapes__Shape_spec.in_round_def none x y; In_shapes__Shape_spec.still_def no x y

(* {1 When a question is refused}  The number of things is that of the parts, of the rings and of the corners. *)

let[@def] rec rings_of (p : Land_spec.part) : t = match p with [] -> 0Z | _ :: s -> rings_of s + 1Z
let[@def] rec long (r : Land_spec.ring) : t = match r with [] -> 0Z | _ :: s -> long s + 1Z
let[@def] rec corners_of (p : Land_spec.part) : t = match p with [] -> 0Z | r :: s -> corners_of s + long r
type tally = { outlines : t; parts : t; rings : t; corners : t }
let[@def] rec tally_shape (o : Land_spec.outline) (k : tally) : tally = match o with [] -> k | p :: s -> tally_shape s { outlines = k.outlines; parts = k.parts + 1Z; rings = k.rings + rings_of p; corners = k.corners + corners_of p }
let[@def] rec tally_all (l : Land_spec.outline option list) (k : tally) : tally =
  match l with [] -> k | o :: s -> let k = { outlines = k.outlines + 1Z; parts = k.parts; rings = k.rings; corners = k.corners } in tally_all s (match o with None -> k | Some o -> tally_shape o k)
let rec (long_is @ total) (r : Land_spec.ring) : {u : unit | long r = Land_spec.many r} = long_def r; Land_spec.many_def r; match r with [] -> () | _ :: s -> long_is s
let rec (part_is @ total) (p : Land_spec.part) : {u : unit | rings_of p + corners_of p = Land_spec.part_size p} = rings_of_def p; corners_of_def p; Land_spec.part_size_def p; match p with [] -> () | r :: s -> long_is r; part_is s
let rec (shape_is @ total) (o : Land_spec.outline) (k : tally) : {u : unit | let m = tally_shape o k in m.parts + m.rings + m.corners = k.parts + k.rings + k.corners + Land_spec.land_size o && m.outlines = k.outlines} =
  tally_shape_def o k; Land_spec.land_size_def o; match o with [] -> () | p :: s -> part_is p; shape_is s { outlines = k.outlines; parts = k.parts + 1Z; rings = k.rings + rings_of p; corners = k.corners + corners_of p }
let rec (all_is @ total) (l : Land_spec.outline option list) (k : tally) : {u : unit | let m = tally_all l k in m.parts + m.rings + m.corners = k.parts + k.rings + k.corners + Rule_plain.things_in l && m.outlines = k.outlines + Land_spec.many l} =
  tally_all_def l k; Rule_plain.things_in_def l; Land_spec.many_def l;
  match l with [] -> () | o :: s -> let j = { outlines = k.outlines + 1Z; parts = k.parts; rings = k.rings; corners = k.corners } in (match o with None -> all_is s j | Some o -> shape_is o j; all_is s (tally_shape o j))
let[@def] tally_of (q : Asked_form.question) : tally = tally_all q.Asked_form.lands { outlines = 0Z; parts = 0Z; rings = 0Z; corners = 0Z }
let[@def] too_large (q : Asked_form.question) : bool = let k = tally_of q in 1_000_000Z < k.outlines || 100_000_000Z < k.parts + k.rings + k.corners

(* A corner by its numbers from 0 on: of the outline, of the part, of the ring, and its own. *)
type at = { o_ : t; p_ : t; r_ : t; c_ : t }
let[@def] rec ring_corner (r : Land_spec.ring) (i : t) : Area_spec.corner option = match r with [] -> None | c :: s -> if i = 0Z then Some c else ring_corner s (i - 1Z)
let[@def] rec part_corner (p : Land_spec.part) (j : t) (i : t) : Area_spec.corner option = match p with [] -> None | r :: s -> if j = 0Z then ring_corner r i else part_corner s (j - 1Z) i
let[@def] rec shape_corner (o : Land_spec.outline) (k : t) (j : t) (i : t) : Area_spec.corner option = match o with [] -> None | p :: s -> if k = 0Z then part_corner p j i else shape_corner s (k - 1Z) j i
let[@def] rec corner_at (l : Land_spec.outline option list) (a : at) : Area_spec.corner option =
  match l with [] -> None | o :: s -> if a.o_ = 0Z then (match o with None -> None | Some o -> shape_corner o a.p_ a.r_ a.c_) else corner_at s { o_ = a.o_ - 1Z; p_ = a.p_; r_ = a.r_; c_ = a.c_ }
let[@def] is_off (c : Area_spec.corner option) : bool =
  match c with None -> false | Some c -> 180_000_000_000_000_000Z < c.Area_spec.x || c.Area_spec.x < -180_000_000_000_000_000Z || 60_000_000_000_000_000Z < c.Area_spec.y || c.Area_spec.y < -60_000_000_000_000_000Z
let (off_is @ total) (c : Area_spec.corner) : {u : unit | is_off (Some c) === not (Land_spec.is_place c)} =
  is_off_def (Some c); Land_spec.is_place_def c; Land_spec.in__def (-180_000_000_000_000_000Z) c.Area_spec.x 180_000_000_000_000_000Z; Land_spec.in__def (-60_000_000_000_000_000Z) c.Area_spec.y 60_000_000_000_000_000Z
let rec (ring_on @ total) (r : {r : Land_spec.ring | Land_spec.ring_fits r}) (i : t) : {u : unit | not (is_off (ring_corner r i))} =
  Land_spec.ring_fits_def r; ring_corner_def r i; is_off_def None; match r with [] -> () | c :: s -> if i = 0Z then off_is c else ring_on s (i - 1Z)
let rec (part_on @ total) (p : {p : Land_spec.part | Land_spec.part_fits p}) (j : t) (i : t) : {u : unit | not (is_off (part_corner p j i))} =
  Land_spec.part_fits_def p; part_corner_def p j i; is_off_def None; match p with [] -> () | r :: s -> if j = 0Z then ring_on r i else part_on s (j - 1Z) i
let rec (shape_on @ total) (o : {o : Land_spec.outline | Land_spec.land_fits o}) (k : t) (j : t) (i : t) : {u : unit | not (is_off (shape_corner o k j i))} =
  Land_spec.land_fits_def o; shape_corner_def o k j i; is_off_def None; match o with [] -> () | p :: s -> if k = 0Z then part_on p j i else shape_on s (k - 1Z) j i
let rec (all_on @ total) (l : {l : Land_spec.outline option list | not (Rule_plain.some_outside l)}) (a : at) : {u : unit | not (is_off (corner_at l a))} =
  Rule_plain.some_outside_def l; corner_at_def l a; is_off_def None;
  match l with [] -> () | o :: s -> if a.o_ = 0Z then (match o with None -> () | Some o -> shape_on o a.p_ a.r_ a.c_) else all_on s { o_ = a.o_ - 1Z; p_ = a.p_; r_ = a.r_; c_ = a.c_ }
let rec (ring_off @ total) (r : {r : Land_spec.ring | not (Land_spec.ring_fits r)}) : {i : t | 0Z <= i && is_off (ring_corner r i)} =
  ghost_ (Land_spec.ring_fits_def r); match r with [] -> 0Z | c :: s -> if Land_spec.is_place c then (let i = ring_off s in ghost_ (ring_corner_def r (i + 1Z)); i + 1Z) else begin ghost_ (ring_corner_def r 0Z; off_is c); 0Z end
let rec (part_off @ total) (p : {p : Land_spec.part | not (Land_spec.part_fits p)}) : {a : at | 0Z <= a.r_ && is_off (part_corner p a.r_ a.c_)} =
  ghost_ (Land_spec.part_fits_def p); match p with [] -> { o_ = 0Z; p_ = 0Z; r_ = 0Z; c_ = 0Z }
  | r :: s -> if Land_spec.ring_fits r then (let a = part_off s in ghost_ (part_corner_def p (a.r_ + 1Z) a.c_); { o_ = 0Z; p_ = 0Z; r_ = a.r_ + 1Z; c_ = a.c_ }) else (let i = ring_off r in ghost_ (part_corner_def p 0Z i); { o_ = 0Z; p_ = 0Z; r_ = 0Z; c_ = i })
let rec (shape_off @ total) (o : {o : Land_spec.outline | not (Land_spec.land_fits o)}) : {a : at | 0Z <= a.p_ && is_off (shape_corner o a.p_ a.r_ a.c_)} =
  ghost_ (Land_spec.land_fits_def o); match o with [] -> { o_ = 0Z; p_ = 0Z; r_ = 0Z; c_ = 0Z }
  | p :: s -> if Land_spec.part_fits p then (let a = shape_off s in ghost_ (shape_corner_def o (a.p_ + 1Z) a.r_ a.c_); { o_ = 0Z; p_ = a.p_ + 1Z; r_ = a.r_; c_ = a.c_ }) else (let a = part_off p in ghost_ (shape_corner_def o 0Z a.r_ a.c_); { o_ = 0Z; p_ = 0Z; r_ = a.r_; c_ = a.c_ })
let rec (one_off @ total) (l : {l : Land_spec.outline option list | Rule_plain.some_outside l}) : {a : at | 0Z <= a.o_ && is_off (corner_at l a)} =
  ghost_ (Rule_plain.some_outside_def l); match l with [] -> { o_ = 0Z; p_ = 0Z; r_ = 0Z; c_ = 0Z }
  | o :: s ->
    let later (u : {u : unit | Rule_plain.some_outside s}) : {a : at | 0Z <= a.o_ && is_off (corner_at l a)} = ignore (u : unit); let a = one_off s in let b = { o_ = a.o_ + 1Z; p_ = a.p_; r_ = a.r_; c_ = a.c_ } in ghost_ (corner_at_def l b); b in
    (match o with None -> later () | Some g -> if Land_spec.land_fits g then later () else (let a = shape_off g in let b = { o_ = 0Z; p_ = a.p_; r_ = a.r_; c_ = a.c_ } in ghost_ (corner_at_def l b); b))

(* The first value of the answer to a question: 11, 12 or 13 when it is refused, and 0 when it is not. The last says it in both directions: a corner that is off refuses it, and when 13
   is the answer there is such a corner, which is given. *)
let[@def] bad_way (q : Asked_form.question) : bool = q.Asked_form.fill < 0Z || 2Z < q.Asked_form.fill
let (size_told @ total) (q : Asked_form.question) : {u : unit | too_large q === (1_000_000Z < Land_spec.many q.Asked_form.lands || 100_000_000Z < Rule_plain.things_in q.Asked_form.lands)} =
  too_large_def q; tally_of_def q; all_is q.Asked_form.lands { outlines = 0Z; parts = 0Z; rings = 0Z; corners = 0Z }
let (first_value @ total) (q : Asked_form.question) : {u : unit | Plain.out (Question_spec.reply (Asked_form.asked q)) 0Z === Some (Rule_plain.why_refused q)} =
  let a = Question_spec.reply (Asked_form.asked q) in Answer_laws.reply_is q; Rule_plain.right_for_def q a; let why = Rule_plain.why_refused q in Plain.alone_def a why; Plain.gives_def a 0Z why; Plain.gives_def a 0Z 0Z
let (refused_when @ total) (q : Asked_form.question) (a : at) :
    {u : unit | let v = Plain.out (Question_spec.reply (Asked_form.asked q)) 0Z in (v === Some 11Z) === bad_way q && (v === Some 12Z) === (not (bad_way q) && too_large q) && (not (is_off (corner_at q.Asked_form.lands a)) || not (v === Some 0Z)) && (v === Some 0Z || v === Some 11Z || v === Some 12Z || v === Some 13Z)} =
  first_value q; size_told q; bad_way_def q; Rule_plain.why_refused_def q; if Rule_plain.some_outside q.Asked_form.lands then () else all_on q.Asked_form.lands a
let (which_is_off @ total) (q : {q : Asked_form.question | Plain.out (Question_spec.reply (Asked_form.asked q)) 0Z === Some 13Z}) : {a : at | is_off (corner_at q.Asked_form.lands a)} =
  ghost_ (first_value q; Rule_plain.why_refused_def q); one_off q.Asked_form.lands

(* {1 How the numbers are written} *)

(* No whole number above 1 divides both numbers of a corner. *)
let (lowest_by_factors @ total) (f : {f : Area_spec.fraction | Edge_plain.is_lowest f}) (k : {k : t | 1Z < k}) (i : t) (j : t) : {u : unit | not (f.Area_spec.n = k * i && f.Area_spec.d = k * j)} =
  Edge_plain.is_lowest_def f;
  if f.Area_spec.n = k * i && f.Area_spec.d = k * j then begin
    let m = if i < 0Z then 0Z - i else i in let _ : {u : unit | 0Z <= m && 0Z < j && (if f.Area_spec.n < 0Z then 0Z - f.Area_spec.n else f.Area_spec.n) = k * m} = () in
    Lowest_laws.scaled_divisor k m j; let g = Area_spec.divisor m j in let _ : {u : unit | k * g = 1Z} = () in if 1Z <= g then (let _ : {u : unit | k <= k * g} = () in ()) else (let _ : {u : unit | k * g <= 0Z} = () in ()) end else ()
(* For two neighbours of the answer: the first corners are in order by the latitude, and with one latitude by the longitude, all by whole numbers. *)
let[@def] by_place (a : Edge_spec.point) (b : Edge_spec.point) : bool =
  let u = a.Edge_spec.py.Area_spec.n * b.Edge_spec.py.Area_spec.d in let v = b.Edge_spec.py.Area_spec.n * a.Edge_spec.py.Area_spec.d in u < v || (u = v && a.Edge_spec.px.Area_spec.n * b.Edge_spec.px.Area_spec.d <= b.Edge_spec.px.Area_spec.n * a.Edge_spec.px.Area_spec.d)
let[@def] at_one_place (a : Edge_spec.point) (b : Edge_spec.point) : bool = a.Edge_spec.py.Area_spec.n * b.Edge_spec.py.Area_spec.d = b.Edge_spec.py.Area_spec.n * a.Edge_spec.py.Area_spec.d && a.Edge_spec.px.Area_spec.n * b.Edge_spec.px.Area_spec.d = b.Edge_spec.px.Area_spec.n * a.Edge_spec.px.Area_spec.d
let (in_order_by_numbers @ total) (a : Edge_spec.arrow) (b : {b : Edge_spec.arrow | Edge_spec.not_after a b}) : {u : unit | by_place a.Edge_spec.from_ b.Edge_spec.from_ && (not (at_one_place a.Edge_spec.from_ b.Edge_spec.from_) || by_place a.Edge_spec.to_ b.Edge_spec.to_)} =
  let p = a.Edge_spec.from_ in let q = b.Edge_spec.from_ in let r = a.Edge_spec.to_ in let s = b.Edge_spec.to_ in Edge_spec.not_after_def a b; by_place_def p q; by_place_def r s; at_one_place_def p q;
  Edge_spec.is_less_def p.Edge_spec.py q.Edge_spec.py; Edge_spec.is_less_def q.Edge_spec.py p.Edge_spec.py; Edge_spec.is_less_def p.Edge_spec.px q.Edge_spec.px; Edge_spec.is_less_def q.Edge_spec.px p.Edge_spec.px; Edge_spec.is_less_def r.Edge_spec.py s.Edge_spec.py; Edge_spec.is_less_def s.Edge_spec.py r.Edge_spec.py; Edge_spec.is_less_def r.Edge_spec.px s.Edge_spec.px; Edge_spec.is_less_def s.Edge_spec.px r.Edge_spec.px
