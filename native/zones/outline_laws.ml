(* Laws of the outlines, in other words. *)
open Bigint
open Outline_spec
open Algebra

(* {1 A triangle}  Its centre is the mean of its corners and [a] is twice its area, whichever way round it goes. *)

let (either_way @ total) (x : t) (y : t) (d : {d : sums | d.mx = x * d.a && d.my = y * d.a}) :
    {u : unit | let s = turned d in 0Z <= s.a && (s.a = d.a || s.a = ~-(d.a)) && s.mx = x * s.a && s.my = y * s.a} = ghost_ (turned_def d; negated_def d; none_def ())
let (terms_x @ total) (p : corner) (q : corner) (r : corner) : {u : unit | r.x * term p q + p.x * term q r + q.x * term r p = 0Z} =
  ghost_ (term_def p q; term_def q r; term_def r p; cancel p.x q.x r.x p.y q.y r.y)
let (terms_y @ total) (p : corner) (q : corner) (r : corner) : {u : unit | r.y * term p q + p.y * term q r + q.y * term r p = 0Z} =
  ghost_ (term_def p q; term_def q r; term_def r p; swapped_cancel p.y q.y r.y p.x q.x r.x)
let (terms_area @ total) (p : corner) (q : corner) (r : corner) : {u : unit | term p q + term q r + term r p = (q.x - p.x) * (r.y - p.y) - (r.x - p.x) * (q.y - p.y)} =
  ghost_ (term_def p q; term_def q r; term_def r p; twice_area p.x q.x r.x p.y q.y r.y)
let (either_way @ total) (x : t) (y : t) (d : {d : sums | d.mx = x * d.a && d.my = y * d.a}) :
    {u : unit | let s = turned d in 0Z <= s.a && (s.a = d.a || s.a = ~-(d.a)) && s.mx = x * s.a && s.my = y * s.a} = ghost_ (turned_def d; negated_def d; none_def ())
let (three_sides @ total) (p : corner) (q : corner) (r : corner) :
    {u : unit | around p p [ q; r ] === { a = term p q + term q r + term r p;
      mx = (p.x + q.x) * term p q + ((q.x + r.x) * term q r + (r.x + p.x) * term r p);
      my = (p.y + q.y) * term p q + ((q.y + r.y) * term q r + (r.y + p.y) * term r p) }} =
  ghost_ (around_def p p [ q; r ]; around_def p q [ r ]; around_def p r []; side_def p q; side_def q r; side_def r p;
    plus_def (side q r) (around p r []); plus_def (side p q) (around p q [ r ]))
let (three_mean @ total) (p : corner) (q : corner) (r : corner) :
    {u : unit | let d = around p p [ q; r ] in d.mx = (p.x + q.x + r.x) * d.a && d.my = (p.y + q.y + r.y) * d.a} =
  ghost_ (three_sides p q r; terms_x p q r; terms_y p q r;
    three p.x q.x r.x (term p q) (term q r) (term r p); three p.y q.y r.y (term p q) (term q r) (term r p))
let (triangle @ total) (p : corner) (q : corner) (r : corner) :
    {u : unit | let s = of_ring [ p; q; r ] in let twice = (q.x - p.x) * (r.y - p.y) - (r.x - p.x) * (q.y - p.y) in
      0Z <= s.a && (s.a = twice || s.a = ~-twice) && s.mx = (p.x + q.x + r.x) * s.a && s.my = (p.y + q.y + r.y) * s.a} =
  ghost_ (let d = around p p [ q; r ] in
    let (area @ total) () : {u : unit | d.a = (q.x - p.x) * (r.y - p.y) - (r.x - p.x) * (q.y - p.y)} = three_sides p q r; terms_area p q r in
    of_ring_def [ p; q; r ]; three_mean p q r; area (); either_way (p.x + q.x + r.x) (p.y + q.y + r.y) d)

(* A rectangle: twice its area, and its middle. *)
let (four_sides @ total) (p : corner) (q : corner) (r : corner) (t : corner) :
    {u : unit | around p p [ q; r; t ] === { a = term p q + (term q r + (term r t + term t p));
      mx = (p.x + q.x) * term p q + ((q.x + r.x) * term q r + ((r.x + t.x) * term r t + (t.x + p.x) * term t p));
      my = (p.y + q.y) * term p q + ((q.y + r.y) * term q r + ((r.y + t.y) * term r t + (t.y + p.y) * term t p)) }} =
  ghost_ (around_def p p [ q; r; t ]; around_def p q [ r; t ]; around_def p r [ t ]; around_def p t []; side_def p q; side_def q r; side_def r t; side_def t p;
    plus_def (side r t) (around p t []); plus_def (side q r) (around p r [ t ]); plus_def (side p q) (around p q [ r; t ]))
let (forward @ total) (s : {s : sums | 0Z < s.a}) : {u : unit | turned s === s} = ghost_ (turned_def s)
let (rectangle @ total) (w : t) (e : {e : t | w < e}) (d : t) (n : {n : t | d < n}) :
    {u : unit | let s = of_ring [ { x = w; y = d }; { x = e; y = d }; { x = e; y = n }; { x = w; y = n } ] in
      let ground = (e - w) * (n - d) in s.a = 2Z * ground && s.mx = 3Z * ((w + e) * ground) && s.my = 3Z * ((d + n) * ground)} =
  ghost_ (let p = { x = w; y = d } in let q = { x = e; y = d } in let r = { x = e; y = n } in let t = { x = w; y = n } in
    let (terms @ total) () : {u : unit | term p q = w * d - e * d && term q r = e * n - e * d && term r t = e * n - w * n && term t p = w * d - w * n} =
      term_def p q; term_def q r; term_def r t; term_def t p in
    let (above @ total) () : {u : unit | 0Z < (e - w) * (n - d)} = () in
    of_ring_def [ p; q; r; t ]; four_sides p q r t; terms (); above (); four_terms w e d n; four_terms_y w e d n; forward (around p p [ q; r; t ]))

(* {1 The direction, and a first corner that is repeated} *)

let[@def] rec add_last (r : ring) (c : corner) : ring = match r with [] -> [ c ] | p :: rest -> p :: add_last rest c
let[@def] rec backwards (r : ring) : ring = match r with [] -> [] | p :: rest -> add_last (backwards rest) p

(* The sides along a list of corners. *)
let[@def] rec along (p : corner) (rest : ring) : sums = match rest with [] -> none () | q :: later -> plus (side p q) (along q later)
let[@def] rec last_of (p : corner) (rest : ring) : corner = match rest with [] -> p | q :: later -> last_of q later

let rec (around_along @ total) (first : corner) (p : corner) (rest : ring) : {u : unit | around first p rest === plus (along p rest) (side (last_of p rest) first)} =
  ghost_ (around_def first p rest; along_def p rest; last_of_def p rest;
  match rest with
  | [] -> none_def (); plus_def (none ()) (side p first)
  | q :: later -> around_along first q later; let s = side p q in let t = along q later in let e = side (last_of q later) first in
    plus_def t e; plus_def s (plus t e); plus_def s t; plus_def (plus s t) e)
let rec (along_more @ total) (p : corner) (rest : ring) (c : corner) :
    {u : unit | along p (add_last rest c) === plus (along p rest) (side (last_of p rest) c) && last_of p (add_last rest c) === c} =
  ghost_ (let l = add_last rest c in add_last_def rest c; along_def p l; along_def p rest; last_of_def p l; last_of_def p rest;
  match rest with
  | [] -> along_def c []; last_of_def c []; none_def (); plus_def (side p c) (none ()); plus_def (none ()) (side p c)
  | q :: later -> along_more q later c; let s = side p q in let t = along q later in let e = side (last_of q later) c in
    plus_def t e; plus_def s (plus t e); plus_def s t; plus_def (plus s t) e)
(* The way back has the opposite sums, and ends where the way began. *)
let rec (way_back @ total) (p : corner) (rest : ring) :
    {u : unit | match backwards (p :: rest) with [] -> false | q :: later -> q === last_of p rest && along q later === negated (along p rest) && last_of q later === p} =
  ghost_ (let b = backwards rest in backwards_def (p :: rest); add_last_def b p; along_def p rest; last_of_def p rest; negated_def (along p rest); none_def ();
  match rest with
  | [] -> backwards_def []; along_def p []; last_of_def p []; 
  | q :: later -> way_back q later;
    (match b with
     | [] -> ()
     | d :: after -> along_more d after p; side_def q p; side_def p q; term_def q p; term_def p q; let t = along q later in negated_def t; plus_def (negated t) (side q p); plus_def (side p q) t))
(* A side the other way has the opposite sums, so the way back is closed by the same side turned. *)
let (side_back @ total) (p : corner) (q : corner) : {u : unit | side q p === negated (side p q)} =
  ghost_ (side_def p q; side_def q p; term_def p q; term_def q p; negated_def (side p q))
let (sums_back @ total) (s : sums) (e : sums) : {u : unit | turned (plus (negated s) (negated e)) === turned (plus s e)} =
  ghost_ (negated_def s; negated_def e; plus_def (negated s) (negated e); plus_def s e; let b = plus s e in let f = plus (negated s) (negated e) in turned_def b; negated_def b; turned_def f; negated_def f; none_def ())
let (direction @ total) (r : ring) : {u : unit | of_ring (backwards r) === of_ring r} =
  ghost_ (of_ring_def r; of_ring_def (backwards r);
  match r with
  | [] -> backwards_def []
  | p :: rest ->
    way_back p rest; around_along p p rest; let l = last_of p rest in let t = along p rest in
    match backwards r with
    | [] -> ()
    | q :: later -> around_along q q later; side_back l p; sums_back t (side l p))

let (repeated @ total) (p : corner) (rest : ring) : {u : unit | of_ring (p :: add_last rest p) === of_ring (p :: rest)} =
  ghost_ (of_ring_def (p :: rest); of_ring_def (p :: add_last rest p); around_along p p rest; around_along p p (add_last rest p); along_more p rest p;
    side_def p p; term_def p p; let s = plus (along p rest) (side (last_of p rest) p) in plus_def s (side p p))
let rec (others_more @ total) (first : corner) (rest : ring) (c : corner) (q : corner) :
    {u : unit | others first (q :: add_last rest c) = 1Z + (match rest with [] -> if same c first then 0Z else 1Z | r :: later -> others first (r :: add_last later c))} =
  ghost_ (others_def first (q :: add_last rest c); add_last_def rest c; others_def first [ c ]; match rest with [] -> () | r :: later -> add_last_def later c; others_def first (r :: add_last later c))
(* It is not counted either, and a last corner that is another one is. *)
let[@def] rec length (r : ring) = match r with [] -> 0Z | _ :: rest -> 1Z + length rest
let rec (count_repeated @ total) (first : corner) (rest : ring) : {u : unit | others first (add_last rest first) = (match rest with [] -> 0Z | _ -> length rest)} =
  ghost_ (add_last_def rest first; length_def rest; same_def first first;
  match rest with [] -> others_def first [ first ] | q :: later -> count_repeated first later; others_more first later first q; length_def later; add_last_def later first)

(* {1 The place of the origin}  An outline that is moved keeps its area, and its centre moves with it. *)

let[@def] moved_corner (dx : t) (dy : t) (p : corner) = { x = p.x + dx; y = p.y + dy }
let[@def] rec moved_ring (dx : t) (dy : t) (r : ring) : ring = match r with [] -> [] | p :: rest -> moved_corner dx dy p :: moved_ring dx dy rest
let[@def] rec moved_part (dx : t) (dy : t) (l : ring list) : ring list = match l with [] -> [] | r :: rest -> moved_ring dx dy r :: moved_part dx dy rest
let[@def] rec moved (dx : t) (dy : t) (l : part list) : part list = match l with [] -> [] | p :: rest -> moved_part dx dy p :: moved dx dy rest
let[@def] moves (dx : t) (dy : t) (s : sums) (m : sums) = m.a = s.a && m.mx = s.mx + 3Z * dx * s.a && m.my = s.my + 3Z * dy * s.a

(* On the way from [p] to [e] it differs by what the two ends give, and a way round has one end. *)
let[@def] turn (dx : t) (dy : t) (p : corner) (e : corner) = dx * (e.y - p.y) - dy * (e.x - p.x)
let[@def] extra_x (dx : t) (dy : t) (p : corner) (e : corner) = dx * (e.x * e.y - p.x * p.y) - dy * (e.x * e.x - p.x * p.x) + 2Z * dx * turn dx dy p e
let[@def] extra_y (dx : t) (dy : t) (p : corner) (e : corner) = dx * (e.y * e.y - p.y * p.y) - dy * (e.x * e.y - p.x * p.y) + 2Z * dy * turn dx dy p e
let[@def] shifted (dx : t) (dy : t) (p : corner) (e : corner) (s : sums) =
  { a = s.a + turn dx dy p e; mx = s.mx + 3Z * dx * s.a + extra_x dx dy p e; my = s.my + 3Z * dy * s.a + extra_y dx dy p e }
let (term_is @ total) (dx : t) (dy : t) (p : corner) (q : corner) : {u : unit | term (moved_corner dx dy p) (moved_corner dx dy q) = term p q + turn dx dy p q} =
  ghost_ (moved_corner_def dx dy p; moved_corner_def dx dy q; term_def p q; term_def (moved_corner dx dy p) (moved_corner dx dy q); turn_def dx dy p q; area_moved p.x q.x p.y q.y dx dy)
let (term_x @ total) (dx : t) (dy : t) (p : corner) (q : corner) :
    {u : unit | (p.x + dx + (q.x + dx)) * (term p q + turn dx dy p q) = (p.x + q.x) * term p q + 3Z * dx * term p q + extra_x dx dy p q} =
  ghost_ (term_def p q; turn_def dx dy p q; extra_x_def dx dy p q; term_moved p.x q.x p.y q.y dx dy (term p q) (turn dx dy p q))
let (term_y @ total) (dx : t) (dy : t) (p : corner) (q : corner) :
    {u : unit | (p.y + dy + (q.y + dy)) * (term p q + turn dx dy p q) = (p.y + q.y) * term p q + 3Z * dy * term p q + extra_y dx dy p q} =
  ghost_ (term_def p q; turn_def dx dy p q; extra_y_def dx dy p q; area_moved p.x q.x p.y q.y dx dy; moved_y p.x q.x p.y q.y dx dy (term p q + turn dx dy p q) (term p q) (turn dx dy p q))
let (side_a @ total) (dx : t) (dy : t) (p : corner) (q : corner) : {u : unit | (side (moved_corner dx dy p) (moved_corner dx dy q)).a = (side p q).a + turn dx dy p q} =
  ghost_ (term_is dx dy p q; side_def p q; side_def (moved_corner dx dy p) (moved_corner dx dy q))
let (times_same @ total) (c : t) (d : {d : t | c = d}) (m : t) (n : {n : t | m = n}) : {u : unit | c * m = d * n} = ghost_ ()
let (sums_are @ total) (p : corner) (q : corner) : {u : unit | (side p q).mx = (p.x + q.x) * term p q && (side p q).my = (p.y + q.y) * term p q && (side p q).a = term p q} = ghost_ (side_def p q)
let (moved_is @ total) (dx : t) (dy : t) (p : corner) : {u : unit | (moved_corner dx dy p).x = p.x + dx && (moved_corner dx dy p).y = p.y + dy} = ghost_ (moved_corner_def dx dy p)
let (side_x @ total) (dx : t) (dy : t) (p : corner) (q : corner) :
    {u : unit | (side (moved_corner dx dy p) (moved_corner dx dy q)).mx = (side p q).mx + 3Z * dx * (side p q).a + extra_x dx dy p q} =
  ghost_ (let a = moved_corner dx dy p in let b = moved_corner dx dy q in term_is dx dy p q; term_x dx dy p q; moved_is dx dy p; moved_is dx dy q; sums_are p q; sums_are a b;
    times_same (a.x + b.x) (p.x + dx + (q.x + dx)) (term a b) (term p q + turn dx dy p q); times_same (3Z * dx) (3Z * dx) (side p q).a (term p q))
let (side_y @ total) (dx : t) (dy : t) (p : corner) (q : corner) :
    {u : unit | (side (moved_corner dx dy p) (moved_corner dx dy q)).my = (side p q).my + 3Z * dy * (side p q).a + extra_y dx dy p q} =
  ghost_ (let a = moved_corner dx dy p in let b = moved_corner dx dy q in term_is dx dy p q; term_y dx dy p q; moved_is dx dy p; moved_is dx dy q; sums_are p q; sums_are a b;
    times_same (a.y + b.y) (p.y + dy + (q.y + dy)) (term a b) (term p q + turn dx dy p q); times_same (3Z * dy) (3Z * dy) (side p q).a (term p q))
let (side_moved @ total) (dx : t) (dy : t) (p : corner) (q : corner) : {u : unit | side (moved_corner dx dy p) (moved_corner dx dy q) === shifted dx dy p q (side p q)} =
  ghost_ (side_a dx dy p q; side_x dx dy p q; side_y dx dy p q; shifted_def dx dy p q (side p q))
let (extras @ total) (dx : t) (dy : t) (p : corner) (q : corner) (e : corner) :
    {u : unit | turn dx dy p e = turn dx dy p q + turn dx dy q e && extra_x dx dy p e = extra_x dx dy p q + extra_x dx dy q e && extra_y dx dy p e = extra_y dx dy p q + extra_y dx dy q e
      && turn dx dy p p = 0Z && extra_x dx dy p p = 0Z && extra_y dx dy p p = 0Z} =
  ghost_ (turn_def dx dy p q; turn_def dx dy q e; turn_def dx dy p e; turn_def dx dy p p; extra_x_def dx dy p q; extra_x_def dx dy q e; extra_x_def dx dy p e; extra_x_def dx dy p p;
    extra_y_def dx dy p q; extra_y_def dx dy q e; extra_y_def dx dy p e; extra_y_def dx dy p p)
let (shifted_plus @ total) (dx : t) (dy : t) (p : corner) (q : corner) (e : corner) (s : sums) (k : sums) :
    {u : unit | plus (shifted dx dy p q s) (shifted dx dy q e k) === shifted dx dy p e (plus s k)} =
  ghost_ (plus_def s k; shifted_def dx dy p q s; shifted_def dx dy q e k; shifted_def dx dy p e (plus s k); extras dx dy p q e; plus_def (shifted dx dy p q s) (shifted dx dy q e k))
let rec (along_moved @ total) (dx : t) (dy : t) (p : corner) (rest : ring) :
    {u : unit | last_of (moved_corner dx dy p) (moved_ring dx dy rest) === moved_corner dx dy (last_of p rest)
      && along (moved_corner dx dy p) (moved_ring dx dy rest) === shifted dx dy p (last_of p rest) (along p rest)} =
  ghost_ (moved_ring_def dx dy rest; along_def p rest; along_def (moved_corner dx dy p) (moved_ring dx dy rest); last_of_def p rest; last_of_def (moved_corner dx dy p) (moved_ring dx dy rest); none_def ();
  match rest with
  | [] -> shifted_def dx dy p p (none ()); extras dx dy p p p
  | q :: later -> along_moved dx dy q later; side_moved dx dy p q; shifted_plus dx dy p q (last_of q later) (side p q) (along q later))
let (ring_moved @ total) (dx : t) (dy : t) (r : ring) : {u : unit | moves dx dy (of_ring r) (of_ring (moved_ring dx dy r))} =
  ghost_ (moved_ring_def dx dy r; of_ring_def r; of_ring_def (moved_ring dx dy r); none_def (); moves_def dx dy (of_ring r) (of_ring (moved_ring dx dy r));
  match r with
  | [] -> ()
  | p :: rest ->
    let e = last_of p rest in let m = moved_corner dx dy p in let l = moved_ring dx dy rest in
    along_moved dx dy p rest; around_along p p rest; around_along m m l; side_moved dx dy e p; shifted_plus dx dy p e p (along p rest) (side e p);
    let s = around p p rest in let t = around m m l in shifted_def dx dy p p s; extras dx dy p p p; turned_def s; turned_def t; negated_def s; negated_def t)
let (plus_moves @ total) (dx : t) (dy : t) (s : sums) (k : sums) (m : {m : sums | moves dx dy s m}) (n : {n : sums | moves dx dy k n}) :
    {u : unit | moves dx dy (plus s k) (plus m n) && moves dx dy (negated s) (negated m)} =
  ghost_ (moves_def dx dy s m; moves_def dx dy k n; plus_def s k; plus_def m n; negated_def s; negated_def m; moves_def dx dy (plus s k) (plus m n); moves_def dx dy (negated s) (negated m))
let rec (holes_moved @ total) (dx : t) (dy : t) (l : ring list) : {u : unit | moves dx dy (holes l) (holes (moved_part dx dy l))} =
  ghost_ (moved_part_def dx dy l; holes_def l; holes_def (moved_part dx dy l); none_def (); moves_def dx dy (none ()) (none ());
  match l with
  | [] -> ()
  | r :: rest -> holes_moved dx dy rest; ring_moved dx dy r; let s = of_ring r in let m = of_ring (moved_ring dx dy r) in
    plus_moves dx dy s s m m; plus_moves dx dy (negated s) (holes rest) (negated m) (holes (moved_part dx dy rest)))
let rec (outline_moved @ total) (dx : t) (dy : t) (l : part list) : {u : unit | moves dx dy (of_outline l) (of_outline (moved dx dy l))} =
  ghost_ (moved_def dx dy l; of_outline_def l; of_outline_def (moved dx dy l); none_def (); moves_def dx dy (none ()) (none ());
  match l with
  | [] -> ()
  | p :: rest ->
    outline_moved dx dy rest; moved_part_def dx dy p; of_part_def p; of_part_def (moved_part dx dy p);
    (match p with [] -> () | r :: later -> ring_moved dx dy r; holes_moved dx dy later; plus_moves dx dy (of_ring r) (holes later) (of_ring (moved_ring dx dy r)) (holes (moved_part dx dy later)));
    plus_moves dx dy (of_part p) (of_outline rest) (of_part (moved_part dx dy p)) (of_outline (moved dx dy rest)))

(* {1 What adds nothing, what is added and what is taken away} *)

let (nothing_added @ total) (r : {r : ring | (of_ring r).a = 0Z}) (l : part list) : {u : unit | of_outline ([] :: l) === of_outline l && of_outline ([ r ] :: l) === of_outline l} =
  ghost_ (of_outline_def ([] :: l); of_outline_def ([ r ] :: l); of_part_def []; of_part_def [ r ]; holes_def []; of_ring_def r; none_def ();
    (match r with [] -> () | p :: rest -> let s = around p p rest in turned_def s; negated_def s);
    let s = of_outline l in plus_def (none ()) s; plus_def (none ()) (none ()))
(* A hole takes away what its ring would add as a part, and an outer ring never has less than no area. *)
let (hole_against_part @ total) (r : ring) (h : ring) (l : part list) :
    {u : unit | (of_outline ([ r; h ] :: l)).a = (of_outline ([ r ] :: l)).a - (of_ring h).a && (of_outline ([ h ] :: l)).a = (of_outline l).a + (of_ring h).a
      && (of_outline ([ r; h ] :: l)).mx = (of_outline ([ r ] :: l)).mx - (of_ring h).mx && (of_outline ([ r; h ] :: l)).my = (of_outline ([ r ] :: l)).my - (of_ring h).my && 0Z <= (of_ring h).a} =
  ghost_ (of_outline_def ([ r; h ] :: l); of_outline_def ([ r ] :: l); of_outline_def ([ h ] :: l); of_part_def [ r; h ]; of_part_def [ r ]; of_part_def [ h ];
    holes_def [ h ]; holes_def []; none_def (); let n = none () in let a = of_ring r in let b = of_ring h in let o = of_outline l in
    negated_def b; plus_def (negated b) n; plus_def a (plus (negated b) n); plus_def a n; plus_def b n; plus_def (plus a (plus (negated b) n)) o; plus_def (plus a n) o; plus_def (plus b n) o;
    of_ring_def h; (match h with [] -> () | p :: rest -> let s = around p p rest in turned_def s; negated_def s))
(* Every hole is taken away once, wherever it stands and however many there are; and every part is added once. *)
let[@def] rec with_ring (k : t) (h : ring) (l : ring list) : ring list = if k <= 0Z then h :: l else match l with [] -> [ h ] | r :: rest -> r :: with_ring (k - 1Z) h rest
let[@def] rec with_part (k : t) (p : part) (l : part list) : part list = if k <= 0Z then p :: l else match l with [] -> [ p ] | r :: rest -> r :: with_part (k - 1Z) p rest
let[@def] less (s : sums) (h : sums) = { a = s.a - h.a; mx = s.mx - h.mx; my = s.my - h.my }
let rec (hole_anywhere @ total) (k : t) (h : ring) (l : ring list) : {u : unit | holes (with_ring k h l) === less (holes l) (of_ring h)} =
  ghost_ (with_ring_def k h l; holes_def l; let b = of_ring h in negated_def b; less_def (holes l) b;
    if k <= 0Z then begin holes_def (h :: l); plus_def (negated b) (holes l) end
    else match l with
      | [] -> holes_def [ h ]; plus_def (negated b) (none ()); none_def ()
      | r :: rest -> hole_anywhere (k - 1Z) h rest; let m = with_ring (k - 1Z) h rest in holes_def (r :: m); let n = negated (of_ring r) in plus_def n (holes rest); plus_def n (holes m); less_def (holes rest) b)
let (hole_taken @ total) (r : ring) (k : t) (h : ring) (l : ring list) :
    {u : unit | of_part (r :: with_ring k h l) === less (of_part (r :: l)) (of_ring h) && of_part [ r ] === of_ring r} =
  ghost_ (hole_anywhere k h l; let m = with_ring k h l in of_part_def (r :: m); of_part_def (r :: l); of_part_def [ r ]; holes_def []; none_def (); let s = of_ring r in
    plus_def s (holes m); plus_def s (holes l); plus_def s (none ()); less_def (holes l) (of_ring h); less_def (of_part (r :: l)) (of_ring h))
let rec (part_added @ total) (k : t) (p : part) (l : part list) :
    {u : unit | of_outline (with_part k p l) === { a = (of_outline l).a + (of_part p).a; mx = (of_outline l).mx + (of_part p).mx; my = (of_outline l).my + (of_part p).my } && of_outline [] === { a = 0Z; mx = 0Z; my = 0Z }} =
  ghost_ (with_part_def k p l; of_outline_def l; of_outline_def []; none_def (); let b = of_part p in
    if k <= 0Z then begin of_outline_def (p :: l); plus_def b (of_outline l) end
    else match l with
      | [] -> of_outline_def [ p ]; plus_def b (none ())
      | r :: rest -> part_added (k - 1Z) p rest; let m = with_part (k - 1Z) p rest in of_outline_def (r :: m); plus_def (of_part r) (of_outline rest); plus_def (of_part r) (of_outline m))
