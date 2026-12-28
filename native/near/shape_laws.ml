(* Shapes: the definition says what plain_shapes.ml says. *)
open Bigint
open Shape_spec
open Plain_shapes

let rec (item_end @ total) (l : side list) (i : {i : t | i < 0Z}) : {u : unit | item l i === None} = item_def l i; match l with [] -> () | _ -> ()
let[@def] rec side_count (l : side list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + side_count rest
let rec (count_up @ total) (l : side list) : {u : unit | 0Z <= side_count l} = side_count_def l; match l with [] -> () | _ :: rest -> count_up rest
let rec (item_in @ total) (l : side list) (i : t) : {u : unit | match item l i with Some _ -> 0Z <= i && i < side_count l | None -> i < 0Z || side_count l <= i} =
  item_def l i; side_count_def l; count_up l; match l with [] -> () | _ :: rest -> count_up rest; item_in rest (i - 1Z)
let rec (item_append @ total) (l : side list) (m : side list) (i : t) :
    {u : unit | item (append l m) i === (if i < side_count l then item l i else item m (i - side_count l)) && side_count (append l m) = side_count l + side_count m} =
  append_def l m; item_def l i; item_def (append l m) i; side_count_def l; side_count_def (append l m); count_up l; item_in m i; item_in m (i - side_count l);
  match l with [] -> () | _ :: rest -> count_up rest; item_append rest m (i - 1Z)

(* {1 Each side has its place, and each place its side} *)

let rec (around_side @ total) (first : corner) (p : corner) (rest : run) (j : t) :
    {u : unit | item (around first p rest) j === (match item (p :: rest) j, item (p :: rest) (j + 1Z) with Some a, Some b -> Some { a; b } | Some a, None -> Some { a; b = first } | _ -> None)} =
  around_def first p rest; item_def (around first p rest) j; item_def (p :: rest) j; item_def (p :: rest) (j + 1Z); item_def rest j; item_def ([] : run) (j - 1Z); item_def ([] : side list) (j - 1Z);
  match rest with [] -> () | q :: later -> if j <= 0Z then () else around_side first q later (j - 1Z)
let (ring_side_is @ total) (r : run) (j : t) : {u : unit | item (ring_sides r) j === ring_side r j} =
  ring_sides_def r; ring_side_def r j; item_def r j; item_def ([] : side list) j; item_def r 0Z; match r with [] -> () | p :: rest -> around_side p p rest j

(* The place of side [i], for [i] that is one, and the number of the side at a place. *)
type spot = { q' : t; j' : t }
let rec (spot_of @ total) (l : runs) (i : {i : t | 0Z <= i && i < side_count (part_sides l)}) : {s : spot | side_of_runs l s.q' s.j' === item (part_sides l) i && 0Z <= s.q'} =
  ghost_ (part_sides_def l; side_count_def []);
  match l with
  | [] -> { q' = 0Z; j' = 0Z }
  | r :: rest ->
    let own = ring_sides r in
    ghost_ (item_append own (part_sides rest) i; count_up own);
    if i < side_count own then begin ghost_ (ring_side_is r i; side_of_runs_def l 0Z i; item_def l 0Z); { q' = 0Z; j' = i } end
    else begin
      let s = spot_of rest (i - side_count own) in
      ghost_ (side_of_runs_def l (s.q' + 1Z) s.j'; side_of_runs_def rest s.q' s.j'; item_def l (s.q' + 1Z)); { q' = s.q' + 1Z; j' = s.j' }
    end
let rec (number_in_part @ total) (l : runs) (q : t) (j : t) : {i : t | match side_of_runs l q j with Some s -> item (part_sides l) i === Some s | None -> true} =
  ghost_ (part_sides_def l; side_of_runs_def l q j; item_def l q);
  match l with
  | [] -> 0Z
  | r :: rest ->
    let own = ring_sides r in
    if q = 0Z then begin ghost_ (ring_side_is r j; item_append own (part_sides rest) j; item_in own j); j end
    else begin
      let i = number_in_part rest (q - 1Z) j in
      ghost_ (side_of_runs_def rest (q - 1Z) j; item_append own (part_sides rest) (i + side_count own); item_in (part_sides rest) i); i + side_count own
    end

let rec (outline_spot @ total) (o : outline) (i : {i : t | 0Z <= i && i < side_count (outline_sides o)}) : {w : place | side_at (Outline o) w === item (outline_sides o) i && 0Z <= w.p} =
  ghost_ (outline_sides_def o; side_count_def []);
  match o with
  | [] -> { p = 0Z; q = 0Z; j = 0Z }
  | l :: rest ->
    let own = part_sides l in
    ghost_ (item_append own (outline_sides rest) i; count_up own);
    if i < side_count own then begin let s = spot_of l i in let w = { p = 0Z; q = s.q'; j = s.j' } in ghost_ (side_at_def (Outline o) w; item_def o 0Z); w end
    else begin
      let w = outline_spot rest (i - side_count own) in let w' = { w with p = w.p + 1Z } in
      ghost_ (side_at_def (Outline o) w'; side_at_def (Outline rest) w; item_def o (w.p + 1Z)); w'
    end
let rec (number_in_outline @ total) (o : outline) (w : place) : {i : t | match side_at (Outline o) w with Some s -> item (outline_sides o) i === Some s | None -> true} =
  ghost_ (outline_sides_def o; side_at_def (Outline o) w; item_def o w.p);
  match o with
  | [] -> 0Z
  | l :: rest ->
    let own = part_sides l in
    if w.p = 0Z then begin let i = number_in_part l w.q w.j in ghost_ (item_append own (outline_sides rest) i; item_in own i); i end
    else begin
      let v = { w with p = w.p - 1Z } in let i = number_in_outline rest v in
      ghost_ (side_at_def (Outline rest) v; item_append own (outline_sides rest) (i + side_count own); item_in (outline_sides rest) i); i + side_count own
    end

let rec (along_side @ total) (p : corner) (rest : run) (j : t) : {u : unit | item (along p rest) j === (match item (p :: rest) j, item (p :: rest) (j + 1Z) with Some a, Some b -> Some { a; b } | _ -> None)} =
  along_def p rest; item_def (along p rest) j; item_def (p :: rest) j; item_def (p :: rest) (j + 1Z); item_def rest j; item_def ([] : run) (j - 1Z);
  match rest with [] -> () | q :: later -> if j <= 0Z then () else along_side q later (j - 1Z)
let (run_side_is @ total) (r : run) (j : t) : {u : unit | item (run_sides r) j === run_side r j} =
  run_sides_def r; run_side_def r j; item_def (run_sides r) j; item_def ([] : side list) (j - 1Z); item_def ([] : side list) j; item_def ([] : run) j; item_def ([] : run) (j + 1Z); item_def ([] : run) (j - 1Z); item_def r j; item_def r (j + 1Z);
  match r with [] -> () | p :: rest -> item_def rest (j - 1Z); item_def rest j; item_def ([] : run) j; along_side p rest j

let[@def] side_of_line (l : runs) (q : t) (j : t) : side option = match item l q with Some r -> run_side r j | None -> None
let rec (line_spot @ total) (l : runs) (i : {i : t | 0Z <= i && i < side_count (line_sides l)}) : {s : spot | side_of_line l s.q' s.j' === item (line_sides l) i && 0Z <= s.q'} =
  ghost_ (line_sides_def l; side_count_def []);
  match l with
  | [] -> { q' = 0Z; j' = 0Z }
  | r :: rest ->
    let own = run_sides r in
    ghost_ (item_append own (line_sides rest) i; count_up own);
    if i < side_count own then begin ghost_ (run_side_is r i; side_of_line_def l 0Z i; item_def l 0Z); { q' = 0Z; j' = i } end
    else begin
      let s = line_spot rest (i - side_count own) in
      ghost_ (side_of_line_def l (s.q' + 1Z) s.j'; side_of_line_def rest s.q' s.j'; item_def l (s.q' + 1Z)); { q' = s.q' + 1Z; j' = s.j' }
    end
let rec (number_in_line @ total) (l : runs) (q : t) (j : t) : {i : t | match side_of_line l q j with Some s -> item (line_sides l) i === Some s | None -> true} =
  ghost_ (line_sides_def l; side_of_line_def l q j; item_def l q);
  match l with
  | [] -> 0Z
  | r :: rest ->
    let own = run_sides r in
    if q = 0Z then begin ghost_ (run_side_is r j; item_append own (line_sides rest) j; item_in own j); j end
    else begin
      let i = number_in_line rest (q - 1Z) j in
      ghost_ (side_of_line_def rest (q - 1Z) j; item_append own (line_sides rest) (i + side_count own); item_in (line_sides rest) i); i + side_count own
    end

(* Every side of a shape in the list of the definition has a place in the shape, and every place that has a side has it in the list. *)
let (place_in @ total) (s : shape) (i : {i : t | 0Z <= i && i < side_count (shape_sides s)}) : {w : place | side_at s w === item (shape_sides s) i} =
  ghost_ (shape_sides_def s);
  match s with
  | Outline o -> outline_spot o i
  | Line l -> let v = line_spot l i in let w = { p = 0Z; q = v.q'; j = v.j' } in ghost_ (side_at_def s w; side_of_line_def l w.q w.j); w
let (number_of @ total) (s : shape) (w : place) : {i : t | match side_at s w with Some r -> item (shape_sides s) i === Some r | None -> true} =
  ghost_ (shape_sides_def s; side_at_def s w);
  match s with
  | Outline o -> number_in_outline o w
  | Line l -> ghost_ (side_of_line_def l w.q w.j); number_in_line l w.q w.j

(* {1 In an outline} *)

let rec (met_up @ total) (c : corner) (l : side list) : {u : unit | 0Z <= met c l} = met_def c l; match l with [] -> () | s :: rest -> meets_def c s; met_up c rest
let rec (met_append @ total) (c : corner) (l : side list) (m : side list) : {u : unit | met c (append l m) = met c l + met c m} =
  append_def l m; met_def c l; met_def c (append l m); match l with [] -> () | _ :: rest -> met_append c rest m
let (odd_sum @ total) (a : t) (b : t) : {u : unit | Stdlib.( = ) (odd (a + b)) (Stdlib.( <> ) (odd a) (odd b))} = odd_def (a + b); odd_def a; odd_def b
let rec (odd_is @ total) (c : corner) (l : side list) : {u : unit | Stdlib.( = ) (odd_crossings c l) (odd (met c l))} =
  odd_crossings_def c l; met_def c l; odd_def 0Z; match l with [] -> () | s :: rest -> odd_is c rest; ray_meets_def c s; meets_def c s; odd_sum (meets c s) (met c rest); odd_def 1Z
let rec (odd_rings_is @ total) (c : corner) (l : runs) : {u : unit | Stdlib.( = ) (in_odd_rings c l) (odd (met c (part_sides l)))} =
  in_odd_rings_def c l; part_sides_def l; met_def c []; odd_def 0Z;
  match l with [] -> () | r :: rest -> odd_rings_is c rest; in_ring_def c r; odd_is c (ring_sides r); met_append c (ring_sides r) (part_sides rest); odd_sum (met c (ring_sides r)) (met c (part_sides rest))

(* A side that the point lies on, or none. *)
let rec (border_side @ total) (c : corner) (l : side list) : {i : t | if on_border c l then (match item l i with Some s -> lies_on c s | None -> false) else true} =
  ghost_ (on_border_def c l);
  match l with
  | [] -> 0Z
  | s :: rest -> ghost_ (on_side_def c s; lies_on_def c s; item_def l 0Z);
    if on_side c s then 0Z else begin let i = border_side c rest in ghost_ (item_def l (i + 1Z); item_in rest i); i + 1Z end
let rec (no_border @ total) (c : corner) (l : {l : side list | not (on_border c l)}) (i : t) : {u : unit | match item l i with Some s -> not (lies_on c s) | None -> true} =
  on_border_def c l; item_def l i; match l with [] -> () | s :: rest -> on_side_def c s; lies_on_def c s; no_border c rest (i - 1Z)

let rec (inside_told @ total) (c : corner) (o : outline) : {w : witness | if inside c o then is_in c o w else true} =
  ghost_ (inside_def c o);
  match o with
  | [] -> { part = 0Z; side_no = 0Z }
  | l :: rest ->
    ghost_ (in_part_def c l; odd_rings_is c l);
    if in_part c l then begin let w = { part = 0Z; side_no = border_side c (part_sides l) } in ghost_ (is_in_def c o w; item_def o 0Z); w end
    else begin let w = inside_told c rest in let v = { w with part = w.part + 1Z } in ghost_ (is_in_def c o v; is_in_def c rest w; item_def rest w.part; item_def o (w.part + 1Z)); v end
let rec (outside_told @ total) (c : corner) (o : {o : outline | not (inside c o)}) (w : witness) : {u : unit | is_out c o w} =
  inside_def c o; is_out_def c o w; item_def o w.part;
  match o with
  | [] -> ()
  | l :: rest -> in_part_def c l; odd_rings_is c l; no_border c (part_sides l) w.side_no; let v = { w with part = w.part - 1Z } in outside_told c rest v; is_out_def c rest v

(* {1 A corner of one in the other} *)

let rec (run_corner @ total) (r : run) (o : outline) : {j : t | if run_inside r o then (match item r j with Some c -> inside c o | None -> false) else true} =
  ghost_ (run_inside_def r o; item_def r 0Z);
  match r with
  | [] -> 0Z
  | c :: rest -> if inside c o then 0Z else begin let j = run_corner rest o in ghost_ (item_def r (j + 1Z); item_def rest j); j + 1Z end
let rec (no_run_corner @ total) (r : run) (o : {o : outline | not (run_inside r o)}) (j : t) : {u : unit | match item r j with Some c -> not (inside c o) | None -> true} =
  run_inside_def r o; item_def r j; match r with [] -> () | _ :: rest -> no_run_corner rest o (j - 1Z)
let rec (runs_corner @ total) (l : runs) (o : outline) : {s : spot | if runs_inside l o then (match item l s.q' with Some r -> (match item r s.j' with Some c -> inside c o | None -> false) | None -> false) else true} =
  ghost_ (runs_inside_def l o; item_def l 0Z);
  match l with
  | [] -> { q' = 0Z; j' = 0Z }
  | r :: rest ->
    if run_inside r o then { q' = 0Z; j' = run_corner r o } else begin let s = runs_corner rest o in ghost_ (item_def l (s.q' + 1Z); item_def rest s.q'); { q' = s.q' + 1Z; j' = s.j' } end
let rec (no_runs_corner @ total) (l : runs) (o : {o : outline | not (runs_inside l o)}) (q : t) (j : t) :
    {u : unit | match item l q with Some r -> (match item r j with Some c -> not (inside c o) | None -> true) | None -> true} =
  runs_inside_def l o; item_def l q; match l with [] -> () | r :: rest -> no_run_corner r o j; no_runs_corner rest o (q - 1Z) j
let rec (outline_corner @ total) (l : outline) (o : outline) : {w : place | if outline_inside l o then (match corner_at (Outline l) w with Some c -> inside c o | None -> false) else true} =
  ghost_ (outline_inside_def l o; item_def l 0Z);
  match l with
  | [] -> { p = 0Z; q = 0Z; j = 0Z }
  | m :: rest ->
    if runs_inside m o then begin let s = runs_corner m o in let w = { p = 0Z; q = s.q'; j = s.j' } in ghost_ (corner_at_def (Outline l) w); w end
    else begin let v = outline_corner rest o in let w = { v with p = v.p + 1Z } in ghost_ (corner_at_def (Outline l) w; corner_at_def (Outline rest) v; item_def l w.p; item_def rest v.p); w end
let rec (no_outline_corner @ total) (l : outline) (o : {o : outline | not (outline_inside l o)}) (w : place) : {u : unit | match corner_at (Outline l) w with Some c -> not (inside c o) | None -> true} =
  outline_inside_def l o; corner_at_def (Outline l) w; item_def l w.p;
  match l with [] -> () | m :: rest -> no_runs_corner m o w.q w.j; let v = { w with p = w.p - 1Z } in no_outline_corner rest o v; corner_at_def (Outline rest) v

let (some_in @ total) (c : corner option) (o : outline) : {w : witness | match c with Some c -> not (inside c o) || is_in c o w | None -> true} =
  match c with Some c -> inside_told c o | None -> { part = 0Z; side_no = 0Z }
let (overlap_told @ total) (body : outline) (s : shape) : {why : common | if overlap body s then corners_common body s why else true} =
  ghost_ (overlap_def body s);
  let of_shape (at : place) : {w : witness | match corner_at s at with Some c -> not (inside c body) || holds_corner body s at w | None -> true} =
    let w = some_in (corner_at s at) body in ghost_ (holds_corner_def body s at w); w in
  match s with
  | Line l ->
    let v = runs_corner l body in let at = { p = 0Z; q = v.q'; j = v.j' } in
    ghost_ (corner_at_def s at); let w = of_shape at in ghost_ (corners_common_def body s (Of_shape (at, w))); Of_shape (at, w)
  | Outline o ->
    if outline_inside o body then begin let at = outline_corner o body in let w = of_shape at in ghost_ (corners_common_def body s (Of_shape (at, w))); Of_shape (at, w) end
    else begin
      let at = outline_corner body o in let w = some_in (corner_at (Outline body) at) o in
      ghost_ (corners_common_def body s (Of_body (at, w)); holds_corner_def o (Outline body) at w); Of_body (at, w)
    end
let (no_overlap_told @ total) (body : outline) (s : {s : shape | not (overlap body s)}) (at : place) (w : witness) : {u : unit | no_corners_common body s at w} =
  overlap_def body s; no_corners_common_def body s at w; holds_no_corner_def body s at w;
  match s with
  | Line l -> corner_at_def s at; no_runs_corner l body at.q at.j; (match corner_at s at with Some c -> if inside c body then () else outside_told c body w | None -> ())
  | Outline o ->
    no_outline_corner o body at; no_outline_corner body o at; holds_no_corner_def o (Outline body) at w;
    (match corner_at s at with Some c -> if inside c body then () else outside_told c body w | None -> ());
    (match corner_at (Outline body) at with Some c -> if inside c o then () else outside_told c o w | None -> ())

(* {1 Touching} *)

let (sides_touch @ total) (s : side) (r : side) : {u : unit | Stdlib.( = ) (touches_side s r) (shares_point s r)} =
  touches_side_def s r; shares_point_def s r; cross_def s r; crosses_def s r; on_side_def s.a r; on_side_def s.b r; on_side_def r.a s; on_side_def r.b s; lies_on_def s.a r; lies_on_def s.b r; lies_on_def r.a s; lies_on_def r.b s
let rec (touch_one @ total) (s : side) (m : side list) : {j : t | if touches_one s m then (match item m j with Some r -> shares_point s r | None -> false) else true} =
  ghost_ (touches_one_def s m; item_def m 0Z);
  match m with
  | [] -> 0Z
  | r :: rest -> ghost_ (sides_touch s r); if touches_side s r then 0Z else begin let j = touch_one s rest in ghost_ (item_def m (j + 1Z); item_def rest j); j + 1Z end
let rec (no_touch_one @ total) (s : side) (m : {m : side list | not (touches_one s m)}) (j : t) : {u : unit | match item m j with Some r -> not (shares_point s r) | None -> true} =
  touches_one_def s m; item_def m j; match m with [] -> () | r :: rest -> sides_touch s r; no_touch_one s rest (j - 1Z)
type two = { i1 : t; i2 : t }
let rec (touch_any @ total) (l : side list) (m : side list) : {w : two | if touches_any l m then (match item l w.i1, item m w.i2 with Some s, Some r -> shares_point s r | _ -> false) else true} =
  ghost_ (touches_any_def l m; item_def l 0Z);
  match l with
  | [] -> { i1 = 0Z; i2 = 0Z }
  | s :: rest -> if touches_one s m then { i1 = 0Z; i2 = touch_one s m } else begin let w = touch_any rest m in ghost_ (item_def l (w.i1 + 1Z); item_def rest w.i1); { i1 = w.i1 + 1Z; i2 = w.i2 } end
let rec (no_touch_any @ total) (l : side list) (m : {m : side list | not (touches_any l m)}) (i : t) (j : t) : {u : unit | match item l i, item m j with Some s, Some r -> not (shares_point s r) | _ -> true} =
  touches_any_def l m; item_def l i; match l with [] -> () | s :: rest -> no_touch_one s m j; no_touch_any rest m (i - 1Z) j

let (touches_told @ total) (body : outline) (s : shape) : {why : common | if touches body s then has_common body s why else true} =
  ghost_ (touches_def body s);
  let why = (if overlap body s then overlap_told body s else begin let w = touch_any (outline_sides body) (shape_sides s) in Of_sides (w.i1, w.i2) end) in
  ghost_ (has_common_def body s why; corners_common_def body s why); why
let (no_touch_told @ total) (body : outline) (s : {s : shape | not (touches body s)}) (at : place) (w : witness) (i : t) (j : t) : {u : unit | has_no_common body s at w i j} =
  touches_def body s; has_no_common_def body s at w i j; no_overlap_told body s at w; no_touch_any (outline_sides body) (shape_sides s) i j

(* {1 Distances} *)

let (squares_up @ total) (x : t) (y : t) : {u : unit | 0Z <= Number_spec.square x y} =
  Number_spec.square_def x y; let _ : {u : unit | 0Z <= x * x} = () in let _ : {u : unit | 0Z <= y * y} = () in ()
let (to_side_is @ total) (c : corner) (s : side) : {u : unit | to_side c s === end_square c s && is_square (to_side c s)} =
  to_side_def c s; end_square_def c s; is_square_def (to_side c s);
  Number_spec.off_above_def c.x c.y s.a.x s.a.y s.b.x s.b.y; Number_spec.off_below_def c.x c.y s.a.x s.a.y s.b.x s.b.y;
  squares_up (c.x - s.a.x) (c.y - s.a.y); squares_up (c.x - s.b.x) (c.y - s.b.y); squares_up (s.b.x - s.a.x) (s.b.y - s.a.y);
  let _ : {u : unit | let v = Number_spec.turn c.x c.y s.a.x s.a.y s.b.x s.b.y in 0Z <= v * v} = () in ()

let (closer_is @ total) (a : square) (b : square) : {u : unit | Stdlib.( = ) (closer a b) (not (at_least a b))} = closer_def a b; at_least_def a b; Number_spec.closer_def a.above a.below b.above b.below

(* From a >= b and b >= c follows a >= c, for fractions with parts below the line that are above 0. *)
let (cancel @ total) (x : t) (y : t) (b : {b : t | 0Z < b && x * b <= y * b}) : {u : unit | x <= y} = ()
let (through @ total) (a : {a : square | is_square a}) (b : {b : square | is_square b && at_least a b}) (c : {c : square | is_square c && at_least b c}) : {u : unit | at_least a c} =
  is_square_def a; is_square_def b; is_square_def c; at_least_def a b; at_least_def b c; at_least_def a c;
  let an = a.above in let ad = a.below in let bn = b.above in let bd = b.below in let cn = c.above in let cd = c.below in
  let _ : {u : unit | bn * ad * cd <= an * bd * cd} = () in
  let _ : {u : unit | cn * bd * ad <= bn * cd * ad} = () in
  let _ : {u : unit | bn * ad * cd = bn * cd * ad} = () in
  let _ : {u : unit | cn * bd * ad = cn * ad * bd} = () in
  let _ : {u : unit | an * bd * cd = an * cd * bd} = () in
  cancel (cn * ad) (an * cd) bd
let (itself @ total) (a : square) : {u : unit | at_least a a} = at_least_def a a
let (smaller_is @ total) (a : {a : square | is_square a}) (b : {b : square | is_square b}) :
    {u : unit | let c = smaller a b in is_square c && (c === a || c === b) && at_least a c && at_least b c} =
  smaller_def a b; closer_is b a; at_least_def a b; at_least_def b a; itself a; itself b

let (apart_is @ total) (s : side) (r : side) : {u : unit | apart_says s r (apart s r)} =
  let d = apart s r in
  apart_def s r; apart_says_def s r d; cross_def s r; crosses_def s r; is_square_def d;
  let a = to_side s.a r in let b = to_side s.b r in let c = to_side r.a s in let e = to_side r.b s in
  to_side_is s.a r; to_side_is s.b r; to_side_is r.a s; to_side_is r.b s;
  smaller_is a b; smaller_is c e; let f = smaller a b in let g = smaller c e in smaller_is f g; let h = smaller f g in
  through a f h; through b f h; through c g h; through e g h
let (apart_square @ total) (s : side) (r : side) : {u : unit | is_square (apart s r)} = apart_is s r; apart_says_def s r (apart s r)

(* What [from_side] and [smallest] give is a square, not larger than what they began with. *)
let[@def] is_best (best : square option) (d : square option) = match best, d with None, _ -> true | Some b, Some d -> is_square d && at_least b d | Some _, None -> false
let[@def] good (d : square option) = match d with None -> true | Some d -> is_square d
let (put @ total) (best : {b : square option | good b}) (d : {d : square | is_square d}) :
    {u : unit | let e = (match best with None -> d | Some b -> smaller b d) in is_square e && at_least d e && is_best best (Some e) && (e === d || best === Some e)} =
  good_def best; itself d; (match best with None -> is_best_def best (Some d) | Some b -> smaller_is b d; is_best_def best (Some (smaller b d)))
let (best_through @ total) (a : square option) (b : {b : square | is_square b && is_best a (Some b)}) (c : {c : square option | is_best (Some b) c && good a}) : {u : unit | is_best a c} =
  is_best_def a (Some b); is_best_def (Some b) c; is_best_def a c; good_def a; match a, c with Some a, Some c -> through a b c | _ -> ()

(* The number in [m] of the side that gives the result, or -1 when it is [best]. *)
let rec (from_side_is @ total) (s : side) (m : side list) (best : {b : square option | good b}) :
    {j : t | let d = from_side s m best in good d && is_best best d && (match d with None -> best === None && m === [] | Some d -> if j < 0Z then best === Some d else (match item m j with Some r -> d === apart s r | None -> false))} =
  ghost_ (from_side_def s m best; good_def best; is_best_def best best; item_def m 0Z; (match best with Some b -> itself b | None -> ()));
  match m with
  | [] -> -1Z
  | r :: rest ->
    ghost_ (apart_square s r; put best (apart s r));
    let e = (match best with None -> apart s r | Some b -> smaller b (apart s r)) in
    let j = (ghost_ (good_def (Some e)); from_side_is s rest (Some e)) in
    ghost_ (best_through best e (from_side s rest (Some e)); item_def m (j + 1Z); is_best_def (Some e) (from_side s rest (Some e)); match best with Some b -> smaller_def b (apart s r) | None -> ());
    if 0Z <= j then j + 1Z else if (match best with None -> true | Some b -> closer (apart s r) b) then 0Z else -1Z
let rec (from_side_least @ total) (s : side) (m : side list) (best : {b : square option | good b}) (j : t) :
    {u : unit | match item m j, from_side s m best with Some r, Some d -> at_least (apart s r) d | Some _, None -> false | _ -> true} =
  from_side_def s m best; item_def m j; good_def best;
  match m with
  | [] -> ()
  | r :: rest ->
    apart_square s r; put best (apart s r);
    let e = (match best with None -> apart s r | Some b -> smaller b (apart s r)) in
    good_def (Some e); from_side_least s rest (Some e) (j - 1Z);
    let _ = from_side_is s rest (Some e) in is_best_def (Some e) (from_side s rest (Some e));
    (match from_side s rest (Some e) with Some d -> through (apart s r) e d | None -> ())

let rec (smallest_is @ total) (l : side list) (m : side list) (best : {b : square option | good b}) :
    {w : two | let d = smallest l m best in good d && is_best best d
      && (match d with None -> best === None && (l === [] || m === []) | Some d -> if w.i1 < 0Z then best === Some d else (match item l w.i1, item m w.i2 with Some s, Some r -> d === apart s r | _ -> false))} =
  ghost_ (smallest_def l m best; good_def best; is_best_def best best; item_def l 0Z; (match best with Some b -> itself b | None -> ()));
  match l with
  | [] -> { i1 = -1Z; i2 = 0Z }
  | s :: rest ->
    let j = from_side_is s m best in
    let e = from_side s m best in
    let w = smallest_is rest m e in
    ghost_ (item_def l (w.i1 + 1Z); is_best_def best e; is_best_def e (smallest rest m e); good_def e; good_def (smallest rest m e); is_best_def best (smallest rest m e);
      match e with Some b -> best_through best b (smallest rest m e) | None -> ());
    if 0Z <= w.i1 then { w with i1 = w.i1 + 1Z } else if 0Z <= j then { i1 = 0Z; i2 = j } else { i1 = -1Z; i2 = 0Z }
let rec (smallest_least @ total) (l : side list) (m : side list) (best : {b : square option | good b}) (i : t) (j : t) :
    {u : unit | match item l i, item m j, smallest l m best with Some s, Some r, Some d -> at_least (apart s r) d | Some _, Some _, None -> false | _ -> true} =
  smallest_def l m best; item_def l i;
  match l with
  | [] -> ()
  | s :: rest ->
    let _ = from_side_is s m best in let e = from_side s m best in
    from_side_least s m best j; smallest_least rest m e (i - 1Z) j;
    let _ = smallest_is rest m e in is_best_def e (smallest rest m e); good_def e;
    (match item m j, e, smallest rest m e with Some r, Some b, Some d -> apart_square s r; through (apart s r) b d | _ -> ())

let rec (flat_item @ total) (k : scales) (l : side list) (i : t) : {u : unit | item (flat k l) i === (match item l i with Some s -> Some (on_the_map k s) | None -> None)} =
  flat_def k l; item_def l i; item_def (flat k l) i; item_def ([] : side list) i;
  match l with [] -> () | s :: rest -> on_the_map_def k s; flat_corner_def k s.a; flat_corner_def k s.b; flat_item k rest (i - 1Z)
let rec (flat_empty @ total) (k : scales) (l : side list) : {u : unit | match flat k l, l with [], [] -> true | _ :: _, _ :: _ -> true | _ -> false} = flat_def k l; match l with [] -> () | _ -> ()

(* The sides, or the corner, that the distance is that of. *)
let (distance_told @ total) (k : scales) (body : outline) (s : shape) : {why : common | let d = distance k body s in good d
    && (match d, why with None, _ -> not (overlap body s) && (match outline_sides body, shape_sides s with [], _ | _, [] -> true | _ -> false)
        | Some d, Of_sides (i, j) -> not (overlap body s) && (match item (outline_sides body) i, item (shape_sides s) j with Some a, Some b -> apart_says (on_the_map k a) (on_the_map k b) d | _ -> false)
        | Some d, _ -> corners_common body s why && d.above = 0Z)} =
  let l = outline_sides body in let m = shape_sides s in
  ghost_ (distance_def k body s; good_def (distance k body s); good_def None);
  if overlap body s then begin let why = overlap_told body s in ghost_ (is_square_def { above = 0Z; below = 1Z }; corners_common_def body s why); why end
  else begin
    let w = smallest_is (flat k l) (flat k m) None in
    ghost_ (flat_item k l w.i1; flat_item k m w.i2; flat_empty k l; flat_empty k m;
      match item l w.i1, item m w.i2 with Some a, Some b -> apart_is (on_the_map k a) (on_the_map k b) | _ -> ());
    Of_sides (w.i1, w.i2)
  end
let (pair_least @ total) (s : side) (r : side) (d : {d : square | is_square d && at_least (apart s r) d}) : {u : unit | not_nearer s r d} =
  let a = apart s r in
  apart_is s r; apart_says_def s r a; not_nearer_def s r d; at_least_def a d; is_square_def a; is_square_def d;
  to_side_is s.a r; to_side_is s.b r; to_side_is r.a s; to_side_is r.b s;
  if crosses s r then () else begin through (end_square s.a r) a d; through (end_square s.b r) a d; through (end_square r.a s) a d; through (end_square r.b s) a d end
let (distance_is @ total) (k : scales) (body : outline) (s : shape) (at : place @ ghost) (w : witness @ ghost) (i : t @ ghost) (j : t @ ghost) : {why : common | distance_says k body s (distance k body s) why at w i j} @ real =
  let why = distance_told k body s in
  ghost_ (
    let l = outline_sides body in let m = shape_sides s in
    distance_says_def k body s (distance k body s) why at w i j; good_def (distance k body s); distance_def k body s; good_def None;
    if overlap body s then corners_common_def body s why else begin
      no_overlap_told body s at w; smallest_least (flat k l) (flat k m) None i j; flat_item k l i; flat_item k m j; item_def l i; item_def m j;
      match distance k body s, item l i, item m j with Some d, Some a, Some b -> pair_least (on_the_map k a) (on_the_map k b) d | _ -> () end);
  why
