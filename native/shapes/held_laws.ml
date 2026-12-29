(* What was passed east of a point says whether the point is in the shape, for each of the three ways and for a shape beside another one. *)
open Bigint
open Shape_spec
open Cell_spec
open Point_laws
open Parity_laws
open Sort_laws
open Row_laws
open Cell_laws
open Side_laws

(* {1 Far west}  A ring goes north as often as it goes south, so west of all its sides at one height nothing is left. *)

let[@def] north_of (c : corner) (w : height_spot) : t = if w.y_ < w.n_ * c.y then 1Z else 0Z
let[@def] west_adds (q : sum) (p : t) (r : t) (wt : t) (d : t) (m : t) : bool =
  match q with Of_part k -> if k = p then alike_ (odd m) (odd d) else m = 0Z | Of_ring (k, s) -> m = (if k = p && s = r then d else 0Z) | Weighted -> m = wt * d
let (one_west @ total) (q : sum) (p : t) (r : t) (wt : t) (e : edge) (more : side list) (w : {w : height_spot | all_east (sides_of p r wt [ e ] more) w}) :
    {u : unit | all_east more w && west_adds q p r wt (north_of e.b w - north_of e.a w) (tally q (sides_of p r wt [ e ] more) w - tally q more w)} =
  let all = sides_of p r wt [ e ] more in sides_of_def p r wt [ e ] more; sides_of_def p r wt [] more; north_of_def e.a w; north_of_def e.b w; let d = north_of e.b w - north_of e.a w in let m = tally q all w - tally q more w in
  west_adds_def q p r wt d m; odd_def m; odd_def d; all_east_def all w; tally_def q all w; scaled w.n_ e.a.y e.b.y; scaled w.n_ e.b.y e.a.y;
  if e.a.y < e.b.y then begin let s = upright p r wt 1Z e.a e.b in upright_def p r wt 1Z e.a e.b; weight_at_def q s; counts_def s w; spans_def s w end
  else if e.b.y < e.a.y then begin let s = upright p r wt (-1Z) e.b e.a in upright_def p r wt (-1Z) e.b e.a; weight_at_def q s; counts_def s w; spans_def s w end else ()
let (west_sum @ total) (q : sum) (p : t) (r : t) (wt : t) (d1 : t) (m1 : {m : t | west_adds q p r wt d1 m}) (d2 : t) (m2 : {m : t | west_adds q p r wt d2 m}) : {u : unit | west_adds q p r wt (d1 + d2) (m1 + m2)} =
  west_adds_def q p r wt d1 m1; west_adds_def q p r wt d2 m2; west_adds_def q p r wt (d1 + d2) (m1 + m2); odd_sum m1 m2; odd_sum d1 d2; let _ : {u : unit | wt * (d1 + d2) = wt * d1 + wt * d2} = () in ()
let rec (path_west @ total) (q : sum) (p : t) (r : t) (wt : t) (first : corner) (from : corner) (later : ring) (more : side list) (w : {w : height_spot | all_east (sides_of p r wt (path first from later) more) w}) :
    {u : unit | all_east more w && west_adds q p r wt (north_of first w - north_of from w) (tally q (sides_of p r wt (path first from later) more) w - tally q more w)} =
  let l = path first from later in path_def first from later; sides_of_def p r wt l more;
  match later with
  | [] -> one_west q p r wt { a = from; b = first } more w
  | c :: rest ->
    let e = { a = from; b = c } in let next = sides_of p r wt (path first c rest) more in sides_of_def p r wt [ e ] next; sides_of_def p r wt [] next;
    one_west q p r wt e next w; path_west q p r wt first c rest more w;
    west_sum q p r wt (north_of c w - north_of from w) (tally q (sides_of p r wt l more) w - tally q next w) (north_of first w - north_of c w) (tally q next w - tally q more w)
(* Nothing, or an even number. *)
let[@def] is_nothing (q : sum) (m : t) : bool = match q with Of_part _ -> not (odd m) | _ -> m = 0Z
let (nothing_twice @ total) (q : sum) (m : {m : t | is_nothing q m}) (k : {m : t | is_nothing q m}) : {u : unit | is_nothing q (m + k)} = is_nothing_def q m; is_nothing_def q k; is_nothing_def q (m + k); odd_sum m k
let rec (rings_west @ total) (q : sum) (p : t) (g : part) (r : t) (more : side list) (w : {w : height_spot | all_east (part_sides p r g more) w}) : {u : unit | all_east more w && is_nothing q (tally q (part_sides p r g more) w - tally q more w)} =
  part_sides_def p r g more; is_nothing_def q 0Z; odd_def 0Z;
  match g with [] -> () | h :: rest ->
    let wt = if r = 0Z then direction h else 0Z - direction h in let next = part_sides p (r + 1Z) rest more in ring_edges_def h; sides_of_def p r wt [] next;
    (match h with [] -> () | c :: later -> path_west q p r wt c c later next w; let m = tally q (sides_of p r wt (ring_edges h) next) w - tally q next w in west_adds_def q p r wt 0Z m; is_nothing_def q m);
    rings_west q p rest (r + 1Z) more w; nothing_twice q (tally q (sides_of p r wt (ring_edges h) next) w - tally q next w) (tally q next w - tally q more w)
let rec (parts_west @ total) (q : sum) (p : t) (side_step : t) (o : outline) (more : side list) (w : {w : height_spot | all_east (outline_sides p side_step o more) w}) : {u : unit | all_east more w && is_nothing q (tally q (outline_sides p side_step o more) w - tally q more w)} =
  outline_sides_def p side_step o more; is_nothing_def q 0Z; odd_def 0Z;
  match o with [] -> () | g :: rest ->
    let next = outline_sides (p + side_step) side_step rest more in rings_west q p g 0Z next w; parts_west q (p + side_step) side_step rest more w;
    nothing_twice q (tally q (outline_sides p side_step o more) w - tally q next w) (tally q next w - tally q more w)

(* {1 Two outlines}  The parts of [one] are numbered from 0 up and those of [two] from -1 down. *)

type pair_of = { one : outline; two : outline }
let[@def] sides_of_both (o : pair_of) : side list = outline_sides 0Z 1Z o.one (outline_sides (-1Z) (-1Z) o.two [])
let (both_right @ total) (o : pair_of) : {u : unit | Slab_laws.right_sides (sides_of_both o)} =
  let w = { x_ = 0Z; y_ = 0Z; n_ = 1Z } in sides_of_both_def o; Slab_laws.right_sides_def []; outline_sides_told Weighted (-1Z) (-1Z) o.two [] w; outline_sides_told Weighted 0Z 1Z o.one (outline_sides (-1Z) (-1Z) o.two []) w
let (west_of_both_outlines @ total) (q : sum) (o : pair_of) (w : {w : height_spot | all_east (sides_of_both o) w}) : {u : unit | is_nothing q (tally q (sides_of_both o) w)} =
  let l = outline_sides (-1Z) (-1Z) o.two [] in sides_of_both_def o; parts_west q 0Z 1Z o.one l w; parts_west q (-1Z) (-1Z) o.two [] w; tally_def q [] w; nothing_twice q (tally q (sides_of_both o) w - tally q l w) (tally q l w)

(* {1 What was passed}  either east of a cell that has the point, or nothing. *)

type held_by = In_cell of t | Out
type range = { pair : pair_of; bottom_of : t; top_of : t }
let[@def] rec cell_at (l : cell list) (i : t) : cell option = match l with [] -> None | c :: rest -> if i = 0Z then Some c else cell_at rest (i - 1Z)
let[@def] cells_in (g : range) : cell list = let l = sides_of_both g.pair in strips l (strip_height (passing g.bottom_of g.top_of l) g.bottom_of g.top_of) g.bottom_of g.top_of
let[@def] lines_in (g : range) : level_line list = lines_between (sides_of_both g.pair) g.bottom_of g.top_of
let[@def] held_of (g : range) (h : held_by) : passed = match h with In_cell i -> (match cell_at (cells_in g) i with Some c -> c.held | None -> start ()) | Out -> start ()
(* No side is at the height of the point. *)
let[@def] no_side (l : side list) (w : height_spot) : bool = match l with [] -> true | e :: rest -> w.y_ < lowest e.low rest * w.n_ || highest e.high rest * w.n_ <= w.y_
let[@def] fits (g : range) (h : held_by) (w : height_spot) : bool =
  match h with
  | In_cell i -> (match cell_at (cells_in g) i with Some c -> strictly_in_cell c w | None -> false)
  | Out -> having (cells_in g) w = 0Z && not (on_lines (lines_in g) w) && ((g.bottom_of * w.n_ <= w.y_ && w.y_ < g.top_of * w.n_) || no_side (sides_of_both g.pair) w)
let rec (agree_at @ total) (q : sum) (total : t) (l : cell list) (w : {w : height_spot | all_agree q total l w}) (i : {i : t | match cell_at l i with None -> false | Some c -> strictly_in_cell c w}) : {u : unit | match cell_at l i with None -> false | Some c -> agrees c.held q total && has_area c} =
  all_agree_def q total l w; cell_at_def l i; match l with [] -> () | c :: rest -> if i = 0Z then () else agree_at q total rest w (i - 1Z)
let rec (having_up @ total) (l : cell list) (w : height_spot) : {u : unit | 0Z <= having l w} = having_def l w; match l with [] -> () | _ :: rest -> having_up rest w
let (nothing_agrees @ total) (q : sum) (m : {m : t | is_nothing q m}) : {u : unit | agrees (start ()) q m} = nothing_passed q; is_nothing_def q m; odd_def m; agrees_def (start ()) q m; agrees_def (start ()) q 0Z
let (agreed @ total) (g : range) (w : height_spot) (h : {h : held_by | fits g h w}) (q : sum) : {u : unit | agrees (held_of g h) q (tally q (sides_of_both g.pair) w)} =
  let l = sides_of_both g.pair in fits_def g h w; held_of_def g h; cells_in_def g; lines_in_def g; both_right g.pair; between_told q l g.bottom_of g.top_of w;
  match h with
  | In_cell i -> agree_at q (tally q l w) (cells_in g) w i
  | Out ->
    is_nothing_def q 0Z; odd_def 0Z; tally_def q [] w; no_side_def l w;
    (if no_side l w then (match l with [] -> () | e :: rest -> tally_def q l w; counts_def e w; spans_def e w;
      if w.y_ < lowest e.low rest * w.n_ then begin lowest_is e.low rest w; none_below q e.low rest w end else begin highest_is e.high rest w; none_above q e.high rest w end) else ());
    if all_east l w then west_of_both_outlines q g.pair w else (); nothing_agrees q (tally q l w)
