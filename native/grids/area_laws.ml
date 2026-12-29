(* What the cells of two outlines are for the points of the plane, and that the area of a cell is that of a trapezium. A point is (x_ / n_, y_ / n_), so each
   point with coordinates that are fractions is one. [lines_of_both] are finitely many lines. *)
open Bigint
open Outline_spec
open Cell_spec
open Parity_laws
open Sort_laws
open Cell_laws
open Row_laws
open Side_laws
open Held_laws
open In_laws
open Good_laws

(* The outline [o] taken [w.n_] times holds the whole point (w.x_, w.y_). *)
let[@def transparent] holds (o : outline) (w : height_spot) : bool = in_outline (outline_times w.n_ o) w.x_ w.y_

(* {1 Cells by their number}  from 0 *)

let[@def] in_cell (l : cell list) (i : t) (w : height_spot) : bool = match cell_at l i with None -> false | Some c -> strictly_in_cell c w
let[@def] held_at (l : cell list) (i : t) : t list = match cell_at l i with None -> [] | Some c -> c.held
let[@def] area_at (l : cell list) (i : t) : bool = match cell_at l i with None -> false | Some c -> has_area c
let rec (area_there @ total) (q : t) (total : t) (l : cell list) (w : {w : height_spot | all_agree q total l w}) (i : {i : t | in_cell l i w}) : {u : unit | area_at l i} =
  all_agree_def q total l w; cell_at_def l i; in_cell_def l i w; area_at_def l i;
  match l with [] -> () | c :: rest -> if i = 0Z then () else begin in_cell_def rest (i - 1Z) w; area_at_def rest (i - 1Z); area_there q total rest w (i - 1Z) end
(* The number of the cell that has the point. *)
let rec (find_cell @ total) (l : cell list) (w : {w : height_spot | having l w <> 0Z}) : {i : t | 0Z <= i && in_cell l i w} =
  ghost_ (having_def l w); match l with [] -> 0Z | c :: rest -> if strictly_in_cell c w then begin ghost_ (cell_at_def l 0Z; in_cell_def l 0Z w); 0Z end
    else begin let i = find_cell rest w in ghost_ (cell_at_def l (i + 1Z); in_cell_def l (i + 1Z) w; in_cell_def rest i w); i + 1Z end

(* {1 Two outlines} *)

let[@def] range_of_both (o : outline) (p : outline) : range =
  let pair = { one = o; two = p } in
  match outline_sides 0Z 1Z o [], outline_sides (-1Z) (-1Z) p [] with
  | e :: k, f :: l -> { pair; bottom_of = most (lowest e.low k) (lowest f.low l); top_of = least (highest e.high k) (highest f.high l) }
  | _ -> { pair; bottom_of = 0Z; top_of = 0Z }
let[@def] lines_of_both (o : outline) (p : outline) : level_line list = lines_in (range_of_both o p)
let (same_both @ total) (o : outline) (p : outline) : {u : unit | let g = range_of_both o p in cells_of_both o p === cells_in g && g.pair.one === o && g.pair.two === p} =
  let g = range_of_both o p in range_of_both_def o p; cells_of_both_def o p; cells_in_def g; sides_of_both_def g.pair;
  match outline_sides 0Z 1Z o [], outline_sides (-1Z) (-1Z) p [] with _ :: _, _ :: _ -> () | _ -> let l = sides_of_both g.pair in strips_def l (strip_height (passing 0Z 0Z l) 0Z 0Z) 0Z 0Z
let (cells_good_both @ total) (o : outline) (p : outline) : {u : unit | all_good (cells_of_both o p)} =
  let g = range_of_both o p in same_both o p; cells_in_def g; both_right g.pair; let l = sides_of_both g.pair in strips_good l (strip_height (passing g.bottom_of g.top_of l) g.bottom_of g.top_of) g.bottom_of g.top_of
(* No point is in two cells. *)
let (once_told @ total) (o : outline) (p : outline) (w : height_spot) : {u : unit | having (cells_of_both o p) w = 0Z || having (cells_of_both o p) w = 1Z} =
  let g = range_of_both o p in same_both o p; let l = sides_of_both g.pair in cells_in_def g; both_right g.pair; between_told 0Z l g.bottom_of g.top_of w
(* At a height without a side an outline has no point. *)
let (odd_needs_side @ total) (g : pair_of) (k : t) (w : {w : height_spot | no_side (sides_of_both g) w}) : {u : unit | not (odd (tally k (sides_of_both g) w))} =
  let l = sides_of_both g in no_side_def l w; tally_def k l w; odd_def 0Z;
  match l with [] -> () | e :: rest -> counts_def e w; spans_def e w;
    if w.y_ < lowest e.low rest * w.n_ then begin lowest_is e.low rest w; none_below k e.low rest w end else begin highest_is e.high rest w; none_above k e.high rest w end
let (none_of_first @ total) (o : outline) (w : {w : height_spot | no_side (outline_sides 0Z 1Z o []) w}) : {u : unit | not (holds o w)} =
  let g = { one = o; two = [] } in sides_of_both_def g; outline_sides_def (-1Z) (-1Z) [] []; outline_in w o;
  if outline_at w.n_ o w.x_ w.y_ then begin let k = part_odd o 0Z 1Z w in odd_is_in o 0Z 1Z k w; odd_of_both g k w; odd_needs_side g k w end else ()
let (none_of_second @ total) (p : outline) (w : {w : height_spot | no_side (outline_sides (-1Z) (-1Z) p []) w}) : {u : unit | not (holds p w)} =
  let g = { one = []; two = p } in sides_of_both_def g; outline_sides_def 0Z 1Z [] (outline_sides (-1Z) (-1Z) p []); outline_in w p;
  if outline_at w.n_ p w.x_ w.y_ then begin let k = part_odd p (-1Z) (-1Z) w in odd_is_in p (-1Z) (-1Z) k w; odd_of_both g k w; odd_needs_side g k w end else ()
let[@def] both_at (l : cell list) (i : t) : bool = match cell_at l i with None -> false | Some c -> in_both c
(* All points of a cell are in both outlines, or none is, as [in_both] says. *)
let (both_told @ total) (o : outline) (p : outline) (w : height_spot) (i : {i : t | in_cell (cells_of_both o p) i w}) :
    {u : unit | both_at (cells_of_both o p) i === (holds o w && holds p w) && area_at (cells_of_both o p) i} =
  let g = range_of_both o p in same_both o p; in_cell_def (cells_of_both o p) i w; both_at_def (cells_of_both o p) i; (match cell_at (cells_of_both o p) i with None -> () | Some c -> in_both_def c);
  let h = In_cell i in fits_def g h w; held_of_def g h; first_filled_told g w h; second_told g w h;
  let l = sides_of_both g.pair in cells_in_def g; both_right g.pair; between_told 0Z l g.bottom_of g.top_of w; area_there 0Z (tally 0Z l w) (cells_of_both o p) w i
(* A point in no cell is not in both, if it is on none of the lines. *)
let (outside_told @ total) (o : outline) (p : outline) (w : {w : height_spot | having (cells_of_both o p) w = 0Z && not (on_lines (lines_of_both o p) w)}) : {u : unit | not (holds o w && holds p w)} =
  let g = range_of_both o p in same_both o p; lines_of_both_def o p; range_of_both_def o p; let k = outline_sides 0Z 1Z o [] in let m = outline_sides (-1Z) (-1Z) p [] in no_side_def k w; no_side_def m w;
  if g.bottom_of * w.n_ <= w.y_ && w.y_ < g.top_of * w.n_ then begin let h = Out in fits_def g h w; held_of_def g h; first_filled_told g w h; one_of_first_def [] end
  else match k, m with
    | [], _ -> none_of_first o w
    | _, [] -> none_of_second p w
    | e :: k, f :: m ->
      let a = lowest e.low k in let b = lowest f.low m in let c = highest e.high k in let d = highest f.high m in most_def a b; least_def c d;
      if w.y_ < a * w.n_ || c * w.n_ <= w.y_ then none_of_first o w else none_of_second p w

(* {1 The area of a cell}  is the mean of its widths at the bottom and at the top, times its height, as for every trapezium. *)

(* [width_at] / (q e.rise w.rise) is how far the line of [w] is to the west of that of [e] at the height p / q. *)
let[@def] width_at (e : side) (w : side) (p : t) (q : t) : t = (e.cut * q + p * e.lean) * w.rise - (w.cut * q + p * w.lean) * e.rise
let (one_line @ total) (c : t) (l : t) (p : t) (q : t) (r : t) (s : t) : {u : unit | c * (2Z * (q * s)) + (p * s + r * q) * l = s * (c * q + p * l) + q * (c * s + r * l)} =
  let _ : {u : unit | c * (2Z * (q * s)) = s * (c * q) + q * (c * s)} = () in let _ : {u : unit | (p * s + r * q) * l = s * (p * l) + q * (r * l)} = () in
  let _ : {u : unit | s * (c * q + p * l) = s * (c * q) + s * (p * l)} = () in let _ : {u : unit | q * (c * s + r * l) = q * (c * s) + q * (r * l)} = () in ()
let (times_both @ total) (s : t) (q : t) (a : t) (b : t) (k : t) (m : {m : t | m = s * a + q * b}) : {u : unit | m * k = s * (a * k) + q * (b * k)} = ()
let (less_both @ total) (s : t) (q : t) (a : t) (b : t) (c : t) (d : t) : {u : unit | (s * a + q * b) - (s * c + q * d) = s * (a - c) + q * (b - d)} = ()
let (mean_lines @ total) (ec : t) (el : t) (er : t) (wc : t) (wl : t) (wr : t) (p : t) (q : t) (r : t) (s : t) :
    {u : unit | (ec * (2Z * (q * s)) + (p * s + r * q) * el) * wr - (wc * (2Z * (q * s)) + (p * s + r * q) * wl) * er
      = s * ((ec * q + p * el) * wr - (wc * q + p * wl) * er) + q * ((ec * s + r * el) * wr - (wc * s + r * wl) * er)} =
  let a = ec * q + p * el in let b = ec * s + r * el in let c = wc * q + p * wl in let d = wc * s + r * wl in
  one_line ec el p q r s; one_line wc wl p q r s; times_both s q a b wr (ec * (2Z * (q * s)) + (p * s + r * q) * el); times_both s q c d er (wc * (2Z * (q * s)) + (p * s + r * q) * wl);
  less_both s q (a * wr) (b * wr) (c * er) (d * er)
let (two_products @ total) (s : t) (q : t) (a : t) (b : t) (c : {c : t | c = a}) (d : {d : t | d = b}) : {u : unit | s * a + q * b = s * c + q * d} = ()
let (mean_width @ total) (e : side) (w : side) (p : t) (q : t) (r : t) (s : t) (m : {m : t | m = p * s + r * q}) (d : {d : t | d = 2Z * (q * s)}) :
    {u : unit | (e.cut * d + m * e.lean) * w.rise - (w.cut * d + m * w.lean) * e.rise = s * width_at e w p q + q * width_at e w r s} =
  mean_lines e.cut e.lean e.rise w.cut w.lean w.rise p q r s; width_at_def e w p q; width_at_def e w r s;
  two_products s q ((e.cut * q + p * e.lean) * w.rise - (w.cut * q + p * w.lean) * e.rise) ((e.cut * s + r * e.lean) * w.rise - (w.cut * s + r * w.lean) * e.rise) (width_at e w p q) (width_at e w r s)
let (from_minus @ total) (p : t) (q : t) (er : t) (wr : t) (ea : {v : t | v = 0Z - p}) (wa : {v : t | v = 0Z - q}) (x : {x : t | x = p * wr - q * er}) : {u : unit | wa * er - ea * wr = x} = ()
(* The width at the middle, from the two items of the cell. *)
let (middle_width @ total) (e : item) (w : item) (a : item) (b : {b : item | let q = At_mid (mid_above a b, mid_below a b) in passes q e && passes q w}) :
    {u : unit | w.above * e.below - e.above * w.below = b.below * width_at e.of_ w.of_ a.above a.below + a.below * width_at e.of_ w.of_ b.above b.below && e.below = e.of_.rise && w.below = w.of_.rise} =
  let m = mid_above a b in let d = mid_below a b in let q = At_mid (m, d) in let f = e.of_ in let v = w.of_ in passes_def q e; passes_def q w;
  let x = b.below * width_at f v a.above a.below + a.below * width_at f v b.above b.below in
  let _ : {u : unit | x = (f.cut * d + m * f.lean) * v.rise - (v.cut * d + m * v.lean) * f.rise} = mean_width f v a.above a.below b.above b.below m d in
  from_minus (f.cut * d + m * f.lean) (v.cut * d + m * v.lean) f.rise v.rise e.above w.above x
let (trapezium @ total) (c : {c : cell | good_cell c}) :
    {u : unit | let e = c.to_east.of_ in let w = c.to_west.of_ in let a = c.bottom in let b = c.top in let f = cell_area c in
      f.n = (b.below * width_at e w a.above a.below + a.below * width_at e w b.above b.below) * (b.above * a.below - a.above * b.below)
      && f.d = (w.rise * e.rise) * (2Z * (a.below * b.below)) * (b.below * a.below) && 0Z <= f.n && 0Z < f.d} =
  area_up c; good_cell_def c; cell_area_def c; middle_width c.to_east c.to_west c.bottom c.top
let rec (good_at @ total) (l : {l : cell list | all_good l}) (i : t) : {u : unit | match cell_at l i with None -> true | Some c -> good_cell c} =
  all_good_def l; cell_at_def l i; match l with [] -> () | _ :: rest -> if i = 0Z then () else good_at rest (i - 1Z)

(* {1 Sums of areas}  have a denominator above 0 and are not below 0. *)

let[@def transparent] is_area (f : fraction) : bool = 0Z <= f.n && 0Z < f.d
let (plus_up @ total) (a : {f : fraction | is_area f}) (b : {f : fraction | is_area f}) : {u : unit | let r = plus a b in is_area r && r.n * (a.d * b.d) = (a.n * b.d + b.n * a.d) * r.d && ((r.n = 0Z) === (a.n = 0Z && b.n = 0Z))} =
  plus_def a b; Point_laws.product a.n b.d; Point_laws.product b.n a.d; Point_laws.product a.d b.d
let rec (both_sum_up @ total) (l : {l : cell list | all_good l}) : {u : unit | is_area (both_sum l)} =
  all_good_def l; both_sum_def l; nothing_def (); match l with [] -> () | c :: rest -> both_sum_up rest; area_up c; plus_up (cell_area c) (both_sum rest)
let (shared_up @ total) (o : outline) (p : outline) : {u : unit | is_area (shared_area o p)} = shared_area_def o p; cells_good_both o p; both_sum_up (cells_of_both o p)
