(* What the cells of an outline, and of two outlines, are for the points of the plane. A point is (x_ / n_, y_ / n_), so each point with coordinates
   that are fractions is one. [lines_of] are finitely many lines. *)
open Bigint
open Shape_spec
open Cell_spec
open Parity_laws
open Sort_laws
open Cell_laws
open Row_laws
open Side_laws
open Held_laws
open In_laws
open Good_laws
open Frame_laws

(* The outline [o] taken [w.n_] times holds the whole point (w.x_, w.y_). *)
let[@def transparent] fills (fill : fill) (o : outline) (w : height_spot) : bool = is_filled fill (outline_times w.n_ o) w.x_ w.y_
let[@def transparent] holds (o : outline) (w : height_spot) : bool = in_outline (outline_times w.n_ o) w.x_ w.y_

(* {1 One outline} *)

let[@def] range_of (o : outline) : range =
  let pair = { one = o; two = [] } in match outline_sides 0Z 1Z o [] with [] -> { pair = pair; bottom_of = 0Z; top_of = 0Z } | e :: rest -> { pair = pair; bottom_of = lowest e.low rest; top_of = highest e.high rest }
let[@def] lines_of (o : outline) : level_line list = lines_in (range_of o)
let (same_cells @ total) (o : outline) : {u : unit | let g = range_of o in cells_of o === cells_in g && g.pair.one === o && g.pair.two === [] && sides_of_both g.pair === outline_sides 0Z 1Z o []} =
  let g = range_of o in range_of_def o; cells_of_def o; cells_in_def g; sides_of_both_def g.pair; outline_sides_def (-1Z) (-1Z) [] []; let l = outline_sides 0Z 1Z o [] in
  match l with [] -> strips_def l (strip_height (passing 0Z 0Z l) 0Z 0Z) 0Z 0Z | _ -> ()
(* A point in a cell, with the number of the cell from 0. *)
let[@def] in_cell (l : cell list) (i : t) (w : height_spot) : bool = match cell_at l i with None -> false | Some c -> strictly_in_cell c w
let[@def] held_at (l : cell list) (i : t) : passed = match cell_at l i with None -> start () | Some c -> c.held
let[@def] area_at (l : cell list) (i : t) : bool = match cell_at l i with None -> false | Some c -> has_area c

let rec (area_there @ total) (q : sum) (total : t) (l : cell list) (w : {w : height_spot | all_agree q total l w}) (i : {i : t | in_cell l i w}) : {u : unit | area_at l i} =
  all_agree_def q total l w; cell_at_def l i; in_cell_def l i w; area_at_def l i;
  match l with [] -> () | c :: rest -> if i = 0Z then () else begin in_cell_def rest (i - 1Z) w; area_at_def rest (i - 1Z); area_there q total rest w (i - 1Z) end
(* All points of a cell are in the shape or none, in each of the three ways, as what is to the east of the cell says. *)
let (cell_told @ total) (fill : fill) (o : outline) (w : height_spot) (i : {i : t | in_cell (cells_of o) i w}) : {u : unit | is_in fill (held_at (cells_of o) i) === fills fill o w && area_at (cells_of o) i} =
  let g = range_of o in same_cells o; in_cell_def (cells_of o) i w; held_at_def (cells_of o) i; let h = In_cell i in fits_def g h w; held_of_def g h; filled_told fill g w h;
  let l = sides_of_both g.pair in cells_in_def g; both_right g.pair; between_told Weighted l g.bottom_of g.top_of w; area_there Weighted (tally Weighted l w) (cells_of o) w i
(* A point in no cell is not in the shape, if it is on none of the lines. *)
let (outside_told @ total) (fill : fill) (o : outline) (w : {w : height_spot | having (cells_of o) w = 0Z && not (on_lines (lines_of o) w)}) : {u : unit | not (fills fill o w)} =
  let g = range_of o in same_cells o; lines_of_def o; range_of_def o; let h = Out in fits_def g h w; held_of_def g h; no_side_def (sides_of_both g.pair) w; filled_told fill g w h;
  start_def (); is_in_def fill (start ()); one_of_first_def []; one_round_def [] []
(* No point is in two cells. *)
let (once_told @ total) (o : outline) (w : height_spot) : {u : unit | having (cells_of o) w = 0Z || having (cells_of o) w = 1Z} =
  let g = range_of o in same_cells o; let l = sides_of_both g.pair in cells_in_def g; both_right g.pair; between_told Weighted l g.bottom_of g.top_of w
(* The number of the cell that has the point. *)
let rec (find_cell @ total) (l : cell list) (w : {w : height_spot | having l w <> 0Z}) : {i : t | 0Z <= i && in_cell l i w} =
  ghost_ (having_def l w); match l with [] -> 0Z | c :: rest -> if strictly_in_cell c w then begin ghost_ (cell_at_def l 0Z; in_cell_def l 0Z w); 0Z end
    else begin let i = find_cell rest w in ghost_ (cell_at_def l (i + 1Z); in_cell_def l (i + 1Z) w; in_cell_def rest i w); i + 1Z end
let (cells_good @ total) (o : outline) : {u : unit | all_good (cells_of o)} = let g = range_of o in same_cells o; cells_in_def g; both_right g.pair; let l = sides_of_both g.pair in strips_good l (strip_height (passing g.bottom_of g.top_of l) g.bottom_of g.top_of) g.bottom_of g.top_of

(* {1 The three ways} *)

let[@def transparent] ways_agree (o : outline) (w : height_spot) : bool = not (differ (fills Odd o w) (fills Round o w)) && not (differ (fills Odd o w) (fills Side o w))
let rec (alike_at @ total) (l : {l : cell list | all_alike l}) (i : {i : t | area_at l i}) : {u : unit | match cell_at l i with None -> false | Some c -> alike c} =
  all_alike_def l; cell_at_def l i; area_at_def l i; match l with [] -> () | _ :: rest -> if i = 0Z then () else begin area_at_def rest (i - 1Z); alike_at rest (i - 1Z) end
let (same_told @ total) (o : {o : outline | all_alike (cells_of o)}) (w : {w : height_spot | not (on_lines (lines_of o) w)}) : {u : unit | ways_agree o w} =
  let l = cells_of o in
  if having l w = 0Z then begin outside_told Odd o w; outside_told Round o w; outside_told Side o w end
  else begin let i = find_cell l w in cell_told Odd o w i; cell_told Round o w i; cell_told Side o w i; alike_at l i; held_at_def l i; match cell_at l i with None -> () | Some c -> alike_def c end
let rec (unlike_cell @ total) (l : {l : cell list | not (all_alike l) && all_good l}) : {i : t | 0Z <= i && area_at l i && (match cell_at l i with None -> false | Some c -> not (alike c) && good_cell c)} =
  ghost_ (all_alike_def l; all_good_def l); match l with [] -> 0Z | c :: rest -> if not (alike c) && has_area c then begin ghost_ (cell_at_def l 0Z; area_at_def l 0Z); 0Z end
    else begin let i = unlike_cell rest in ghost_ (cell_at_def l (i + 1Z); area_at_def l (i + 1Z); area_at_def rest i); i + 1Z end
type inside = { cell_no : t; at_spot : height_spot }
(* When they are not the same, some cell with an area has a point on which they differ, and by [cell_told] they differ on all of its points. *)
let (unlike_told @ total) (o : {o : outline | not (all_alike (cells_of o))}) : {r : inside | in_cell (cells_of o) r.cell_no r.at_spot && not (ways_agree o r.at_spot)} =
  let l = cells_of o in ghost_ (cells_good o); let i = unlike_cell l in ghost_ (area_at_def l i; held_at_def l i);
  match cell_at l i with
  | None -> { cell_no = 0Z; at_spot = { x_ = 0Z; y_ = 0Z; n_ = 1Z } }
  | Some c -> let w = middle c in ghost_ (has_middle c; in_cell_def l i w; cell_told Odd o w i; cell_told Round o w i; cell_told Side o w i; alike_def c); { cell_no = i; at_spot = w }

(* {1 Two outlines} *)

let[@def] range_of_both (o : outline) (p : outline) : range =
  let pair = { one = o; two = p } in
  match outline_sides 0Z 1Z o [], outline_sides (-1Z) (-1Z) p [] with
  | e :: k, f :: l -> { pair = pair; bottom_of = most (lowest e.low k) (lowest f.low l); top_of = least (highest e.high k) (highest f.high l) }
  | _ -> { pair = pair; bottom_of = 0Z; top_of = 0Z }
let[@def] lines_of_both (o : outline) (p : outline) : level_line list = lines_in (range_of_both o p)
let (same_both @ total) (o : outline) (p : outline) : {u : unit | let g = range_of_both o p in cells_of_both o p === cells_in g && g.pair.one === o && g.pair.two === p} =
  let g = range_of_both o p in range_of_both_def o p; cells_of_both_def o p; cells_in_def g; sides_of_both_def g.pair;
  match outline_sides 0Z 1Z o [], outline_sides (-1Z) (-1Z) p [] with _ :: _, _ :: _ -> () | _ -> let l = sides_of_both g.pair in strips_def l (strip_height (passing 0Z 0Z l) 0Z 0Z) 0Z 0Z
let (cells_good_both @ total) (o : outline) (p : outline) : {u : unit | all_good (cells_of_both o p)} =
  let g = range_of_both o p in same_both o p; cells_in_def g; both_right g.pair; let l = sides_of_both g.pair in strips_good l (strip_height (passing g.bottom_of g.top_of l) g.bottom_of g.top_of) g.bottom_of g.top_of
(* At a height without a side an outline has no point. *)
let (odd_needs_side @ total) (g : pair_of) (k : t) (w : {w : height_spot | no_side (sides_of_both g) w}) : {u : unit | not (odd (tally (Of_part k) (sides_of_both g) w))} =
  let q = Of_part k in let l = sides_of_both g in no_side_def l w; tally_def q l w; odd_def 0Z;
  match l with [] -> () | e :: rest -> counts_def e w; spans_def e w;
    if w.y_ < lowest e.low rest * w.n_ then begin lowest_is e.low rest w; none_below q e.low rest w end else begin highest_is e.high rest w; none_above q e.high rest w end
let (none_of_first @ total) (o : outline) (w : {w : height_spot | no_side (outline_sides 0Z 1Z o []) w}) : {u : unit | not (holds o w)} =
  let g = { one = o; two = [] } in sides_of_both_def g; outline_sides_def (-1Z) (-1Z) [] []; outline_in w o;
  if outline_at w.n_ o w.x_ w.y_ then begin let k = part_odd o 0Z 1Z w in odd_is_in o 0Z 1Z k w; odd_of_both g k w; odd_needs_side g k w end else ()
let (none_of_second @ total) (p : outline) (w : {w : height_spot | no_side (outline_sides (-1Z) (-1Z) p []) w}) : {u : unit | not (holds p w)} =
  let g = { one = []; two = p } in sides_of_both_def g; outline_sides_def 0Z 1Z [] (outline_sides (-1Z) (-1Z) p []); outline_in w p;
  if outline_at w.n_ p w.x_ w.y_ then begin let k = part_odd p (-1Z) (-1Z) w in odd_is_in p (-1Z) (-1Z) k w; odd_of_both g k w; odd_needs_side g k w end else ()

let rec (common_cell @ total) (l : {l : cell list | some_common l && all_good l}) : {i : t | 0Z <= i && area_at l i && (match cell_at l i with None -> false | Some c -> one_of_first c.held.odd && one_of_second c.held.odd && good_cell c)} =
  ghost_ (some_common_def l; all_good_def l); match l with [] -> 0Z | c :: rest -> if has_area c && one_of_first c.held.odd && one_of_second c.held.odd then begin ghost_ (cell_at_def l 0Z; area_at_def l 0Z); 0Z end
    else begin let i = common_cell rest in ghost_ (cell_at_def l (i + 1Z); area_at_def l (i + 1Z); area_at_def rest i); i + 1Z end
(* A cell of two outlines: all its points are in both, or none is. *)
let (both_told @ total) (o : outline) (p : outline) (w : height_spot) (i : {i : t | in_cell (cells_of_both o p) i w}) :
    {u : unit | one_of_first (held_at (cells_of_both o p) i).odd === holds o w && one_of_second (held_at (cells_of_both o p) i).odd === holds p w && area_at (cells_of_both o p) i} =
  let g = range_of_both o p in same_both o p; in_cell_def (cells_of_both o p) i w; held_at_def (cells_of_both o p) i; let h = In_cell i in fits_def g h w; held_of_def g h; first_filled_told g w h; second_told g w h;
  let l = sides_of_both g.pair in cells_in_def g; both_right g.pair; between_told Weighted l g.bottom_of g.top_of w; area_there Weighted (tally Weighted l w) (cells_of_both o p) w i
(* When they share an area, a cell with an area has a point that is in both, and by [both_told] all of its points are. *)
let (shared_told @ total) (o : outline) (p : {p : outline | share_area o p}) : {r : inside | in_cell (cells_of_both o p) r.cell_no r.at_spot && area_at (cells_of_both o p) r.cell_no && holds o r.at_spot && holds p r.at_spot} =
  let l = cells_of_both o p in ghost_ (share_area_def o p; cells_good_both o p); let i = common_cell l in ghost_ (area_at_def l i; held_at_def l i);
  match cell_at l i with
  | None -> { cell_no = 0Z; at_spot = { x_ = 0Z; y_ = 0Z; n_ = 1Z } }
  | Some c -> let w = middle c in ghost_ (has_middle c; in_cell_def l i w; both_told o p w i); { cell_no = i; at_spot = w }
let rec (not_common @ total) (l : {l : cell list | not (some_common l)}) (i : {i : t | area_at l i}) : {u : unit | not (one_of_first (held_at l i).odd && one_of_second (held_at l i).odd)} =
  some_common_def l; cell_at_def l i; area_at_def l i; held_at_def l i; match l with [] -> () | _ :: rest -> if i = 0Z then () else begin area_at_def rest (i - 1Z); held_at_def rest (i - 1Z); not_common rest (i - 1Z) end
(* When they do not, the points that are in both are on finitely many lines. *)
let (apart_told @ total) (o : outline) (p : {p : outline | not (share_area o p)}) (w : {w : height_spot | not (on_lines (lines_of_both o p) w)}) : {u : unit | not (holds o w && holds p w)} =
  let l = cells_of_both o p in share_area_def o p;
  if having l w <> 0Z then begin let i = find_cell l w in both_told o p w i; not_common l i end
  else begin
    let g = range_of_both o p in same_both o p; lines_of_both_def o p; range_of_both_def o p; let k = outline_sides 0Z 1Z o [] in let m = outline_sides (-1Z) (-1Z) p [] in no_side_def k w; no_side_def m w;
    if g.bottom_of * w.n_ <= w.y_ && w.y_ < g.top_of * w.n_ then begin
      let h = Out in fits_def g h w; held_of_def g h; first_filled_told g w h; start_def (); one_of_first_def [] end
    else match k, m with
      | [], _ -> none_of_first o w
      | _, [] -> none_of_second p w
      | e :: k, f :: m ->
        let a = lowest e.low k in let b = lowest f.low m in let c = highest e.high k in let d = highest f.high m in most_def a b; least_def c d;
        if w.y_ < a * w.n_ || c * w.n_ <= w.y_ then none_of_first o w else none_of_second p w
  end
