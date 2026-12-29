(* The raster that the code gives is right in each of its cells. *)
open Bigint
open Word_spec
open Gaps_spec
open Plain
open Place_laws
open Rule_plain
open Pile_laws
open Count_laws
open Root_laws

(* The question [q] has the numbers of the line. *)
let[@def] is_asked (l : word list) (q : asked) : bool =
  is_full l && q.low = number_at l 0Z && q.tie = number_at l 2Z && 0Z <= q.tie && q.tie <= 2Z && q.a = number_at l 3Z && 1Z <= q.a && q.b = number_at l 4Z && 1Z <= q.b && q.wide = wide l && q.high = high l
  && far_of q = reach l * reach l

(* {1 One cell} *)

let[@def] found (l : word list) (q : asked) (i : t) (j : t) : four =
  let far = far_of q in
  { p1 = nearest_in q.tie far i (pile_from l true true j i); p2 = nearest_in q.tie far i (pile_from l false true j i);
    p3 = nearest_in q.tie far i (pile_from l true false j (i + 1Z)); p4 = nearest_in q.tie far i (pile_from l false false j (i + 1Z)) }
let[@def] value_given (l : word list) (q : asked) (i : t) (j : t) : t option = if is_valid l i j then Some (Cell_spec.nearest (value_at l i j * q.a) q.b) else value_of q (found l q i j)
let[@def] mark_given (l : word list) (q : asked) (i : t) (j : t) : t = if is_valid l i j then 0Z else mark_of (found l q i j)
let (gap_right @ total) (l : word list) (q : {q : asked | is_asked l q}) (i : {i : t | 0Z <= i && i < wide l}) (j : {j : t | 0Z <= j && j < high l}) : {u : unit | cell_right l i j (value_given l q i j) (Some (mark_given l q i j))} =
  is_asked_def l q; let v = value_given l q i j in let m = mark_given l q i j in value_given_def l q i j; mark_given_def l q i j; cell_right_def l i j v (Some m); is_just_def (Some m) 0Z; is_just_def (Some m) 1Z; is_just_def (Some m) 2Z;
  if is_valid l i j then nearest_is (value_at l i j * q.a) q.b
  else begin
    let f = found l q i j in found_def l q i j; let far = far_of q in let tie = q.tie in
    first_column_def true i; first_column_def false i; quarter_of_def true true; quarter_of_def false true; quarter_of_def true false; quarter_of_def false false;
    Quarter_laws.quarter_is l true true i j tie far; Quarter_laws.quarter_is l false true i j tie far; Quarter_laws.quarter_is l true false i j tie far; Quarter_laws.quarter_is l false false i j tie far;
    value_of_def q f; mark_of_def f; all_empty_def f; no_quarter_def l i j; are_parts_def f; is_part_def f.p1; is_part_def f.p2; is_part_def f.p3; is_part_def f.p4;
    if all_empty f then () else begin filled_right q.a q.b f; is_filled_def l i j (filled q.a q.b f) end
  end

(* {1 One row} *)

(* What stands in the answer for row [j] from column [i] on, with [later] behind it. *)
let[@def] rec row_given (l : word list) (q : asked) (j : t) (i : t) (later : t option list) : t option list = if wide l <= i then later else value_given l q i j :: Some (mark_given l q i j) :: row_given l q j (i + 1Z) later
[@@decreases if wide l <= i then 0Z else wide l - i]
let rec (row_done @ total) (l : word list) (q : {q : asked | is_asked l q}) (j : {j : t | 0Z <= j && j < high l}) (i : {i : t | 0Z <= i && i <= wide l}) (later : t option list) :
    {u : unit | let r = over_row q (far_of q) j i (cells_from l j i) (seen_from l true j i) (seen_from l false j i) (pile_from l true true j (i - 1Z)) (pile_from l false true j (i - 1Z)) later in
      r.ur === pile_from l true false j i && r.lr === pile_from l false false j i && r.told === row_given l q j i later} =
  let row = cells_from l j i in let up = seen_from l true j i in let down = seen_from l false j i in let ul = pile_from l true true j (i - 1Z) in let ll = pile_from l false true j (i - 1Z) in
  cells_from_def l j i; seen_from_def l true j i; seen_from_def l false j i; pile_from_def l true false j i; pile_from_def l false false j i; pile_from_def l true true j i; pile_from_def l false true j i;
  row_given_def l q j i later; over_row_def q (far_of q) j i row up down ul ll later; is_asked_def l q;
  if i = wide l then () else begin row_done l q j (i + 1Z) later; cell_at_def l i j; value_given_def l q i j; mark_given_def l q i j; found_def l q i j end
[@@decreases wide l - i]

(* {1 All rows} *)

let[@def] rec rows_given (l : word list) (q : asked) (j : t) : t option list = if high l <= j then [] else row_given l q j 0Z (rows_given l q (j + 1Z))
[@@decreases if high l <= j then 0Z else high l - j]
let rec (rows_done @ total) (l : word list) (q : {q : asked | is_asked l q}) (j : {j : t | 0Z <= j && j <= high l}) :
    {u : unit | let r = over_rows q (far_of q) j (seen_from l true (j - 1Z) 0Z) (rest_at l (place l 0Z j)) in r.below === seen_from l false (j - 1Z) 0Z && r.answer === rows_given l q j} =
  is_asked_def l q; is_full_def l; let seen = seen_from l true (j - 1Z) 0Z in let w = rest_at l (place l 0Z j) in over_rows_def q (far_of q) j seen w; rows_given_def l q j;
  if j = high l then blanks_are l 0Z
  else begin row_is l j 0Z; renewed l j 0Z; rows_done l q (j + 1Z); pile_from_def l true true j (-1Z); pile_from_def l false true j (-1Z); row_done l q j 0Z (rows_given l q (j + 1Z)) end
[@@decreases high l - j]
let (figures_given @ total) (l : word list) (q : {q : asked | is_asked l q}) : {u : unit | figures q (rest_at l 7Z) === rows_given l q 0Z} =
  is_asked_def l q; is_full_def l; figures_def q (rest_at l 7Z); blanks_are l 0Z; place_def l 0Z 0Z; rows_done l q 0Z

(* {1 The places in the answer} *)

let (spots @ total) (l : word list) (i : t) (j : t) : {u : unit | spot l (i + 1Z) j = spot l i j + 2Z && spot l (wide l) j = spot l 0Z (j + 1Z) && spot l 0Z 0Z = 1Z && spot l i j = 1Z + 2Z * (j * wide l) + 2Z * i} =
  spot_def l (i + 1Z) j; spot_def l i j; spot_def l (wide l) j; spot_def l 0Z (j + 1Z); spot_def l 0Z 0Z
let (spot_up @ total) (l : {l : word list | 0Z <= wide l}) (i : {i : t | 0Z <= i}) (j : {j : t | 0Z <= j}) : {u : unit | 1Z <= spot l i j} = spots l i j; let _ : {u : unit | 0Z <= j * wide l} = () in ()
let rec (row_stands @ total) (l : word list) (q : {q : asked | is_asked l q}) (a : t option list) (j : {j : t | 0Z <= j && j < high l}) (i : {i : t | 0Z <= i && i <= wide l}) (later : {r : t option list | tail a (spot l i j) === row_given l q j i r}) :
    {u : unit | row_right l a j i && tail a (spot l 0Z (j + 1Z)) === later && size (row_given l q j i later) = 2Z * (wide l - i) + size later} =
  is_asked_def l q; is_full_def l; row_given_def l q j i later; row_right_def l a j i; spots l i j; size_def (row_given l q j i later);
  if i = wide l then () else begin
    let o = spot l i j in spot_up l i j; tail_step a o; tail_step a (o + 1Z); gap_right l q i j; size_def (Some (mark_given l q i j) :: row_given l q j (i + 1Z) later); row_stands l q a j (i + 1Z) later
  end
[@@decreases wide l - i]
let rec (rows_stand @ total) (l : word list) (q : {q : asked | is_asked l q}) (a : t option list) (j : {j : t | 0Z <= j && j <= high l && tail a (spot l 0Z j) === rows_given l q j}) : {u : unit | rows_right l a j && size (rows_given l q j) = 2Z * (wide l * (high l - j))} =
  is_asked_def l q; is_full_def l; rows_given_def l q j; rows_right_def l a j; size_def [];
  if j = high l then () else begin row_stands l q a j 0Z (rows_given l q (j + 1Z)); rows_stand l q a (j + 1Z); let _ : {u : unit | wide l * (high l - j) = wide l + wide l * (high l - (j + 1Z))} = () in () end
[@@decreases high l - j]
let (raster_told @ total) (l : word list) (q : {q : asked | is_asked l q}) : {u : unit | raster_right l (Some 0Z :: figures q (rest_at l 7Z))} =
  let r = figures q (rest_at l 7Z) in let a = Some 0Z :: r in figures_given l q; answer_is a; raster_right_def l a; size_def a; spots l 0Z 0Z; is_asked_def l q; is_full_def l; rows_stand l q a 0Z
