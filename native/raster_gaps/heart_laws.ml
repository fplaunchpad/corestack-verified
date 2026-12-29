(* What a reader expects of an answer, cell by cell. *)
open Bigint
open Word_spec
open Plain
open Rule_plain

(* {1 Each cell} *)

let rec (row_holds @ total) (l : word list) (a : t option list) (j : t) (i : t) (x : {x : t | i <= x && x < wide l && row_right l a j i}) : {u : unit | cell_right l x j (out a (spot l x j)) (out a (spot l x j + 1Z))} =
  row_right_def l a j i; if i = x then () else row_holds l a j (i + 1Z) x
[@@decreases if x < i then 0Z else x - i]
let rec (rows_hold @ total) (l : word list) (a : t option list) (j : t) (x : {x : t | 0Z <= x && x < wide l}) (y : {y : t | j <= y && y < high l && rows_right l a j}) : {u : unit | cell_right l x y (out a (spot l x y)) (out a (spot l x y + 1Z))} =
  rows_right_def l a j; if j = y then row_holds l a j 0Z x else rows_hold l a (j + 1Z) x y
[@@decreases if y < j then 0Z else y - j]
(* The answer has a raster, so the question is not refused. *)
let[@def] is_answered (a : t option list) : bool = gives a 0Z 0Z
let (each_cell @ total) (l : word list) (a : {a : t option list | right l a && is_answered a}) (x : {x : t | 0Z <= x && x < wide l}) (y : {y : t | 0Z <= y && y < high l}) :
    {u : unit | cell_right l x y (out a (spot l x y)) (out a (spot l x y + 1Z)) && size a = 1Z + 2Z * (wide l * high l)} =
  is_answered_def a; right_def l a; raster_right_def l a; alone_def a 2Z; alone_def a 11Z; alone_def a 12Z; alone_def a 13Z; alone_def a 14Z; alone_def a 15Z; gives_def a 0Z 0Z;
  gives_def a 0Z 2Z; gives_def a 0Z 11Z; gives_def a 0Z 12Z; gives_def a 0Z 13Z; gives_def a 0Z 14Z; gives_def a 0Z 15Z; rows_hold l a 0Z x y

(* {1 The nearest cell}  No valid cell of the quarter is nearer than [nearest], and one is as near. When it is 0, none is in reach. *)

let rec (count_in_up @ total) (l : word list) (i : t) (j : t) (q : quarter) (n : t) (m : among) (x : t) (y : t) (z : t) : {u : unit | 0Z <= count_in l i j q n m x y && (not (0Z <= z && z <= y && is_picked l i j q n m x z) || 1Z <= count_in l i j q n m x y)} =
  count_in_def l i j q n m x y; if y < 0Z then () else count_in_up l i j q n m x (y - 1Z) z
[@@decreases if y < 0Z then 0Z else y + 1Z]
let rec (count_to_up @ total) (l : word list) (i : t) (j : t) (q : quarter) (n : t) (m : among) (x : t) (w : t) (z : {z : t | 0Z <= z && z < high l}) : {u : unit | 0Z <= count_to l i j q n m x && (not (0Z <= w && w <= x && is_picked l i j q n m w z) || 1Z <= count_to l i j q n m x)} =
  count_to_def l i j q n m x; if x < 0Z then () else begin count_in_up l i j q n m x (high l - 1Z) z; count_to_up l i j q n m (x - 1Z) w z end
[@@decreases if x < 0Z then 0Z else x + 1Z]
let rec (first_is @ total) (l : word list) (i : t) (j : t) (q : quarter) (n : {n : t | 1Z <= n}) (last : t) (d : {d : t | n <= d && d <= last && 1Z <= count l i j q d All}) : {u : unit | let p = nearest_from l i j q n last in n <= p && p <= d && 1Z <= count l i j q p All} =
  nearest_from_def l i j q n last; if 1Z <= count l i j q n All then () else first_is l i j q (n + 1Z) last d
[@@decreases if last < n then 0Z else last - n + 1Z]
let rec (first_within @ total) (l : word list) (i : t) (j : t) (q : quarter) (n : {n : t | 1Z <= n}) (last : t) : {u : unit | let p = nearest_from l i j q n last in p = 0Z || (n <= p && p <= last && 1Z <= count l i j q p All)} =
  nearest_from_def l i j q n last; if last < n then () else if 1Z <= count l i j q n All then () else first_within l i j q (n + 1Z) last
[@@decreases if last < n then 0Z else last - n + 1Z]
let (nearest_told @ total) (l : word list) (i : t) (j : {j : t | not (is_valid l i j)}) (q : quarter) (x : {x : t | 0Z <= x && x < wide l}) (y : {y : t | 0Z <= y && y < high l && is_valid l x y && in_quarter q i j x y}) :
    {u : unit | let p = nearest l i j q in let d = distance i j x y in 0Z <= p && p <= reach l * reach l && (if d <= reach l * reach l then 1Z <= p && p <= d else p = 0Z || p < d)} =
  let d = distance i j x y in let last = reach l * reach l in let _ : {u : unit | 0Z <= reach l * reach l} = () in nearest_def l i j q; first_within l i j q 1Z last; Quarter_laws.apart i j x y;
  if d <= last then begin is_picked_def l i j q d All x y; is_among_def All i j x y; count_def l i j q d All; count_to_up l i j q d All (wide l - 1Z) x y; first_is l i j q 1Z last d end else ()
(* The mark is 2 when no valid cell is in reach. One such cell in any quarter is enough for a number. *)
let (reached_is_filled @ total) (l : word list) (a : {a : t option list | right l a && is_answered a}) (i : {i : t | 0Z <= i && i < wide l}) (j : {j : t | 0Z <= j && j < high l}) (q : quarter)
    (x : {x : t | 0Z <= x && x < wide l}) (y : {y : t | 0Z <= y && y < high l && is_valid l x y && in_quarter q i j x y && distance i j x y <= reach l * reach l}) : {u : unit | not (is_just (out a (spot l i j + 1Z)) 2Z) && not (out a (spot l i j) === None)} =
  each_cell l a i j; let v = out a (spot l i j) in let m = out a (spot l i j + 1Z) in cell_right_def l i j v m; is_just_def m 2Z; is_just_def m 0Z; is_just_def m 1Z; if is_valid l i j then () else begin nearest_told l i j q x y; no_quarter_def l i j end
(* A valid cell comes back as it is, but for the scale, whatever the others are. With the scale 1 / 1 it is the same number. *)
let (valid_is_kept @ total) (l : word list) (a : {a : t option list | right l a && is_answered a}) (i : {i : t | 0Z <= i && i < wide l}) (j : {j : t | 0Z <= j && j < high l && is_valid l i j}) :
    {u : unit | is_just (out a (spot l i j + 1Z)) 0Z && (match out a (spot l i j) with Some k -> is_nearest (value_at l i j * number_at l 3Z) (number_at l 4Z) k && (number_at l 3Z <> 1Z || number_at l 4Z <> 1Z || k = value_at l i j) | None -> false)} =
  each_cell l a i j; let v = out a (spot l i j) in cell_right_def l i j v (out a (spot l i j + 1Z)); match v with Some k -> is_nearest_def (value_at l i j * number_at l 3Z) (number_at l 4Z) k | None -> ()

(* {1 What a gap holds}  One gap is another: a number below [low] in the place of M, or the other way round, changes no answer. *)

let[@def] rec put (l : word list) (p : t) (w : word) : word list = match l with [] -> [] | x :: r -> if p <= 0Z then w :: r else x :: put r (p - 1Z) w
let[@def] is_gap (low : t) (w : word) : bool = match w with Word None -> true | Word (Some v) -> v < low && not (too_far v) | Odd -> false
let rec (row_same @ total) (low : t) (n : t) (l : word list) (p : {p : t | 0Z <= p && is_gap low (word_at l p)}) (w : {w : word | is_gap low w}) :
    {u : unit | let g = Gaps_spec.take_row low n l in let h = Gaps_spec.take_row low n (put l p w) in g.row === h.row && h.behind === (if p < n then g.behind else put g.behind (if n <= 0Z then p else p - n) w) && (p < n || is_gap low (word_at g.behind (if n <= 0Z then p else p - n)))} =
  let k = put l p w in Gaps_spec.take_row_def low n l; Gaps_spec.take_row_def low n k; put_def l p w; word_at_def l p; is_gap_def low (word_at l p); is_gap_def low w; Gaps_spec.valid_in_def low w; Gaps_spec.valid_in_def low (word_at l p);
  if n <= 0Z then () else match l with [] -> put_def [] (p - n) w | x :: r -> if p = 0Z then () else row_same low (n - 1Z) r (p - 1Z) w
[@@decreases if n <= 0Z then 0Z else n]
let rec (rows_same @ total) (q : Gaps_spec.asked) (far : t) (j : t) (seen : Gaps_spec.cell option list) (l : word list) (p : {p : t | 0Z <= p && is_gap q.low (word_at l p)}) (w : {w : word | is_gap q.low w}) :
    {u : unit | Gaps_spec.over_rows q far j seen (put l p w) === Gaps_spec.over_rows q far j seen l} =
  Gaps_spec.over_rows_def q far j seen l; Gaps_spec.over_rows_def q far j seen (put l p w);
  if q.high <= j then () else begin
    let n = q.wide in row_same q.low n l p w; let g = Gaps_spec.take_row q.low n l in let up = Gaps_spec.renew j g.row seen in if p < n then () else rows_same q far (j + 1Z) up g.behind (if n <= 0Z then p else p - n) w end
[@@decreases if q.high <= j then 0Z else q.high - j]
let rec (checks_same @ total) (low : t) (n : t) (l : word list) (p : {p : t | 0Z <= p && is_gap low (word_at l p)}) (w : {w : word | is_gap low w}) :
    {u : unit | Question_spec.all_cells n (put l p w) === Question_spec.all_cells n l && Question_spec.some_wide (put l p w) === Question_spec.some_wide l} =
  let k = put l p w in Question_spec.all_cells_def n k; Question_spec.all_cells_def n l; Question_spec.some_wide_def k; Question_spec.some_wide_def l; put_def l p w; word_at_def l p; let v = word_at l p in is_gap_def low v; is_gap_def low w;
  (match v with Word (Some v) -> Rule_laws.wide_is v | _ -> ()); (match w with Word (Some v) -> Rule_laws.wide_is v | _ -> ());
  match l with [] -> () | _ :: r -> if p = 0Z then () else checks_same low (n - 1Z) r (p - 1Z) w
let[@def] line_of (q : Gaps_spec.asked) (cells : word list) : word list = Word (Some q.low) :: Word q.reach :: Word (Some q.tie) :: Word (Some q.a) :: Word (Some q.b) :: Word (Some q.wide) :: Word (Some q.high) :: cells
let (gap_is_gap @ total) (q : Gaps_spec.asked) (cells : word list) (p : {p : t | 0Z <= p && is_gap q.low (word_at cells p)}) (w : {w : word | is_gap q.low w}) : {u : unit | Question_spec.reply (line_of q (put cells p w)) === Question_spec.reply (line_of q cells)} =
  let k = put cells p w in line_of_def q cells; line_of_def q k; Question_spec.reply_def (line_of q cells); Question_spec.reply_def (line_of q k); checks_same q.low (q.wide * q.high) cells p w;
  Question_spec.answer_def q cells; Question_spec.answer_def q k; Question_spec.refusal_def q cells; Question_spec.refusal_def q k; Gaps_spec.figures_def q cells; Gaps_spec.figures_def q k; rows_same q (Gaps_spec.far_of q) 0Z (Gaps_spec.blanks q.wide) cells p w

(* {1 For lean/Asked.lean}  The four quarters of each gap in an answer meet what its theorems ask for. *)

let (quarter_named @ total) (q : quarter) : {s : bool * bool | let up, left = s in Count_laws.quarter_of up left === q} =
  Count_laws.quarter_of_def true true; Count_laws.quarter_of_def false true; Count_laws.quarter_of_def true false; Count_laws.quarter_of_def false false;
  match q with Upper_left -> true, true | Lower_left -> false, true | Upper_right -> true, false | Lower_right -> false, false
let (for_lean @ total) (l : word list) (a : {a : t option list | right l a && is_answered a}) (i : {i : t | 0Z <= i && i < wide l}) (j : {j : t | 0Z <= j && j < high l && not (is_valid l i j)}) (q : quarter) :
    {u : unit | let t_ = top l i j q in let m = many l i j q in let n = squared l i j q in 1Z <= number_at l 3Z && 1Z <= number_at l 4Z && 1Z <= n && ((m = 0Z && t_ = 0Z) || 1Z <= m) && (m = 0Z) === (nearest l i j q = 0Z)} =
  is_answered_def a; right_def l a; alone_def a 2Z; alone_def a 11Z; alone_def a 12Z; alone_def a 13Z; alone_def a 14Z; alone_def a 15Z; gives_def a 0Z 0Z; gives_def a 0Z 2Z; gives_def a 0Z 11Z; gives_def a 0Z 12Z; gives_def a 0Z 13Z; gives_def a 0Z 14Z; gives_def a 0Z 15Z;
  Rule_laws.numbers_are l; let up, left = quarter_named q in many_def l i j q; top_def l i j q; squared_def l i j q;
  match Rule_laws.question_in l with
  | None -> ()
  | Some g ->
    is_question_def l; bad_scale_def l; bad_size_def l; outside_def 1Z g.Gaps_spec.a 1_000_000_000Z; outside_def 1Z g.Gaps_spec.b 1_000_000_000Z; outside_def 0Z g.Gaps_spec.tie 2Z; Raster_laws.is_asked_def l g; Gaps_spec.far_of_def g; reach_def l; Pile_laws.is_full_def l;
    Rule_laws.quarter_fraction l g i j up left; Rule_laws.is_fraction_def (top l i j q) (many l i j q) (squared l i j q); Quarter_laws.quarter_is l up left i j g.Gaps_spec.tie (Gaps_spec.far_of g)
