(* The mean of section 2b is right by the second statement, and no other answer is. *)
open Bigint
open Word_spec
open Asked_spec
open Range_spec
open Rain_spec
open Cells_spec
open Reading_laws
open Plain
open Plain_range
open Plain_rain
open Plain_cells
open Range_laws
open Score_laws
open Rain_laws

(* {1 One cell}  Its days have the numbers of all days. *)

let rec (same_days @ total) (i : t) (l : day_rain list) : {u : unit | days_in (only_cell i l) === days_in l} = only_cell_def i l; days_in_def l; days_in_def (only_cell i l); match l with [] -> () | _ :: r -> same_days i r
let (cell_sound @ total) (q : {q : cells_asked | is_sound_rain q.each && 1Z <= q.fine}) (days : {d : day_rain list | days_in d === days_in q.each.days}) (i : t) : {u : unit | is_sound_rain (cell_asked q days i)} =
  is_sound_rain_def q.each; is_sound_rain_def (cell_asked q days i); cell_asked_def q days i; same_days i days

(* {1 The score is the largest number that is reached} *)

let (own_square @ total) (g : {g : t | 0Z <= g}) : {u : unit | g <= g * g} = if g = 0Z then () else (let _ : {u : unit | 0Z <= g * (g - 1Z)} = () in ())
let (square_in @ total) (a : t) (g : {g : t | 0Z <= g}) : {u : unit | (a * a) * g <= (a * g) * (a * g)} =
  own_square g; square_up a; let _ : {u : unit | 0Z <= (a * a) * (g * g - g)} = () in let _ : {u : unit | (a * a) * (g * g) = (a * g) * (a * g)} = () in ()
let (far_square @ total) (h : {h : t | 0Z <= h}) (e : {e : t | 2Z * h + 1Z <= e}) (y : {y : t | 1Z <= y}) : {u : unit | 4Z * (h * h) < e * e * y} =
  squares_grow (2Z * h + 1Z) e; square_up e; let _ : {u : unit | (2Z * h + 1Z) * (2Z * h + 1Z) = 4Z * (h * h) + 4Z * h + 1Z} = () in let _ : {u : unit | 0Z <= (e * e) * (y - 1Z)} = () in ()
let (four_apart @ total) (a : t) (d : t) (v : t) : {u : unit | 4Z * (a * a) * (d * d) * v = 4Z * ((a * a) * (d * d * v))} = ()
let (turned @ total) (e : t) (y : t) : {u : unit | (0Z - e) * (0Z - e) * y = e * e * y} = ()
let (far_in @ total) (a : t) (d : t) (v : t) (h : {h : t | h = a * (d * d) * v}) : {u : unit | h = a * (d * d * v)} = ()
let (ends_reached @ total) (s : {s : scale | 1Z <= s.a && 1Z <= s.b}) (v : {v : t | 1Z <= v}) (d : t) (y : {y : t | 0Z < y}) :
    {u : unit | let m = furthest s v d in 1Z <= m && reaches s v d y (0Z - m) && not (reaches s v d y (m + 1Z))} =
  let m = furthest s v d in furthest_def s v d; let g = d * d * v in square_up d; (if d = 0Z then () else product_up (d * d) v); let h = s.a * g in far_in s.a d v (m - 1Z);
  (if g = 0Z then () else product_up s.a g); square_in s.a g; four_apart s.a d v;
  let k = 2Z * m + 1Z in let e = k * s.b in let _ : {u : unit | 0Z <= k * (s.b - 1Z)} = () in far_square h e y;
  reaches_def s v d y (0Z - m); reaches_def s v d y (m + 1Z); turned e y; let _ : {u : unit | (2Z * (0Z - m) - 1Z) * s.b = 0Z - e} = () in ()
let rec (highest_is @ total) (s : scale) (v : t) (d : t) (y : t) (low : {k : t | reaches s v d y k}) (n : {n : t | 0Z <= n && not (reaches s v d y (low + n + 1Z))}) : {u : unit | is_score s v d y (highest s v d y low n)} =
  highest_def s v d y low n; is_score_def s v d y (highest s v d y low n); if n = 0Z || reaches s v d y (low + n) then () else highest_is s v d y low (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]
let (mark_is @ total) (r : {r : rain_asked | is_sound_rain r}) : {u : unit | let a = told_of r in a.mark === mark_in r && a.level === is_level r} =
  told_is r; mark_in_def r; is_sound_rain_def r; reason_def r; is_level_def r;
  if reason r = 0Z && not (is_level r) then begin
    reason_is r; reason_level_def r; apart_is r; divisor_def r; let n = amount_of r.past in let all = year_sum r r.past in let v = divisor r in let d = n * rain_in_all r r.season - all in let y = spread_sum r r.past n all in
    let s = r.rain_scale in let m = furthest s v d in ends_reached s v d y; highest_is s v d y (0Z - m) (2Z * m);
    (match (told_of r).mark with Some k -> is_score_of_def r k; score_one s v d y k (highest s v d y (0Z - m) (2Z * m)) | None -> ()) end
  else ()

(* {1 The first cell, and the others}  The cell [i] of the others is the cell [i] + 1 of all. *)

let[@def] rec rest_cells (l : day_rain list) : day_rain list = match l with [] -> [] | d :: r -> { day = d.day; rain = (match d.rain with [] -> [] | _ :: s -> s) } :: rest_cells r
let rec (parted_is @ total) (front : day_rain list) (back : day_rain list) (l : day_rain list) :
    {u : unit | parted_from front back l === { first_cell = onto front (only_cell 0Z l); other_cells = onto back (rest_cells l) }} =
  parted_from_def front back l; only_cell_def 0Z l; rest_cells_def l;
  match l with
  | [] -> ()
  | d :: r ->
    rain_at_def 0Z d.rain; let f = { day = d.day; rain = [ rain_at 0Z d.rain ] } in let b = { day = d.day; rain = (match d.rain with [] -> [] | _ :: s -> s) } in
    parted_is (f :: front) (b :: back) r; onto_def (f :: front) (only_cell 0Z r); onto_def (b :: back) (rest_cells r)
let rec (rest_days @ total) (l : day_rain list) : {u : unit | days_in (rest_cells l) === days_in l} = rest_cells_def l; days_in_def l; days_in_def (rest_cells l); match l with [] -> () | _ :: r -> rest_days r
let rec (one_later @ total) (i : {i : t | 0Z <= i}) (l : day_rain list) : {u : unit | only_cell i (rest_cells l) === only_cell (i + 1Z) l} =
  rest_cells_def l; only_cell_def i (rest_cells l); only_cell_def (i + 1Z) l; match l with [] -> () | d :: r -> one_later i r; rain_at_def (i + 1Z) d.rain; rain_at_def i []
let rec (later_cells @ total) (q : cells_asked) (days : day_rain list) (cells : t list) (i : {i : t | 0Z <= i}) :
    {u : unit | let l = rest_cells days in marks_from q l cells i = marks_from q days cells (i + 1Z) && marked_from q l cells i = marked_from q days cells (i + 1Z) && levels_from q l cells i = levels_from q days cells (i + 1Z)
      && lacks_from q l cells i === lacks_from q days cells (i + 1Z)} =
  let l = rest_cells days in marks_from_def q l cells i; marks_from_def q days cells (i + 1Z); marked_from_def q l cells i; marked_from_def q days cells (i + 1Z); levels_from_def q l cells i; levels_from_def q days cells (i + 1Z);
  lacks_from_def q l cells i; lacks_from_def q days cells (i + 1Z); match cells with [] -> () | _ :: c -> later_cells q days c (i + 1Z); one_later i days; cell_asked_def q l i; cell_asked_def q days (i + 1Z)

(* {1 The sums} *)

let rec (cells_are @ total) (q : {q : cells_asked | is_sound_rain q.each && 1Z <= q.fine}) (cells : t list) (days : {d : day_rain list | days_in d === days_in q.each.days}) (y : marks) :
    {u : unit | let z = over_cells q cells days y in z.sum_marks = y.sum_marks + marks_from q days cells 0Z && z.marked = y.marked + marked_from q days cells 0Z && z.levels = y.levels + levels_from q days cells 0Z
      && z.lacks === (y.lacks || lacks_from q days cells 0Z)} =
  over_cells_def q cells days y; marks_from_def q days cells 0Z; marked_from_def q days cells 0Z; levels_from_def q days cells 0Z; lacks_from_def q days cells 0Z;
  match cells with
  | [] -> ()
  | w :: c ->
    parted_is [] [] days; let first_ = only_cell 0Z days in let l = rest_cells days in onto_def [] first_; onto_def [] l; let r = cell_asked q days 0Z in alone_with_def q first_; cell_asked_def q days 0Z; cell_sound q days 0Z; mark_is r;
    let k = with_cell y w (told_of r) in with_cell_def y w (told_of r); rest_days days; cells_are q c l k; later_cells q days c 0Z

(* {1 The answer} *)

let rec (weights_there @ total) (q : cells_asked) (days : day_rain list) (cells : {c : t list | not (bad_weight c)}) (i : t) : {u : unit | 0Z <= marked_from q days cells i && 0Z <= levels_from q days cells i} =
  bad_weight_def cells; marked_from_def q days cells i; levels_from_def q days cells i; match cells with [] -> () | w :: c -> off_def 1Z w 1_000_000_000Z; weights_there q days c (i + 1Z)
let (nearest_right @ total) (p : t) (q : {q : t | 0Z < q}) : {u : unit | is_nearest p q (Cell_spec.nearest p q)} = Cell_spec.nearest_def p q; is_nearest_def p q (Cell_spec.nearest p q); floor_is (2Z * p + q) (2Z * q)
let (same_under @ total) (k : t) (f : t) : {u : unit | k * f = f * k} = ()
let (cells_right @ total) (q : {q : cells_asked | is_sound_cells q}) : {u : unit | says_cells q (Some 0Z :: cells_figures q)} =
  is_sound_cells_def q; is_sound_rain_def q.each; let a = Some 0Z :: cells_figures q in let days = q.each.days in let cells = q.each.cells in let y = { sum_marks = 0Z; marked = 0Z; levels = 0Z; lacks = false } in
  cells_figures_def q; says_cells_def q a; cells_are q cells days y; weights_there q days cells 0Z; let k = marked_from q days cells 0Z in
  if k = 0Z || (q.all_needed && lacks_from q days cells 0Z) then ()
  else begin let s = q.each.rain_scale in product_up q.fine k; product_up (q.fine * k) s.b; same_under k q.fine; nearest_right (marks_from q days cells 0Z * s.a) (q.fine * k * s.b) end
let (apart_by @ total) (n : {n : t | 0Z < n}) (i : t) (j : {j : t | i < j}) : {u : unit | i * n + n <= j * n} = let _ : {u : unit | 0Z <= (j - i - 1Z) * n} = () in ()
let (one_nearest @ total) (p : t) (n : {n : t | 0Z < n}) (i : {i : t | is_nearest p n i}) (j : {j : t | is_nearest p n j}) : {u : unit | i = j} =
  is_nearest_def p n i; is_nearest_def p n j; if i < j then apart_by n i j else if j < i then apart_by n j i else ()
let (cells_one @ total) (q : {q : cells_asked | is_sound_cells q}) (a : {a : t option list | gives a 0Z 0Z && says_cells q a}) (b : {b : t option list | gives b 0Z 0Z && says_cells q b}) : {u : unit | a === b} =
  is_sound_cells_def q; is_sound_rain_def q.each; says_cells_def q a; says_cells_def q b; gives_def a 0Z 0Z; gives_def b 0Z 0Z; out_def a 0Z; out_def b 0Z; let days = q.each.days in let cells = q.each.cells in
  weights_there q days cells 0Z; let k = marked_from q days cells 0Z in
  if k = 0Z then ()
  else begin
    let s = q.each.rain_scale in product_up k q.fine; product_up (k * q.fine) s.b; let p = marks_from q days cells 0Z * s.a in let n = k * q.fine * s.b in
    match a, b with [ _; Some i; _; _; _ ], [ _; Some j; _; _; _ ] -> one_nearest p n i j | _ -> () end
