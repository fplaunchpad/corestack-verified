(* What a reader of the mean of the scores of the cells expects. The laws speak of the second statement and of the answer to a question. *)
open Bigint
open Word_spec
open Common_plain
open Asked_spec
open Reading_laws
open Plain
open Plain_range
open Plain_rain
open Plain_cells
open Range_laws
open Score_laws
open Rain_laws
open Cells_laws
open Order_laws
open Green_heart
open Rain_heart

(* {1 Answers} *)

(* The weight of the level cells. *)
let[@def] levels_in (a : t option list) : t = match a with [ _; _; _; _; Some l ] -> l | _ -> -1Z
let (cells_asked_is @ total) (q : {q : cells_asked | is_asked (Cells q)}) :
    {u : unit | is_sound_cells q && reply_to (Cells q) === Some 0Z :: Cells_spec.cells_figures q && says_cells q (reply_to (Cells q)) && gives (reply_to (Cells q)) 0Z 0Z} =
  let n = Cells q in asked_is n; is_sound_def n; Question_spec.figures_def n; cells_right q; Common_laws.begins_told (Cells_spec.cells_figures q)
(* The question for the cell [i], and its score as a number of 1 / [fine]. *)
let[@def] cell_of (q : cells_asked) (i : t) : rain_asked = cell_asked q q.each.days i
(* [t] / [fine] is at most half of 1 / [fine] from the score: with e = (2 t - 1) / (2 [fine]) the score is at least e and below e + 1 / [fine]. *)
let (cell_near @ total) (q : {q : cells_asked | is_asked (Cells q)}) (i : t) :
    {u : unit | let r = cell_of q i in let s = { a = q.fine; b = 1Z } in
      match mark_in r with
      | Some k -> reason r = 0Z && (if is_level r then k = 0Z else let d = above_mean r in let y = spread_of r in reaches s (divisor r) d y k && not (reaches s (divisor r) d y (k + 1Z)))
      | None -> reason r <> 0Z} =
  cells_asked_is q; is_sound_cells_def q; cell_of_def q i; let r = cell_of q i in cell_sound q q.each.days i; mark_is r; told_is r; cell_asked_def q q.each.days i; above_mean_def r; spread_of_def r;
  match mark_in r with Some k -> if is_level r then () else begin is_score_of_def r k; is_score_def r.rain_scale (divisor r) (above_mean r) (spread_of r) k end | None -> ()

(* {1 How much of the area speaks} *)

let[@def] rec weight_sum (l : t list) : t = match l with [] -> 0Z | w :: r -> w + weight_sum r
let rec (weights_within @ total) (q : cells_asked) (days : day_rain list) (cells : {c : t list | not (bad_weight c)}) (i : t) :
    {u : unit | let k = marked_from q days cells i in 0Z <= k && k <= weight_sum cells && 0Z <= levels_from q days cells i && levels_from q days cells i <= weight_sum cells && (k = weight_sum cells) === not (lacks_from q days cells i)} =
  bad_weight_def cells; marked_from_def q days cells i; levels_from_def q days cells i; lacks_from_def q days cells i; weight_sum_def cells; match cells with [] -> () | w :: c -> off_def 1Z w 1_000_000_000Z; weights_within q days c (i + 1Z)
(* The weight behind an answer is at most that of all cells, and with [short] = none a number has all of them behind it. *)
let (weight_behind @ total) (q : {q : cells_asked | is_asked (Cells q)}) :
    {u : unit | let a = reply_to (Cells q) in let all = weight_sum q.each.cells in 0Z <= weight_in a && weight_in a <= all && 0Z <= levels_in a && levels_in a <= all
      && (match value_in a with Some _ -> 1Z <= weight_in a && (not q.all_needed || weight_in a = all) | None -> weight_in a = 0Z || (q.all_needed && weight_in a < all))} =
  cells_asked_is q; is_sound_cells_def q; let a = reply_to (Cells q) in says_cells_def q a; weight_in_def a; levels_in_def a; value_in_def a; weights_within q q.each.days q.each.cells 0Z

(* {1 The mean lies between the scores} *)

let[@def] rec marks_between (q : cells_asked) (days : day_rain list) (cells : t list) (i : t) (low : t) (high : t) : bool =
  match cells with [] -> true | _ :: c -> marks_between q days c (i + 1Z) low high && (match mark_in (cell_asked q days i) with Some v -> low <= v && v <= high | None -> true)
let (one_between @ total) (w : {w : t | 0Z <= w}) (low : t) (v : {v : t | low <= v}) (high : {h : t | v <= h}) (k : t) : {u : unit | low * w <= v * w && v * w <= high * w && low * (k + w) = low * k + low * w && high * (k + w) = high * k + high * w} =
  let _ : {u : unit | 0Z <= (v - low) * w} = () in let _ : {u : unit | 0Z <= (high - v) * w} = () in ()
let rec (sum_between @ total) (q : cells_asked) (days : day_rain list) (cells : {c : t list | not (bad_weight c)}) (i : t) (low : t) (high : {h : t | marks_between q days cells i low h}) :
    {u : unit | let s = marks_from q days cells i in let k = marked_from q days cells i in low * k <= s && s <= high * k} =
  bad_weight_def cells; marks_from_def q days cells i; marked_from_def q days cells i; marks_between_def q days cells i low high;
  match cells with
  | [] -> ()
  | w :: c -> off_def 1Z w 1_000_000_000Z; sum_between q days c (i + 1Z) low high; (match mark_in (cell_asked q days i) with Some v -> one_between w low v high (marked_from q days c (i + 1Z)) | None -> ())
(* p / n is at most r / m, and so are the nearest whole numbers. *)
let (nearest_grows @ total) (p : t) (n : {n : t | 0Z < n}) (r : t) (m : {m : t | 0Z < m && p * m <= r * n}) (i : {i : t | is_nearest p n i}) (j : {j : t | is_nearest r m j}) : {u : unit | i <= j} =
  is_nearest_def p n i; is_nearest_def r m j;
  if j < i then begin
    let _ : {u : unit | 0Z <= (2Z * p + n - 2Z * (i * n)) * m} = () in let _ : {u : unit | 0Z < (2Z * (j * m) + m - 2Z * r) * n} = () in let _ : {u : unit | 0Z <= (i - j - 1Z) * (n * m)} = () in () end
  else ()
let (scaled_mean @ total) (v : t) (k : {k : t | 0Z < k}) (s : t) (a : {a : t | 0Z < a}) (n : t) (m : {m : t | m = k * n}) : {u : unit | (not (v * k <= s) || (v * a) * m <= (s * a) * n || n < 0Z) && (not (s <= v * k) || (s * a) * n <= (v * a) * m || n < 0Z)} =
  let _ : {u : unit | (v * a) * m = (v * k) * (a * n)} = () in let _ : {u : unit | (s * a) * n = s * (a * n)} = () in
  if n < 0Z then () else begin let _ : {u : unit | 0Z <= a * n} = () in
    if v * k <= s then (let _ : {u : unit | 0Z <= (s - v * k) * (a * n)} = () in ()) else (let _ : {u : unit | 0Z <= (v * k - s) * (a * n)} = () in ()) end
let (mean_between @ total) (q : {q : cells_asked | is_asked (Cells q)}) (low : t) (high : {h : t | marks_between q q.each.days q.each.cells 0Z low h})
    (first_ : {f : t | is_nearest (low * q.each.rain_scale.a) (q.fine * q.each.rain_scale.b) f}) (last_ : {l : t | is_nearest (high * q.each.rain_scale.a) (q.fine * q.each.rain_scale.b) l}) :
    {u : unit | match value_in (reply_to (Cells q)) with Some k -> first_ <= k && k <= last_ | None -> true} =
  cells_asked_is q; is_sound_cells_def q; is_sound_rain_def q.each; let a = reply_to (Cells q) in says_cells_def q a; value_in_def a; let days = q.each.days in let cells = q.each.cells in sum_between q days cells 0Z low high; weights_within q days cells 0Z;
  let k = marked_from q days cells 0Z in let s = marks_from q days cells 0Z in let sa = q.each.rain_scale.a in let sb = q.each.rain_scale.b in let n = q.fine * sb in product_up q.fine sb;
  match value_in a with
  | None -> ()
  | Some v ->
    let m = k * q.fine * sb in product_up k q.fine; product_up (k * q.fine) sb; let _ : {u : unit | m = k * n} = () in
    scaled_mean low k s sa n m; scaled_mean high k s sa n m; nearest_grows (low * sa) n (s * sa) m first_ v; nearest_grows (s * sa) m (high * sa) n v last_

(* {1 One cell alone} *)

let rec (only_one @ total) (l : {l : day_rain list | days_even 1Z l}) : {u : unit | only_cell 0Z l === l} =
  only_cell_def 0Z l; days_even_def 1Z l; match l with [] -> () | d :: r -> only_one r; rain_at_def 0Z d.rain; (match d.rain with [] -> many_none d.rain | _ :: s -> many_step (rain_at 0Z d.rain) s; many_none s)
let (nearest_whole @ total) (v : t) (a : {a : t | 0Z < a}) : {u : unit | is_nearest (v * a) a v} = is_nearest_def (v * a) a v
(* With one cell of the weight 1, and with [fine] / 1 for the scale, the mean is the score of section 2. *)
let (one_cell @ total) (r : {r : rain_asked | is_asked (Rain r) && r.cells === [ 1Z ] && r.rain_scale.b = 1Z}) (all_needed : bool) (q : {q : cells_asked | q === { each = r; all_needed; fine = r.rain_scale.a } && is_asked (Cells q)}) :
    {u : unit | value_in (reply_to (Cells q)) === value_in (reply_to (Rain r))} =
  rain_asked_is r; cells_asked_is q; is_sound_cells_def q; let a = reply_to (Rain r) in let b = reply_to (Cells q) in says_rain_def r a; says_cells_def q b; value_in_def a; value_in_def b; let days = r.days in
  is_asked_def (Rain r); is_even_def (Rain r); many_step 1Z []; many_none ([] : t list); only_one days; cell_asked_def q days 0Z; mark_is r; Rain_spec.rain_figures_def r;
  marks_from_def q days [ 1Z ] 0Z; marks_from_def q days [] 1Z; marked_from_def q days [ 1Z ] 0Z; marked_from_def q days [] 1Z; lacks_from_def q days [ 1Z ] 0Z; lacks_from_def q days [] 1Z; is_sound_rain_def r;
  match value_in a, value_in b with Some k, Some m -> nearest_whole k r.rain_scale.a; one_nearest (k * r.rain_scale.a) r.rain_scale.a k m | _ -> ()
