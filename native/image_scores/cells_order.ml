(* The order of the cells and that of the past years change no answer about the mean of the scores of the cells. *)
open Bigint
open Word_spec
open Common_plain
open Asked_spec
open Reading_laws
open Plain_range
open Plain_rain
open Plain_cells
open Range_laws
open Rain_laws
open Cells_laws
open Order_laws
open Green_heart
open Rain_heart

(* {1 The sums over the cells, one cell after the other} *)

type sums = { points : t; behind_ : t; even_ones : t; gaps : bool }
let[@def] sums_of (q : cells_asked) (days : day_rain list) (cells : t list) : sums =
  { points = marks_from q days cells 0Z; behind_ = marked_from q days cells 0Z; even_ones = levels_from q days cells 0Z; gaps = lacks_from q days cells 0Z }
(* The question of section 2 for one cell with these days, and the sums with such a cell more. *)
let[@def] one_asked (q : cells_asked) (days : day_rain list) : rain_asked =
  { least_years = q.each.least_years; one_less = q.each.one_less; level_zero = q.each.level_zero; rain_scale = { a = q.fine; b = 1Z }; season = q.each.season; past = q.each.past; cells = [ 1Z ]; days }
let[@def] with_one (y : sums) (w : t) (r : rain_asked) : sums =
  { points = y.points + (match mark_in r with Some v -> v * w | None -> 0Z); behind_ = y.behind_ + (match mark_in r with Some _ -> w | None -> 0Z);
    even_ones = y.even_ones + (if is_level r then w else 0Z); gaps = y.gaps || (match mark_in r with Some _ -> false | None -> true) }
let (sums_step @ total) (q : cells_asked) (days : day_rain list) (w : t) (c : t list) : {u : unit | sums_of q days (w :: c) === with_one (sums_of q (rest_cells days) c) w (one_asked q (only_cell 0Z days))} =
  let l = w :: c in sums_of_def q days l; sums_of_def q (rest_cells days) c; let r = one_asked q (only_cell 0Z days) in one_asked_def q (only_cell 0Z days); cell_asked_def q days 0Z; with_one_def (sums_of q (rest_cells days) c) w r; later_cells q days c 0Z;
  marks_from_def q days l 0Z; marked_from_def q days l 0Z; levels_from_def q days l 0Z; lacks_from_def q days l 0Z
let (sums_none @ total) (q : cells_asked) (days : day_rain list) (e : day_rain list) : {u : unit | sums_of q days [] === sums_of q e []} =
  sums_of_def q days []; sums_of_def q e []; marks_from_def q days [] 0Z; marks_from_def q e [] 0Z; marked_from_def q days [] 0Z; marked_from_def q e [] 0Z; levels_from_def q days [] 0Z; levels_from_def q e [] 0Z; lacks_from_def q days [] 0Z; lacks_from_def q e [] 0Z
let (one_swap @ total) (y : sums) (v : t) (r : rain_asked) (w : t) (s : rain_asked) : {u : unit | with_one (with_one y v r) w s === with_one (with_one y w s) v r} =
  with_one_def y v r; with_one_def y w s; with_one_def (with_one y v r) w s; with_one_def (with_one y w s) v r

(* {1 A cell put among the others}  [column] has the rain of one cell for each day. *)

let[@def] rec column_put (i : t) (column : t option list) (l : day_rain list) : day_rain list =
  match l, column with d :: r, v :: c -> { day = d.day; rain = put_at i v d.rain } :: column_put i c r | _ -> []
let[@def] rec column_alone (column : t option list) (l : day_rain list) : day_rain list = match l, column with d :: r, v :: c -> { day = d.day; rain = [ v ] } :: column_alone c r | _ -> []
let[@def] rec first_column (l : day_rain list) : t option list = match l with [] -> [] | d :: r -> rain_at 0Z d.rain :: first_column r
let[@def] rec as_long (column : t option list) (l : day_rain list) : bool = match l, column with [], [] -> true | _ :: r, _ :: c -> as_long c r | _ -> false
let rec (put_first @ total) (i : t) (column : t option list) (l : {l : day_rain list | as_long column l && (i <= 0Z || days_even 0Z l)}) :
    {u : unit | only_cell 0Z (column_put i column l) === column_alone column l && rest_cells (column_put i column l) === l} =
  as_long_def column l; column_put_def i column l; let m = column_put i column l in only_cell_def 0Z m; rest_cells_def m; column_alone_def column l; days_even_def 0Z l;
  match l, column with d :: r, v :: c -> put_first i c r; put_at_def i v d.rain; rain_at_def 0Z (put_at i v d.rain); (match d.rain with [] -> () | u :: s -> many_step u s) | _ -> ()
let rec (put_later @ total) (i : {i : t | 0Z < i}) (n : {n : t | 0Z < n}) (column : t option list) (l : {l : day_rain list | as_long column l && days_even n l}) :
    {u : unit | let m = column_put i column l in only_cell 0Z m === only_cell 0Z l && rest_cells m === column_put (i - 1Z) column (rest_cells l) && as_long column (rest_cells l) && days_even (n - 1Z) (rest_cells l) && column_alone column (rest_cells l) === column_alone column l} =
  as_long_def column l; let m = column_put i column l in let k = rest_cells l in column_put_def i column l; only_cell_def 0Z m; only_cell_def 0Z l; rest_cells_def m; rest_cells_def l; days_even_def n l; days_even_def (n - 1Z) k; as_long_def column k; column_put_def (i - 1Z) column k;
  column_alone_def column k; column_alone_def column l;
  match l, column with
  | d :: r, v :: c -> put_later i n c r; put_at_def i v d.rain; (match d.rain with [] -> many_none d.rain | u :: s -> many_step u s; rain_at_def 0Z d.rain; rain_at_def 0Z (put_at i v d.rain))
  | _ -> ()
let rec (sums_put @ total) (q : cells_asked) (i : t) (w : t) (column : t option list) (c : t list) (days : {d : day_rain list | as_long column d && days_even (many c) d}) :
    {u : unit | sums_of q (column_put i column days) (put_at i w c) === with_one (sums_of q days c) w (one_asked q (column_alone column days))} =
  put_at_def i w c; let m = column_put i column days in
  match c with
  | [] -> many_none c; put_first i column days; sums_step q m w []
  | u :: r ->
    if i <= 0Z then begin put_first i column days; sums_step q m w c end
    else begin
      many_step u r; put_later i (many c) column days; let k = rest_cells days in let p = put_at (i - 1Z) w r in sums_step q m u p; sums_step q days u r; sums_put q (i - 1Z) w column r k;
      one_swap (sums_of q k r) w (one_asked q (column_alone column days)) u (one_asked q (only_cell 0Z days)) end

(* {1 The cells in another order} *)

let[@def] rec days_arranged (places : t list) (l : day_rain list) : day_rain list = match l with [] -> [] | d :: r -> { day = d.day; rain = arranged places d.rain } :: days_arranged places r
let[@def] cells_in_order (places : t list) (q : cells_asked) : cells_asked = { q with each = { q.each with cells = arranged places q.each.cells; days = days_arranged places q.each.days } }
let rec (first_out @ total) (p : t) (later_ : t list) (n : {n : t | 0Z < n}) (l : {l : day_rain list | days_even n l}) :
    {u : unit | days_arranged (p :: later_) l === column_put p (first_column l) (days_arranged later_ (rest_cells l)) && as_long (first_column l) (days_arranged later_ (rest_cells l)) && days_even (n - 1Z) (rest_cells l)
      && column_alone (first_column l) (days_arranged later_ (rest_cells l)) === only_cell 0Z l} =
  let k = rest_cells l in let c = first_column l in let a = days_arranged later_ k in days_even_def n l; days_even_def (n - 1Z) k; days_arranged_def (p :: later_) l; rest_cells_def l; first_column_def l; days_arranged_def later_ k; column_put_def p c a; as_long_def c a; column_alone_def c a; only_cell_def 0Z l;
  match l with [] -> () | d :: r -> first_out p later_ n r; arranged_def (p :: later_) d.rain; (match d.rain with [] -> many_none d.rain | v :: s -> many_step v s; rain_at_def 0Z d.rain)
let rec (many_put @ total) (i : t) (v : ('a : immutable_data)) (l : ('a : immutable_data) list) : {u : unit | many (put_at i v l) = many l + 1Z} =
  put_at_def i v l; many_step v l; many_none ([] : 'a list); many_step v ([] : 'a list); if i <= 0Z then () else match l with [] -> () | u :: r -> many_put (i - 1Z) v r; many_step u r; many_step u (put_at (i - 1Z) v r)
let rec (many_arranged @ total) (places : t list) (l : ('a : immutable_data) list) : {u : unit | many (arranged places l) = many l} =
  arranged_def places l; match l with [] -> () | v :: r -> (match places with [] -> () | p :: later_ -> many_arranged later_ r; many_put p v (arranged later_ r); many_step v r)
let rec (even_days @ total) (places : t list) (n : t) (l : day_rain list) : {u : unit | days_even n (days_arranged places l) === days_even n l && days_in (days_arranged places l) === days_in l} =
  days_arranged_def places l; let m = days_arranged places l in days_even_def n l; days_even_def n m; days_in_def l; days_in_def m; match l with [] -> () | d :: r -> even_days places n r; many_arranged places d.rain
let rec (days_kept @ total) (l : day_rain list) : {u : unit | days_arranged [] l === l} = days_arranged_def [] l; match l with [] -> () | d :: r -> days_kept r; arranged_def [] d.rain
let rec (sums_arranged @ total) (q : cells_asked) (places : t list) (c : t list) (days : {d : day_rain list | days_even (many c) d}) : {u : unit | sums_of q (days_arranged places days) (arranged places c) === sums_of q days c} =
  arranged_def places c;
  match c with
  | [] -> sums_none q (days_arranged places days) days
  | w :: r ->
    (match places with
      | [] -> days_kept days
      | p :: later_ ->
        many_step w r; first_out p later_ (many c) days; let k = rest_cells days in let a = days_arranged later_ k in sums_arranged q later_ r k; many_arranged later_ r; even_days later_ (many r) k; sums_put q p w (first_column days) (arranged later_ r) a; sums_step q days w r)
(* The question for one cell takes nothing from the lists of the whole question. *)
let rec (sums_alone @ total) (q : cells_asked) (p : {p : cells_asked | p.fine = q.fine && p.each === { q.each with cells = p.each.cells; days = p.each.days }}) (days : day_rain list) (c : t list) : {u : unit | sums_of p days c === sums_of q days c} =
  match c with
  | [] -> sums_of_def p days c; sums_of_def q days c; marks_from_def q days [] 0Z; marks_from_def p days [] 0Z; marked_from_def q days [] 0Z; marked_from_def p days [] 0Z; levels_from_def q days [] 0Z; levels_from_def p days [] 0Z; lacks_from_def q days [] 0Z; lacks_from_def p days [] 0Z
  | w :: r -> sums_step q days w r; sums_step p days w r; sums_alone q p (rest_cells days) r; one_asked_def q (only_cell 0Z days); one_asked_def p (only_cell 0Z days)
(* The figures come from the sums. *)
let (figures_from @ total) (q : {q : cells_asked | is_sound_cells q}) (p : {p : cells_asked | is_sound_cells p && p.fine = q.fine && p.all_needed === q.all_needed && p.each.rain_scale === q.each.rain_scale && sums_of p p.each.days p.each.cells === sums_of q q.each.days q.each.cells}) :
    {u : unit | Cells_spec.cells_figures p === Cells_spec.cells_figures q} =
  let y = { Cells_spec.sum_marks = 0Z; marked = 0Z; levels = 0Z; lacks = false } in Cells_spec.cells_figures_def p; Cells_spec.cells_figures_def q; is_sound_cells_def p; is_sound_cells_def q; cells_are p p.each.cells p.each.days y; cells_are q q.each.cells q.each.days y;
  sums_of_def p p.each.days p.each.cells; sums_of_def q q.each.days q.each.cells

(* {1 The same refusals} *)

let rec (value_put @ total) (i : t) (v : t option) (l : t option list) (low : t) (high : t) : {u : unit | bad_value (put_at i v l) low high === (bad_value l low high || off_known low v high)} =
  put_at_def i v l; bad_value_def (put_at i v l) low high; bad_value_def l low high; bad_value_def [] low high; if i <= 0Z then () else match l with [] -> () | _ :: r -> value_put (i - 1Z) v r low high
let rec (value_arranged @ total) (places : t list) (l : t option list) (low : t) (high : t) : {u : unit | bad_value (arranged places l) low high === bad_value l low high} =
  arranged_def places l; bad_value_def l low high; match l with [] -> () | v :: r -> (match places with [] -> () | p :: later_ -> value_arranged later_ r low high; value_put p v (arranged later_ r) low high)
let rec (rain_arranged @ total) (places : t list) (l : day_rain list) : {u : unit | bad_rain (days_arranged places l) === bad_rain l && amount_of (days_arranged places l) = amount_of l} =
  days_arranged_def places l; let m = days_arranged places l in bad_rain_def l; bad_rain_def m; amount_of_def l; amount_of_def m; match l with [] -> () | d :: r -> rain_arranged places r; value_arranged places d.rain 0Z 10_000_000Z
let rec (weight_put @ total) (i : t) (w : t) (l : t list) : {u : unit | bad_weight (put_at i w l) === (bad_weight l || off 1Z w 1_000_000_000Z)} =
  put_at_def i w l; bad_weight_def (put_at i w l); bad_weight_def l; bad_weight_def []; if i <= 0Z then () else match l with [] -> () | _ :: r -> weight_put (i - 1Z) w r
let rec (weight_arranged @ total) (places : t list) (l : t list) : {u : unit | bad_weight (arranged places l) === bad_weight l} =
  arranged_def places l; bad_weight_def l; match l with [] -> () | w :: r -> (match places with [] -> () | p :: later_ -> weight_arranged later_ r; weight_put p w (arranged later_ r))
(* Two questions with the same checks and, when they are not refused, the same figures have the same answer. *)
let (one_reply @ total) (q : {q : cells_asked | is_even (Cells q)}) (p : {p : cells_asked | is_even (Cells p) && cells_checks p === cells_checks q && (not (is_sound_cells q && is_sound_cells p) || Cells_spec.cells_figures p === Cells_spec.cells_figures q)}) :
    {u : unit | reply_to (Cells p) === reply_to (Cells q)} =
  let n = Cells q in let m = Cells p in replied n; replied m; Question_spec.answer_def n; Question_spec.answer_def m; refused_is n; refused_is m; checks_of_def n; checks_of_def m; is_sound_def n; is_sound_def m; Question_spec.figures_def n; Question_spec.figures_def m
let (order_of_cells @ total) (places : t list) (q : {q : cells_asked | is_even (Cells q)}) : {u : unit | reply_to (Cells (cells_in_order places q)) === reply_to (Cells q)} =
  let p = cells_in_order places q in let r = q.each in let s = p.each in cells_in_order_def places q; is_even_def (Cells q); is_even_def (Cells p); many_arranged places r.cells; even_days places (many r.cells) r.days; arranged_amount places r.cells; rain_arranged places r.days; weight_arranged places r.cells;
  cells_checks_def q; cells_checks_def p; rain_checks_def r; rain_checks_def s;
  sums_arranged q places r.cells r.days; sums_alone q p s.days s.cells; if is_sound_cells q && is_sound_cells p then figures_from q p else (); one_reply q p

(* {1 The past years in another order} *)

let[@def] cell_years_in_order (places : t list) (q : cells_asked) : cells_asked = { q with each = years_in_order places q.each }
let (cell_years @ total) (places : t list) (r : {r : rain_asked | is_sound_rain r}) : {u : unit | let q = years_in_order places r in mark_in q === mark_in r && is_level q === is_level r} =
  let q = years_in_order places r in figures_in_order places r; mark_is r; mark_is q; Rain_spec.rain_figures_def r; Rain_spec.rain_figures_def q
let rec (sums_years @ total) (places : t list) (q : {q : cells_asked | is_sound_rain q.each && 1Z <= q.fine}) (days : {d : day_rain list | days_in d === days_in q.each.days}) (c : t list) :
    {u : unit | sums_of (cell_years_in_order places q) days c === sums_of q days c} =
  let p = cell_years_in_order places q in cell_years_in_order_def places q; years_in_order_def places q.each;
  match c with
  | [] -> sums_of_def p days c; sums_of_def q days c; marks_from_def q days [] 0Z; marks_from_def p days [] 0Z; marked_from_def q days [] 0Z; marked_from_def p days [] 0Z; levels_from_def q days [] 0Z; levels_from_def p days [] 0Z; lacks_from_def q days [] 0Z; lacks_from_def p days [] 0Z
  | w :: r ->
    sums_step q days w r; sums_step p days w r; rest_days days; sums_years places q (rest_cells days) r; let d = only_cell 0Z days in let a = one_asked q d in one_asked_def q d; one_asked_def p d; cell_asked_def q days 0Z; cell_sound q days 0Z; years_in_order_def places a; cell_years places a;
    with_one_def (sums_of q (rest_cells days) r) w a; with_one_def (sums_of p (rest_cells days) r) w (one_asked p d)
let (order_of_cell_years @ total) (places : t list) (q : {q : cells_asked | is_even (Cells q)}) : {u : unit | reply_to (Cells (cell_years_in_order places q)) === reply_to (Cells q)} =
  let p = cell_years_in_order places q in let r = q.each in let s = p.each in cell_years_in_order_def places q; years_in_order_def places r; is_even_def (Cells q); is_even_def (Cells p); bad_arranged places r.past; arranged_amount places r.past; cells_checks_def q; cells_checks_def p; rain_checks_def r; rain_checks_def s;
  if is_sound_cells q && is_sound_cells p then begin is_sound_cells_def q; sums_years places q r.days r.cells; figures_from q p end else (); one_reply q p
