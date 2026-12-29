(* Section 11: the answer of latest_spec.ml is right by latest_plain.ml, and no other is. *)
open Bigint
open Word_spec
open Cell_spec
open Latest_spec
open Plain
open Latest_plain
open Place_laws

(* {1 The table of a column and a year} *)

let rec (filled_is @ total) (l : word list) (p : t) (c : {c : cell list | stand l p c}) (i : t) :
    {u : unit | let stop = p + 2Z * count c in some_filled (number_at l 2Z) c === some_fills l p stop && no_layer c === all_absent l p stop && (i < 1Z || count c < i || is_at l (p + 2Z * (i - 1Z)) (cell_in c i))} =
  let stop = p + 2Z * count c in stand_def l p c; count_def c; count_up c; some_filled_def (number_at l 2Z) c; no_layer_def c; cell_in_def c i; some_fills_def l p stop; all_absent_def l p stop; fills_def l p;
  match c with [] -> () | x :: r -> count_up r; num_is l p x; filled_is l (p + 2Z) r (i - 1Z)
let (row @ total) (i : t) (all : t) : {u : unit | (i - 1Z) * all = (i - 2Z) * all + all} = ()
let (rows_up @ total) (n : {n : t | 1Z <= n}) (all : {a : t | 0Z <= a}) : {u : unit | all <= n * all && (n - 1Z) * all = n * all - all && 0Z <= (n - 1Z) * all} = ()
(* Table [i] of those from place [p] on. *)
let rec (table_is @ total) (l : word list) (p : t) (n : t) (c : {c : cell list | stand l p c && 1Z <= number_at l 1Z && number_at l 1Z <= number_at l 4Z && count c = n * number_at l 4Z}) (i : {i : t | 1Z <= i && i <= n}) :
    {u : unit | let all = number_at l 4Z in let x = table_in (tables (number_at l 1Z) (number_at l 2Z) all n c) i in let q = p + 2Z * ((i - 1Z) * all) in
      x.full === some_fills l q (q + 2Z * all) && x.absent === all_absent l q (q + 2Z * all) && is_at l (q + 2Z * (number_at l 1Z - 1Z)) x.own} =
  let all = number_at l 4Z in let w = number_at l 1Z in let r = tables w (number_at l 2Z) all n c in tables_def w (number_at l 2Z) all n c; table_in_def r i; rows_up n all; parted l p c all;
  filled_is l p (first_cells all c) w; if i <= 1Z then () else begin row i all; table_is l (p + 2Z * all) (n - 1Z) (cells_behind all c) (i - 1Z) end
[@@decreases n]

type asked = { l : word list; c : cell list; n : t }
let[@def] is_asked (x : asked) : bool @ ghost = ghost_ (
  let l = x.l in stand l 8Z x.c && 1Z <= number_at l 1Z && number_at l 1Z <= number_at l 4Z && 1Z <= number_at l 5Z && 1Z <= number_at l 6Z && x.n = number_at l 5Z * number_at l 6Z && count x.c = x.n * number_at l 4Z)
let[@def transparent] tables_of (x : asked) : table list = let l = x.l in tables (number_at l 1Z) (number_at l 2Z) (number_at l 4Z) x.n x.c
let (index @ total) (columns : t) (last : {y : t | 1Z <= y}) (f : {f : t | 1Z <= f && f <= columns}) (y : {y : t | 1Z <= y && y <= last}) : {u : unit | 1Z <= (f - 1Z) * last + y && (f - 1Z) * last + y <= columns * last} =
  let _ : {u : unit | f * last <= columns * last && 0Z <= (f - 1Z) * last} = () in ()
let (year_table @ total) (x : {x : asked | is_asked x}) (f : {f : t | 1Z <= f && f <= number_at x.l 5Z}) (y : {y : t | 1Z <= y && y <= number_at x.l 6Z}) :
    {u : unit | let l = x.l in let r = at_year (tables_of x) (number_at l 6Z) f y in let q = cells_at l f y in
      r.full === is_filled l f y && r.absent === all_absent l q (q + 2Z * number_at l 4Z) && is_at l (own_cell l f y) r.own} =
  is_asked_def x; let l = x.l in let last = number_at l 6Z in at_year_def (tables_of x) last f y; index (number_at l 5Z) last f y; cells_at_def l f y; is_filled_def l f y; own_cell_def l f y;
  table_is l 8Z x.n x.c ((f - 1Z) * last + y)

(* {1 The year} *)

let rec (not_all @ total) (l : word list) (y : t) (g : t) (f : {f : t | g <= f && f <= number_at l 5Z && not (is_filled l f y)}) : {u : unit | not (all_filled l y g)} =
  all_filled_def l y g; if g = f then () else not_all l y (g + 1Z) f
[@@decreases f - g]
let rec (full_is @ total) (x : {x : asked | is_asked x}) (y : {y : t | 1Z <= y && y <= number_at x.l 6Z}) (f : {f : t | 0Z <= f && f <= number_at x.l 5Z && all_filled x.l y (f + 1Z)}) :
    {u : unit | all_full (tables_of x) (number_at x.l 6Z) y f === all_filled x.l y 1Z} =
  all_full_def (tables_of x) (number_at x.l 6Z) y f; all_filled_def x.l y f; if f <= 0Z then () else begin year_table x f y; if is_filled x.l f y then full_is x y (f - 1Z) else not_all x.l y 1Z f end
[@@decreases f]
let (last_all @ total) (l : word list) (y : t) : {u : unit | all_filled l y (number_at l 5Z + 1Z)} = all_filled_def l y (number_at l 5Z + 1Z)
let rec (own_told @ total) (x : {x : asked | is_asked x && number_at x.l 3Z = 0Z}) (f : {f : t | 1Z <= f && f <= number_at x.l 5Z}) (y : {y : t | 0Z <= y && y <= number_at x.l 6Z && none_from x.l f (y + 1Z)}) :
    {u : unit | is_year_of x.l f (own_year (tables_of x) (number_at x.l 6Z) f y)} =
  let v = own_year (tables_of x) (number_at x.l 6Z) f y in own_year_def (tables_of x) (number_at x.l 6Z) f y; is_year_of_def x.l f v; none_from_def x.l f y; can_be_year_def x.l f y;
  if y = 0Z then () else begin year_table x f y; if is_filled x.l f y then () else own_told x f (y - 1Z) end
[@@decreases y]
let rec (common_told @ total) (x : {x : asked | is_asked x && number_at x.l 3Z <> 0Z}) (f : {f : t | 1Z <= f && f <= number_at x.l 5Z}) (y : {y : t | 0Z <= y && y <= number_at x.l 6Z && none_from x.l f (y + 1Z)}) :
    {u : unit | is_year_of x.l f (common_year (tables_of x) (number_at x.l 6Z) (number_at x.l 5Z) y)} =
  let columns = number_at x.l 5Z in let v = common_year (tables_of x) (number_at x.l 6Z) columns y in common_year_def (tables_of x) (number_at x.l 6Z) columns y; is_year_of_def x.l f v; none_from_def x.l f y; can_be_year_def x.l f y;
  if y = 0Z then () else begin last_all x.l y; full_is x y columns; if all_filled x.l y 1Z then () else common_told x f (y - 1Z) end
[@@decreases y]

let rec (absent_cut @ total) (l : word list) (p : t) (m : {m : t | p <= m && (m - p) mod 2Z = 0Z}) (stop : {s : t | m <= s}) : {u : unit | all_absent l p stop === (all_absent l p m && all_absent l m stop)} =
  all_absent_def l p stop; all_absent_def l p m; if p = m then () else absent_cut l (p + 2Z) m stop
[@@decreases m - p]
let (year_step @ total) (l : word list) (f : t) (y : t) : {u : unit | cells_at l f (y + 1Z) = cells_at l f y + 2Z * number_at l 4Z && cells_at l (f + 1Z) 1Z = cells_at l f (number_at l 6Z + 1Z)} =
  cells_at_def l f (y + 1Z); cells_at_def l f y; cells_at_def l (f + 1Z) 1Z; cells_at_def l f (number_at l 6Z + 1Z);
  row ((f - 1Z) * number_at l 6Z + y + 1Z) (number_at l 4Z)
let rec (never_is @ total) (x : {x : asked | is_asked x}) (f : {f : t | 1Z <= f && f <= number_at x.l 5Z}) (y : {y : t | 0Z <= y && y <= number_at x.l 6Z}) :
    {u : unit | let l = x.l in never_there (tables_of x) (number_at l 6Z) f y === all_absent l (cells_at l f 1Z) (cells_at l f (y + 1Z)) && cells_at l f 1Z <= cells_at l f (y + 1Z) && (cells_at l f (y + 1Z) - cells_at l f 1Z) mod 2Z = 0Z} =
  is_asked_def x; let l = x.l in never_there_def (tables_of x) (number_at l 6Z) f y; let p = cells_at l f 1Z in let stop = cells_at l f (y + 1Z) in all_absent_def l p stop;
  if y = 0Z then () else begin never_is x f (y - 1Z); year_table x f y; year_step l f y; absent_cut l p (cells_at l f y) stop end
[@@decreases y]

(* {1 The columns} *)

let[@def transparent] shared_of (x : asked) : t = let l = x.l in if number_at l 3Z = 0Z then -1Z else common_year (tables_of x) (number_at l 6Z) (number_at l 5Z) (number_at l 6Z)
let rec (common_up @ total) (l : table list) (last : t) (columns : t) (y : {y : t | 0Z <= y}) : {u : unit | 0Z <= common_year l last columns y} = common_year_def l last columns y; if y = 0Z then () else common_up l last columns (y - 1Z)
[@@decreases y]
let[@def] rec columns_in (l : answer list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + columns_in rest
let rec (columns_told @ total) (x : {x : asked | is_asked x}) (f : {f : t | 1Z <= f && f <= number_at x.l 5Z + 1Z}) (a : t option list)
    (more : {r : t option list | tail a (3Z * f - 2Z) === put_columns (column_answers (tables_of x) (number_at x.l 6Z) (number_at x.l 5Z) (shared_of x) f) r}) :
    {u : unit | columns_say x.l a f && tail a (3Z * number_at x.l 5Z + 1Z) === more && columns_in (column_answers (tables_of x) (number_at x.l 6Z) (number_at x.l 5Z) (shared_of x) f) = number_at x.l 5Z - f + 1Z} =
  is_asked_def x; let l = x.l in let last = number_at l 6Z in let columns = number_at l 5Z in let s = shared_of x in let r = column_answers (tables_of x) last columns s f in
  column_answers_def (tables_of x) last columns s f; put_columns_def r more; columns_say_def l a f; columns_in_def r;
  if columns < f then () else begin
    let o = 3Z * f - 2Z in none_from_def l f (last + 1Z); common_up (tables_of x) last columns last; (if number_at l 3Z = 0Z then own_told x f last else common_told x f last);
    match r with
    | [] -> ()
    | y :: rest ->
      let g = put_columns rest more in one_told a o y.year (put y.figure_ g); put_told a (o + 1Z) y.figure_ g; columns_told x (f + 1Z) a more;
      column_says_def l a f; value_def a o; is_none_def a o; gives_def a o y.year; column_figure_def (tables_of x) last f y.year; is_year_of_def l f y.year;
      (if y.year = 0Z then begin never_is x f last; year_step l f last; let why_ = if never_there (tables_of x) last f last then 1Z else 5Z in missing_def why_; over_def why_ 0Z; over_told a (o + 1Z) why_ 0Z end
       else begin year_table x f y.year; let p = own_cell l f y.year in is_at_def l p y.figure_; over_def (why l p) (number_at l p); missing_def (why l p); known_def (number_at l p); over_told a (o + 1Z) (why l p) (number_at l p) end)
  end
[@@decreases number_at x.l 5Z - f + 1Z]
let rec (answer_at @ total) (l : answer list) (a : t option list) (o : {o : t | 0Z <= o}) (more : {r : t option list | tail a o === put_columns l r}) (f : {f : t | 1Z <= f && f <= columns_in l}) :
    {u : unit | let c = answer_in l f in let q = o + 3Z * (f - 1Z) in num c = value a (q + 1Z) && value a (q + 2Z) = c.why} =
  put_columns_def l more; columns_in_def l; answer_in_def l f;
  match l with
  | [] -> ()
  | y :: rest -> let g = put_columns rest more in one_told a o y.year (put y.figure_ g); put_told a (o + 1Z) y.figure_ g; value_def a (o + 1Z); value_def a (o + 2Z); num_def y.figure_; if f <= 1Z then () else answer_at rest a (o + 3Z) more (f - 1Z)

(* {1 The sums} *)

let[@def] rec words_stand (l : word list) (q : t) (w : word list) : bool @ ghost = ghost_ (match w with [] -> true | x :: r -> word_at l q === x && words_stand l (q + 1Z) r)
let[@def] rec sums_stand (l : word list) (p : t) (s : word list list) : bool @ ghost = ghost_ (match s with [] -> true | w :: r -> number_at l p = words w && words_stand l (p + 1Z) w && sums_stand l (sum_end l p) r)
let[@def] rec how_many (l : word list list) : t = match l with [] -> 0Z | _ :: r -> 1Z + how_many r
let rec (nothing_behind @ total) (l : word list) (p : {p : t | 0Z <= p && rest_at l p === []}) (n : {n : t | 0Z <= n}) : {u : unit | rest_at l (p + n) === []} = step l p; if n = 0Z then () else nothing_behind l (p + 1Z) (n - 1Z)
[@@decreases n]
let rec (behind_is @ total) (l : word list) (p : {p : t | 0Z <= p}) (n : {n : t | 0Z <= n}) : {u : unit | words_behind n (rest_at l p) === rest_at l (p + n)} =
  words_behind_def n (rest_at l p); step l p; if n = 0Z then () else begin (match rest_at l p with [] -> nothing_behind l (p + 1Z) (n - 1Z) | _ :: _ -> behind_is l (p + 1Z) (n - 1Z)) end
[@@decreases n]
let rec (split_is @ total) (l : word list) (p : {p : t | 0Z <= p && p <= amount l}) (n : {n : t | 0Z <= n}) :
    {u : unit | match split n (rest_at l p) with Short -> amount l < p + n | Split (a, b) -> p + n <= amount l && b === rest_at l (p + n) && words a = n && words_stand l p a} =
  split_def n (rest_at l p); step l p; words_def []; words_stand_def l p [];
  if n = 0Z then () else match rest_at l p with [] -> () | w :: r -> split_is l (p + 1Z) (n - 1Z); (match split (n - 1Z) r with Short -> () | Split (a, _) -> words_def (w :: a); words_stand_def l p (w :: a))
[@@decreases n]
let rec (sums_are @ total) (l : word list) (p : {p : t | 0Z <= p && p <= amount l}) (n : {n : t | 0Z <= n}) :
    {u : unit | match sums_of n (rest_at l p) with No_sums -> not (sums_fit l p n) | Sums s -> sums_fit l p n && how_many s = n && sums_stand l p s} =
  let r = rest_at l p in sums_of_def n r; sums_fit_def l p n; step l p; word_is l p; sum_end_def l p; how_many_def []; sums_stand_def l p []; amount_rest l p; amount_def r;
  if n = 0Z then (match r with [] -> () | _ :: more -> amount_up more) else match r with
    | Word (Some k) :: rest when 0Z <= k ->
      split_is l (p + 1Z) k; (match split k rest with Short -> () | Split (a, b) -> sums_are l (p + 1Z + k) (n - 1Z); (match sums_of (n - 1Z) b with Sums more -> how_many_def (a :: more); sums_stand_def l p (a :: more) | No_sums -> ()))
    | _ -> ()
[@@decreases n]

let rec (words_up @ total) (w : word list) : {u : unit | 0Z <= words w && (words w = 0Z) === (w === [])} = words_def w; match w with [] -> () | _ :: r -> words_up r
let rec (has_is @ total) (l : word list) (f : t) (q : t) (w : {w : word list | words_stand l q w}) : {u : unit | has f w === again l f q (q + words w)} =
  has_def f w; words_stand_def l q w; words_def w; again_def l f q (q + words w); word_is l q; number_def (word_at l q); match w with [] -> () | _ :: r -> words_up r; has_is l f (q + 1Z) r
let rec (columns_are @ total) (l : word list) (q : t) (w : {w : word list | words_stand l q w}) : {u : unit | are_columns (number_at l 5Z) w === not (bad_columns l q (q + words w))} =
  are_columns_def (number_at l 5Z) w; words_stand_def l q w; words_def w; bad_columns_def l q (q + words w); argument_is l q 1Z (number_at l 5Z);
  match w with [] -> () | _ :: r -> words_up r; has_is l (number_at l q) (q + 1Z) r; columns_are l (q + 1Z) r
let rec (how_many_up @ total) (s : word list list) : {u : unit | 0Z <= how_many s} = how_many_def s; match s with [] -> () | _ :: r -> how_many_up r
let rec (all_are @ total) (l : word list) (p : t) (s : {s : word list list | sums_stand l p s}) :
    {u : unit | all_columns (number_at l 5Z) s === not (some_bad_sum l p (how_many s)) && none_empty s === not (some_empty_sum l p (how_many s))} =
  all_columns_def (number_at l 5Z) s; none_empty_def s; sums_stand_def l p s; how_many_def s; some_bad_sum_def l p (how_many s); some_empty_sum_def l p (how_many s); sum_end_def l p;
  match s with [] -> () | w :: r -> how_many_up r; words_up w; columns_are l (p + 1Z) w; all_are l (sum_end l p) r

let rec (picked_is @ total) (l : word list) (a : t option list) (x : answer list) (more : {r : t option list | tail a 1Z === put_columns x r && columns_in x = number_at l 5Z}) (q : t)
    (w : {w : word list | words_stand l q w && not (bad_columns l q (q + words w))}) : {u : unit | let c = picked x w in let stop = q + words w in first_missing c = sum_reason l a q stop && sum c = sum_total l a q stop} =
  let stop = q + words w in let c = picked x w in picked_def x w; words_stand_def l q w; words_def w; bad_columns_def l q stop; first_missing_def c; sum_def c; sum_reason_def l a q stop; sum_total_def l a q stop; argument_is l q 1Z (number_at l 5Z);
  match w with
  | [] -> ()
  | _ :: r -> words_up r; let f = number_at l q in answer_at x a 1Z more f; picked_is l a x more (q + 1Z) r; or_else_def (value a (3Z * f)) (sum_reason l a (q + 1Z) stop)
let rec (sums_told @ total) (l : word list) (a : t option list) (x : answer list) (more : {r : t option list | tail a 1Z === put_columns x r && columns_in x = number_at l 5Z}) (p : t)
    (s : {s : word list list | sums_stand l p s && not (some_bad_sum l p (how_many s))}) (o : {o : t | 1Z <= o && o <= size a && tail a o === put_sums x s}) : {u : unit | sums_say l a p (how_many s) o && size a = o + 2Z * how_many s} =
  put_sums_def x s; sums_stand_def l p s; how_many_def s; some_bad_sum_def l p (how_many s); sums_say_def l a p (how_many s) o; sum_end_def l p; tail_size a o;
  match s with
  | [] -> ()
  | w :: r ->
    how_many_up r; words_up w; picked_is l a x more (p + 1Z) w; let c = picked x w in let f = figure c true (sum c) in figure_is c true (sum c); no_answer_if_def false; no_answer_if_def (not true); or_else_def (first_missing c) 0Z;
    put_told a o f (put_sums x r); put_def f (put_sums x r); size_def (tail a o); size_def (Some f.why :: put_sums x r); size_up (put_sums x r); over_told a o (first_missing c) (sum c); sums_told l a x more (sum_end l p) r (o + 2Z)

(* {1 The answer} *)

let rec (columns_size @ total) (x : answer list) (r : t option list) : {u : unit | size (put_columns x r) = 3Z * columns_in x + size r && 0Z <= columns_in x} =
  put_columns_def x r; columns_in_def x; size_def (put_columns x r); match x with [] -> () | y :: more -> let g = put_columns more r in columns_size more r; put_def y.figure_ g; size_def (put y.figure_ g); size_def (Some y.figure_.why :: g)
let (all_told @ total) (x : {x : asked | is_asked x}) (s : {s : word list list | sums_stand x.l (sums_at x.l) s && how_many s = number_at x.l 7Z && not (some_bad_sum x.l (sums_at x.l) (number_at x.l 7Z))})
    (a : {a : t option list | gives a 0Z 0Z && (let l = x.l in tail a 1Z === latest_figures (number_at l 1Z) (number_at l 2Z) (number_at l 3Z) (number_at l 4Z) (number_at l 5Z) (number_at l 6Z) x.c s)}) : {u : unit | latest_says x.l a} =
  let l = x.l in is_asked_def x; latest_figures_def (number_at l 1Z) (number_at l 2Z) (number_at l 3Z) (number_at l 4Z) (number_at l 5Z) (number_at l 6Z) x.c s; latest_says_def l a;
  let y = column_answers (tables_of x) (number_at l 6Z) (number_at l 5Z) (shared_of x) 1Z in let more = put_sums y s in columns_told x 1Z a more; columns_size y more; size_up more; tail_size a 1Z; size_def (tail a 1Z); size_up (tail a 1Z);
  size_def a; gives_def a 0Z 0Z; out_def a 0Z; size_up a; let o = 3Z * number_at l 5Z + 1Z in sums_told l a y more (sums_at l) s o

let (products @ total) (f : {f : t | 0Z <= f}) (y : {y : t | 0Z <= y}) (w : {w : t | 0Z <= w}) : {u : unit | 0Z <= f * y * w} = let _ : {u : unit | 0Z <= f * y} = () in ()
let (latest_told @ total) (l : word list) : {u : unit | let a = latest_reply l in settled (latest_question l) (latest_argument l) (latest_size l) (latest_range l) (latest_says l a) a} =
  let a = latest_reply l in settled_def (latest_question l) (latest_argument l) (latest_size l) (latest_range l) (latest_says l a) a;
  latest_reply_def l; latest_question_def l; latest_argument_def l; latest_size_def l; latest_range_def l; answer_is a; size_def [];
  amount_up l; rest_at_def l 0Z; step l 0Z; step l 1Z; step l 2Z; step l 3Z; step l 4Z; step l 5Z; step l 6Z; step l 7Z; sums_at_def l;
  match l with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest ->
    word_is l 4Z; word_is l 5Z; word_is l 6Z; word_is l 7Z; amount_rest l 8Z; amount_up rest;
    let all = number_at l 4Z in let columns = number_at l 5Z in let last = number_at l 6Z in let n = number_at l 7Z in
    if is_number l 4Z && is_number l 5Z && is_number l 6Z && is_number l 7Z && 0Z <= all && 0Z <= columns && 0Z <= last && 0Z <= n && sums_at l <= amount l then begin
      let cells = columns * last * all in products columns last all; behind_is l 8Z (2Z * cells); sums_are l (sums_at l) n;
      match sums_of n (words_behind (2Z * cells) rest) with
      | No_sums -> ()
      | Sums s ->
        all_are l (sums_at l) s; argument_is l 1Z 1Z all; argument_is l 2Z 0Z 1Z; argument_is l 3Z 0Z 1Z; outside_def 1Z columns 20Z; outside_def 1Z last 100Z;
        some_cells l 8Z cells (-100_000_000_000_000Z) 100_000_000_000_000Z;
        if latest_argument l || latest_size l || latest_range l then () else begin let x = { l; c = first_cells cells (cells_of rest); n = columns * last } in is_asked_def x; all_told x s a end
    end else ()
  | _ -> ()

(* {1 No other answer} *)

let rec (not_later @ total) (l : word list) (f : t) (y : t) (z : {z : t | y <= z && z <= number_at l 6Z && can_be_year l f z}) : {u : unit | not (none_from l f y)} = none_from_def l f y; if y = z then () else not_later l f (y + 1Z) z
[@@decreases z - y]
let (year_one @ total) (l : word list) (f : t) (y : {y : t | is_year_of l f y}) (z : {z : t | is_year_of l f z}) : {u : unit | y = z} =
  is_year_of_def l f y; is_year_of_def l f z; if y < z then not_later l f (y + 1Z) z else if z < y then not_later l f (z + 1Z) y else ()
let rec (columns_one @ total) (l : word list) (a : t option list) (b : t option list) (f : {f : t | 1Z <= f && f <= number_at l 5Z + 1Z && same_before a b (3Z * f - 2Z) && columns_say l a f && columns_say l b f}) : {u : unit | same_before a b (3Z * number_at l 5Z + 1Z)} =
  columns_say_def l a f; columns_say_def l b f;
  if number_at l 5Z < f then () else begin
    let o = 3Z * f - 2Z in column_says_def l a f; column_says_def l b f; let y = value a o in year_one l f y (value b o); value_def a o; value_def b o; is_none_def a o; is_none_def b o; same_before_def a b (o + 1Z);
    (if y = 0Z then figure_more a b (o + 1Z) (if all_absent l (cells_at l f 1Z) (cells_at l (f + 1Z) 1Z) then 1Z else 5Z) 0Z else figure_more a b (o + 1Z) (why l (own_cell l f y)) (number_at l (own_cell l f y)));
    columns_one l a b (f + 1Z) end
[@@decreases number_at l 5Z - f + 1Z]
let rec (sum_same @ total) (l : word list) (a : t option list) (b : {b : t option list | same_before a b (3Z * number_at l 5Z + 1Z)}) (q : t) (stop : {s : t | not (bad_columns l q s)}) :
    {u : unit | sum_reason l a q stop = sum_reason l b q stop && sum_total l a q stop = sum_total l b q stop} =
  sum_reason_def l a q stop; sum_reason_def l b q stop; sum_total_def l a q stop; sum_total_def l b q stop; bad_columns_def l q stop;
  if stop <= q then () else begin
    argument_is l q 1Z (number_at l 5Z); let f = number_at l q in let o = 3Z * number_at l 5Z + 1Z in last_same a b o (3Z * f); last_same a b o (3Z * f - 1Z); sum_same l a b (q + 1Z) stop end
[@@decreases if q < stop then stop - q else 0Z]
let rec (sums_one @ total) (l : word list) (a : t option list) (b : {b : t option list | same_before a b (3Z * number_at l 5Z + 1Z)}) (p : t) (n : {n : t | 0Z <= n && not (some_bad_sum l p n)})
    (o : {o : t | 0Z <= o && same_before a b o && sums_say l a p n o && sums_say l b p n o}) : {u : unit | same_before a b (o + 2Z * n)} =
  sums_say_def l a p n o; sums_say_def l b p n o; some_bad_sum_def l p n; let stop = sum_end l p in
  if n = 0Z then () else begin sum_same l a b (p + 1Z) stop; figure_more a b o (sum_reason l a (p + 1Z) stop) (sum_total l a (p + 1Z) stop); sums_one l a b stop (n - 1Z) (o + 2Z) end
[@@decreases n]
let (latest_one @ total) (l : {l : word list | latest_question l && not (latest_argument l)}) (a : {a : t option list | gives a 0Z 0Z && latest_says l a}) (b : {b : t option list | gives b 0Z 0Z && latest_says l b}) : {u : unit | a === b} =
  latest_question_def l; latest_argument_def l; latest_says_def l a; latest_says_def l b; same_before_def a b 0Z; one_more a b 0Z 0Z; columns_one l a b 1Z; sums_one l a b (sums_at l) (number_at l 7Z) (3Z * number_at l 5Z + 1Z); same_list a b
