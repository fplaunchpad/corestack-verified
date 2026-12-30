(* engine_spec.ml and lines_plain.ml refuse the same questions for the same reason. *)
open Bigint
open Word_spec
open Cell_spec
open Layers_spec
open Reduce_spec
open Engine_spec
open Plain
open Names_plain
open Pattern_plain
open Lines_plain
open Place_laws
open Grid_laws
open Names_laws
open Pattern_read_laws
open Stand_laws

(* {1 The columns of a figure} *)

let rec (among_is @ total) (l : word list) (i : t) (high : t) (w : {w : word list | Latest_laws.words_stand l i w}) : {u : unit | all_among high w === not (beyond l i (i + words w) high)} =
  Latest_laws.words_stand_def l i w; words_def w; all_among_def high w; beyond_def l i (i + words w) high; match w with [] -> () | _ :: more -> amount_up more; argument_is l i 1Z high; among_is l (i + 1Z) high more
let rec (once_is @ total) (l : word list) (c : t) (i : t) (w : {w : word list | Latest_laws.words_stand l i w}) : {u : unit | among c w === once_more l c i (i + words w)} =
  Latest_laws.words_stand_def l i w; words_def w; among_def c w; once_more_def l c i (i + words w); match w with [] -> () | _ :: more -> amount_up more; argument_is l i 1Z 1Z; once_is l c (i + 1Z) more
let rec (twice_is @ total) (l : word list) (i : t) (w : {w : word list | Latest_laws.words_stand l i w}) : {u : unit | none_twice w === not (repeated l i (i + words w))} =
  Latest_laws.words_stand_def l i w; words_def w; none_twice_def w; repeated_def l i (i + words w); match w with [] -> () | _ :: more -> amount_up more; argument_is l i 1Z 1Z; once_is l (number_at l i) (i + 1Z) more; twice_is l (i + 1Z) more

(* Column [c] of those that were read is the one at its place. *)
let rec (years_there @ total) (l : word list) (w : t) (p : t) (x : {x : column list | columns_here l w p x}) (c : {c : t | 1Z <= c && c <= how_many_columns x}) : {u : unit | years_at x c = number_at l (columns_end l p (c - 1Z))} =
  columns_here_def l w p x; how_many_columns_def x; years_at_def x c; columns_end_def l p (c - 1Z); match x with [] -> () | h :: more -> is_column_def l w p h; if c = 1Z then () else years_there l w (column_end l p) more (c - 1Z)
let[@def transparent] are_columns (l : word list) (x : column list) : bool @ ghost = ghost_ (columns_here l 1Z 11Z x && how_many_columns x = number_at l 6Z)
let (years_is @ total) (l : word list) (x : {x : column list | are_columns l x}) (c : {c : t | 1Z <= c && c <= number_at l 6Z}) : {u : unit | years_at x c = years_in l c} = years_there l 1Z 11Z x c; years_in_def l c; column_at_def l c
let rec (uneven_is @ total) (l : word list) (x : {x : column list | are_columns l x}) (years : t) (i : t) (w : {w : word list | Latest_laws.words_stand l i w && all_among (number_at l 6Z) w}) :
    {u : unit | same_years x years w === not (uneven l years i (i + words w))} =
  Latest_laws.words_stand_def l i w; words_def w; same_years_def x years w; uneven_def l years i (i + words w); all_among_def (number_at l 6Z) w;
  match w with [] -> () | _ :: more -> amount_up more; argument_is l i 1Z (number_at l 6Z); years_is l x (number_at l i); uneven_is l x years (i + 1Z) more

(* {1 The figures} *)

let[@def transparent] things_in (l : word list) : sizes = { columns_there = number_at l 6Z; names_there = number_at l 7Z; values_there = number_at l 8Z }
let (extra_is @ total) (l : word list) (kind : t) (i : t) : {u : unit | right_extra kind (word_at l i) === not (bad_extra l kind i)} =
  right_extra_def kind (word_at l i); bad_extra_def l kind i; argument_is l i (-10_000_000_000_000_000Z) 10_000_000_000_000_000Z; argument_is l i 0Z 1Z; argument_is l i 0Z 0Z
let (number_right @ total) (kind : t) (n : t) : {u : unit | right_number kind n === not (bad_number kind n)} = right_number_def kind n; bad_number_def kind n; outside_def 1Z n 20Z
let (columns_right @ total) (l : word list) (x : {x : column list | are_columns l x}) (kind : t) (i : t) (w : {w : word list | Latest_laws.words_stand l i w && all_among (number_at l 6Z) w && 1Z <= words w}) :
    {u : unit | let stop = i + words w in let years = years_in l (number_at l i) in
      right_columns x kind w === not ((kind <> 3Z && repeated l i stop) || ((kind = 3Z || kind = 5Z) && uneven l years i stop) || (kind = 6Z && 2Z <= years))} =
  right_columns_def x kind w; first_of_def w; words_def w; all_among_def (number_at l 6Z) w; Latest_laws.words_stand_def l i w; twice_is l i w;
  match w with [] -> () | _ :: _ -> argument_is l i 1Z (number_at l 6Z); years_is l x (number_at l i); uneven_is l x (years_in l (number_at l i)) i w
(* A name or a layer of values is no column, so its number says nothing of years. *)
let (others_right @ total) (l : word list) (x : column list) (kind : {k : t | k = 7Z || k = 8Z}) (i : t) (w : {w : word list | Latest_laws.words_stand l i w}) : {u : unit | right_columns x kind w === not (repeated l i (i + words w))} = right_columns_def x kind w; twice_is l i w
let (wanted_is @ total) (l : word list) (x : {x : column list | are_columns l x}) (p : t) (f : {f : wanted | is_wanted_at l p f}) : {u : unit | is_wanted x (things_in l) f === not (bad_wanted l p)} =
  is_wanted_at_def l p f; is_wanted_def x (things_in l) f; bad_wanted_def l p; wanted_end_def l p; argument_is l p 1Z 8Z; argument_is l (p + 1Z) 0Z 1Z; let kind = number_at l p in extra_is l kind (p + 2Z);
  let w = f.columns in let i = p + 4Z in number_right kind (words w); things_def (things_in l) kind; how_many_things_def l kind; among_is l i (how_many_things l kind) w; right_number_def kind (words w);
  if is_from_to 1Z f.kind 8Z && right_number kind (words w) && all_among (how_many_things l kind) w then (if kind = 7Z || kind = 8Z then others_right l x kind i w else columns_right l x kind i w) else ()
let rec (wanteds_are @ total) (l : word list) (x : {x : column list | are_columns l x}) (p : t) (f : {f : wanted list | wanteds_here l p f}) :
    {u : unit | are_wanted x (things_in l) f === not (bad_wanteds l p (how_many_wanted f)) && 0Z <= how_many_wanted f} =
  wanteds_here_def l p f; are_wanted_def x (things_in l) f; bad_wanteds_def l p (how_many_wanted f); how_many_wanted_def f; match f with [] -> () | h :: more -> wanted_is l x p h; wanteds_are l x (wanted_end l p) more

(* {1 The patterns} *)

let rec (conditions_right @ total) (l : word list) (c : t) (x : {x : Pattern_spec.condition list | conditions_here l c x}) : {u : unit | Pattern_spec.are_conditions (Pattern_spec.ten_to 300Z) (number_at l 9Z) x === not (wrong_conditions l c (conditions_end c x))} =
  greatest_is (); let top = greatest () in let stop = conditions_end c x in Pattern_spec.are_conditions_def top (number_at l 9Z) x; conditions_here_def l c x; wrong_conditions_def l c stop; Pattern_spec.how_many_conditions_def x; conditions_end_def c x;
  match x with
  | [] -> ()
  | y :: r -> how_many_up r; Pattern_spec.is_condition_def top (number_at l 9Z) y; bad_fraction_def l (c + 2Z); argument_is l c 1Z (number_at l 9Z); argument_is l (c + 1Z) 1Z 6Z; argument_is l (c + 2Z) (0Z - top) top; argument_is l (c + 3Z) 1Z top;
    conditions_end_def (c + 4Z) r; conditions_right l (c + 4Z) r
let rec (table_right @ total) (l : word list) (p : t) (x : {x : Pattern_spec.pattern list | table_here l p x}) :
    {u : unit | Pattern_spec.is_table (Pattern_spec.ten_to 300Z) (number_at l 9Z) x === not (wrong_table l p (how_many_patterns x)) && 0Z <= how_many_patterns x} =
  let n = how_many_patterns x in Pattern_spec.is_table_def (Pattern_spec.ten_to 300Z) (number_at l 9Z) x; table_here_def l p x; wrong_table_def l p n; how_many_patterns_def x; pattern_end_def l p;
  match x with
  | [] -> ()
  | y :: r -> argument_is l p 0Z 1Z; conditions_right l (p + 2Z) y.Pattern_spec.conditions; conditions_end_def (p + 2Z) y.Pattern_spec.conditions; table_right l (pattern_end l p) r

(* {1 Sizes} *)

let rec (years_right @ total) (l : word list) (w : t) (p : t) (x : {x : column list | columns_here l w p x}) : {u : unit | right_years x === not (bad_years l p (how_many_columns x)) && 0Z <= how_many_columns x} =
  columns_here_def l w p x; how_many_columns_def x; right_years_def x; bad_years_def l p (how_many_columns x); match x with [] -> () | h :: more -> is_column_def l w p h; outside_def 1Z (number_at l p) 1_000Z; years_right l w (column_end l p) more
let rec (named_right @ total) (l : {l : word list | 0Z <= number_at l 2Z}) (p : t) (x : {x : Names_spec.name list list | named_here l 1Z p x}) :
    {u : unit | let k = how_many_named x in let all = k * number_at l 2Z in 0Z <= k && all_short_names x === not (some_long_name l p all) && all_names x === not (some_bad_name l p all)} =
  let w = number_at l 2Z in let k = how_many_named x in named_here_def l 1Z p x; how_many_named_def x; all_short_names_def x; all_names_def x; some_long_name_def l p 0Z; some_bad_name_def l p 0Z; names_end_def l p 0Z;
  match x with
  | [] -> ()
  | h :: more -> are_names_of_def l 1Z p h; names_wrong l p h; named_right l (names_end l p w) more; let _ : {u : unit | k * w = w + (k - 1Z) * w} = () in not_less (k - 1Z) w; names_behind l p w ((k - 1Z) * w)
let rec (lines_right @ total) (l : word list) (p : t) (x : {x : list_line list | list_lines_here l p x}) :
    {u : unit | let k = how_many_list_lines x in 0Z <= k && short_lines x === not (long_list l p k) && list_keys x === not (bad_list_key l p k)} =
  let k = how_many_list_lines x in list_lines_here_def l p x; how_many_list_lines_def x; short_lines_def x; list_keys_def x; long_list_def l p k; bad_list_key_def l p k;
  match x with [] -> () | h :: more -> is_list_line_def l p h; is_bag_def l p h.bag; word_is l (p + 1Z); word_is l p; bad_key_def l p; is_right_key_def h.watershed; lines_right l (list_end l p) more

(* {1 Ranges} *)

let rec (bad_apart @ total) (l : word list) (p : t) (n : {n : t | 0Z <= n}) (m : {m : t | 0Z <= m}) (low : t) (high : t) :
    {u : unit | let q = p + 2Z * n in some_bad l p (q + 2Z * m) low high === (some_bad l p q low high || some_bad l q (q + 2Z * m) low high)} =
  let q = p + 2Z * n in some_bad_def l p (q + 2Z * m) low high; some_bad_def l p q low high; if n = 0Z then () else bad_apart l (p + 2Z) (n - 1Z) m low high
[@@decreases n]
(* Rows that are in their range stand there as cells. *)
let[@def] rec rows_stand (l : word list) (p : t) (years : t) (x : cell list list) : bool @ ghost = ghost_ (match x with [] -> true | r :: more -> stand l p r && count r = years && rows_stand l (p + 2Z * years) years more)
let rec (rows_right @ total) (l : word list) (p : t) (years : {y : t | 0Z <= y}) (x : {x : cell list list | rows_here l p years x}) (low : t) :
    {u : unit | let k = how_many_rows x in 0Z <= k && rows_fit low x === not (some_bad l p (p + 2Z * (years * k)) low 100_000_000_000_000Z) && (not (rows_fit low x) || rows_stand l p years x)} =
  let high = 100_000_000_000_000Z in let k = how_many_rows x in rows_here_def l p years x; how_many_rows_def x; rows_fit_def low x; rows_stand_def l p years x; some_bad_def l p p low high;
  match x with [] -> () | r :: more -> row_range l p r low high; rows_right l (p + 2Z * years) years more low; one_less years k; not_less years (k - 1Z); bad_apart l p years (years * (k - 1Z)) low high

let rec (wanted_up @ total) (f : wanted list) : {u : unit | 0Z <= how_many_wanted f} = how_many_wanted_def f; match f with [] -> () | _ :: more -> wanted_up more
let rec (second_is @ total) (l : word list) (c : {c : t | c <> 0Z}) (p : t) (f : {f : wanted list | wanteds_here l p f && not (bad_wanteds l p (how_many_wanted f))}) : {u : unit | is_second c f === divides l c p (how_many_wanted f)} =
  wanteds_here_def l p f; is_second_def c f; divides_def l c p (how_many_wanted f); how_many_wanted_def f; bad_wanteds_def l p (how_many_wanted f);
  match f with
  | [] -> ()
  | h :: more ->
    wanted_up more; second_is l c (wanted_end l p) more; is_wanted_at_def l p h; argument_is l p 1Z 8Z; let w = h.columns in second_of_def w; bad_wanted_def l p; bad_number_def (number_at l p) (words w); wanted_end_def l p; words_def w; Latest_laws.words_stand_def l (p + 4Z) w;
    (match w with [] -> () | _ :: r -> words_def r; Latest_laws.words_stand_def l (p + 5Z) r; argument_is l (p + 5Z) 1Z 1Z)

(* The columns with all their cells in range, from watershed [w] on. *)
let[@def] rec columns_ready (l : word list) (w : t) (p : t) (x : column list) : bool @ ghost = ghost_ (match x with
  | [] -> true
  | c :: more -> c.years = number_at l p && 0Z <= c.years && rows_stand l (p + 1Z + 2Z * (c.years * (w - 1Z))) c.years c.rows_ && how_many_rows c.rows_ = number_at l 2Z - w + 1Z && columns_ready l w (column_end l p) more)
let[@def transparent] are_figures (l : word list) (f : wanted list) : bool @ ghost = ghost_ (let p = wanteds_at l in wanteds_here l p f && how_many_wanted f = number_at l 9Z && not (bad_wanteds l p (number_at l 9Z)))
let rec (columns_ranged @ total) (l : word list) (f : {f : wanted list | are_figures l f}) (c : {c : t | 1Z <= c}) (p : t) (x : {x : column list | columns_here l 1Z p x}) :
    {u : unit | columns_fit f c x === not (bad_columns_ l c p (how_many_columns x)) && (not (columns_fit f c x) || columns_ready l 1Z p x)} =
  columns_here_def l 1Z p x; how_many_columns_def x; columns_fit_def f c x; bad_columns__def l c p (how_many_columns x); columns_ready_def l 1Z p x;
  match x with
  | [] -> ()
  | h :: more ->
    is_column_def l 1Z p h; let _ : {u : unit | h.years * (1Z - 1Z) = 0Z} = () in second_is l c (wanteds_at l) f; lowest_def l c; let low = if is_second c f then 0Z else -100_000_000_000_000Z in
    column_end_def l p; rows_right l (p + 1Z) h.years h.rows_ low; years_right l 1Z (column_end l p) more; columns_ranged l f (c + 1Z) (column_end l p) more

let rec (value_lines_right @ total) (l : word list) (p : t) (x : {x : value_line list | value_lines_here l p x}) : {u : unit | value_lines x === not (bad_lines l p (how_many_value_lines x)) && 0Z <= how_many_value_lines x} =
  value_lines_here_def l p x; how_many_value_lines_def x; value_lines_def x; bad_lines_def l p (how_many_value_lines x);
  match x with [] -> () | h :: more -> word_is l p; word_is l (p + 1Z); bad_key_def l p; is_right_key_def h.village; argument_is l (p + 1Z) (-100_000_000_000_000Z) 100_000_000_000_000Z; value_lines_right l (p + 2Z) more
let rec (layers_right @ total) (l : word list) (p : t) (x : {x : values list | layers_here l p x}) : {u : unit | layers_fit x === not (bad_layers l p (how_many_layers x)) && 0Z <= how_many_layers x} =
  layers_here_def l p x; how_many_layers_def x; layers_fit_def x; bad_layers_def l p (how_many_layers x);
  match x with [] -> () | h :: more -> layers_right l (layer_end l p) more; is_values_def l p h; (match h with No_layer -> () | Layer y -> value_lines_right l (p + 2Z) y)

(* {1 A question} *)

let (arguments_are @ total) (l : word list) (q : {q : engine | is_read_as l q}) :
    {u : unit | (is_from_to 0Z (word_at l 3Z) 1Z && is_from_to 0Z (word_at l 4Z) 1Z && is_from_to 0Z (word_at l 5Z) 1_000_000_000Z && right_arguments (counts_in l) q) === not (engine_argument l) && (not (right_arguments (counts_in l) q) || are_figures l q.wanted_)} =
  is_read_as_def l q; counts_in_def l; right_arguments_def (counts_in l) q; engine_argument_def l; argument_is l 3Z 0Z 1Z; argument_is l 4Z 0Z 1Z; argument_is l 5Z 0Z 1_000_000_000Z;
  wanteds_are l q.columns_ (wanteds_at l) q.wanted_; table_right l (patterns_at l) q.table
let (lists_count @ total) (l : word list) (q : {q : engine | is_read_as l q}) : {u : unit | match q.lists_ with No_lists -> how_many_lists l = 0Z | Lists x -> how_many_lists l = how_many_list_lines x && list_lines_here l (lists_at l + 2Z) x} =
  is_read_as_def l q; lists_here_def l (lists_at l) q.lists_; how_many_lists_def l
let (names_right @ total) (l : {l : word list | 0Z <= number_at l 2Z}) (q : {q : engine | is_read_as l q}) :
    {u : unit | let p = names_at l in let all = all_names_there l in all_short_names q.names_ === not (some_long_name l p all) && all_names q.names_ === not (some_bad_name l p all)} =
  is_read_as_def l q; named_right l (names_at l) q.names_; all_names_there_def l; let _ : {u : unit | number_at l 2Z <> 0Z || number_at l 7Z * number_at l 2Z = 0Z} = () in how_many_named_def [];
  some_long_name_def l (names_at l) 0Z; some_bad_name_def l (names_at l) 0Z; all_short_names_def []; all_names_def []
let (sizes_are @ total) (l : {l : word list | 0Z <= number_at l 2Z}) (q : {q : engine | is_read_as l q}) : {u : unit | right_sizes (counts_in l) q === not (engine_size l)} =
  counts_in_def l; right_sizes_def (counts_in l) q; engine_size_def l; names_right l q; lists_count l q; is_read_as_def l q; years_right l 1Z 11Z q.columns_; table_is l (patterns_at l) q.table;
  lists_short_def q.lists_; long_list_def l (lists_at l + 2Z) 0Z; match q.lists_ with No_lists -> () | Lists x -> lines_right l (lists_at l + 2Z) x
let (ranges_are @ total) (l : {l : word list | 0Z <= number_at l 2Z}) (q : {q : engine | is_read_as l q && are_figures l q.wanted_}) :
    {u : unit | right_ranges q === not (engine_range l) && (not (right_ranges q) || columns_ready l 1Z 11Z q.columns_)} =
  right_ranges_def q; engine_range_def l; names_right l q; lists_count l q; is_read_as_def l q; columns_ranged l q.wanted_ 1Z 11Z q.columns_; layers_right l (layers_at l) q.values_;
  bad_list_key_def l (lists_at l + 2Z) 0Z; match q.lists_ with No_lists -> () | Lists x -> lines_right l (lists_at l + 2Z) x
