(* Section 5 a second time, about the places of a line: where its parts stand, when it is a question, and when it is refused. Number 0 is the first word.

   Places: 2 W, 3 unknown, 4 unrated, 5 crit, 6 C, 7 N, 8 V, 9 F, 10 P, and from 11 on the columns, the names, the lists, the layers of values, the figures and the
   patterns. A column is one word, how many cells a row has, and then the cells of all watersheds. All names stand behind one another, column by column. *)
open Bigint
open Word_spec
open Plain
open Names_plain
open Pattern_plain

(* {1 Where things stand}  Each is the place behind a thing that starts at place [p], or behind [n] of them. *)

let[@def] column_end (l : word list) (p : t) : t = p + 1Z + 2Z * (number_at l p * number_at l 2Z)
let[@def] rec columns_end (l : word list) (p : t) (n : t) : t = if n <= 0Z then p else columns_end l (column_end l p) (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]
(* A line of the lists is a watershed and the mark, or a watershed, how many entries it has, and these. *)
let[@def] list_end (l : word list) (p : t) : t = if is_mark l (p + 1Z) then p + 2Z else p + 2Z + number_at l (p + 1Z)
let[@def] rec lists_end (l : word list) (p : t) (n : t) : t = if n <= 0Z then p else lists_end l (list_end l p) (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]
(* A layer of values is 0, or 1, how many lines, and two words for each. *)
let[@def] layer_end (l : word list) (p : t) : t = if number_at l p = 0Z then p + 1Z else p + 2Z + 2Z * number_at l (p + 1Z)
let[@def] rec layers_end (l : word list) (p : t) (n : t) : t = if n <= 0Z then p else layers_end l (layer_end l p) (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]
(* A figure is its kind, its gaps, its extra, how many columns, and their numbers. *)
let[@def] wanted_end (l : word list) (p : t) : t = p + 4Z + number_at l (p + 3Z)
let[@def] rec wanteds_end (l : word list) (p : t) (n : t) : t = if n <= 0Z then p else wanteds_end l (wanted_end l p) (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]

let[@def] names_at (l : word list) : t = columns_end l 11Z (number_at l 6Z)
let[@def] all_names_there (l : word list) : t = number_at l 7Z * number_at l 2Z
let[@def] lists_at (l : word list) : t = names_end l (names_at l) (all_names_there l)
let[@def] layers_at (l : word list) : t = let p = lists_at l in if number_at l p = 0Z then p + 1Z else lists_end l (p + 2Z) (number_at l (p + 1Z))
let[@def] wanteds_at (l : word list) : t = layers_end l (layers_at l) (number_at l 8Z)
let[@def] patterns_at (l : word list) : t = wanteds_end l (wanteds_at l) (number_at l 9Z)
(* Column [c], layer [v] and figure [f], each counted from 1, and the name of watershed [w] in column [c] of names. *)
let[@def] column_at (l : word list) (c : t) : t = columns_end l 11Z (c - 1Z)
let[@def] years_in (l : word list) (c : t) : t = number_at l (column_at l c)
let[@def] layer_at (l : word list) (v : t) : t = layers_end l (layers_at l) (v - 1Z)
let[@def] wanted_at (l : word list) (f : t) : t = wanteds_end l (wanteds_at l) (f - 1Z)
let[@def] name_place (l : word list) (c : t) (w : t) : t = names_end l (names_at l) ((c - 1Z) * number_at l 2Z + (w - 1Z))

(* {1 A question} *)

let[@def] is_length (l : word list) (p : t) : bool = is_number l p && 0Z <= number_at l p
let[@def] rec columns_stand (l : word list) (p : t) (n : t) : bool = n <= 0Z || (is_length l p && column_end l p <= amount l && columns_stand l (column_end l p) (n - 1Z))
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec lists_stand (l : word list) (p : t) (n : t) : bool =
  n <= 0Z || ((is_mark l (p + 1Z) || is_length l (p + 1Z)) && list_end l p <= amount l && lists_stand l (list_end l p) (n - 1Z))
[@@decreases if n <= 0Z then 0Z else n]
let[@def] is_layer (l : word list) (p : t) : bool = is_number l p && (number_at l p = 0Z || (number_at l p = 1Z && is_length l (p + 1Z)))
let[@def] rec layers_stand (l : word list) (p : t) (n : t) : bool = n <= 0Z || (is_layer l p && layer_end l p <= amount l && layers_stand l (layer_end l p) (n - 1Z))
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec wanteds_stand (l : word list) (p : t) (n : t) : bool = n <= 0Z || (is_length l (p + 3Z) && wanted_end l p <= amount l && wanteds_stand l (wanted_end l p) (n - 1Z))
[@@decreases if n <= 0Z then 0Z else n]
(* A word from place [p] on is neither a number nor the mark. *)
let[@def] rec some_strange (l : word list) (p : t) : bool = p < amount l && ((not (is_number l p) && not (is_mark l p)) || some_strange l (p + 1Z))
[@@decreases if p < amount l then amount l - p else 0Z]
let[@def] parts_stand (l : word list) : bool =
  is_length l 6Z && is_length l 7Z && is_length l 8Z && is_length l 9Z && is_length l 10Z && columns_stand l 11Z (number_at l 6Z) && names_fit l (names_at l) (all_names_there l)
  && is_layer l (lists_at l) && (number_at l (lists_at l) = 0Z || lists_stand l (lists_at l + 2Z) (number_at l (lists_at l + 1Z))) && layers_stand l (layers_at l) (number_at l 8Z)
  && wanteds_stand l (wanteds_at l) (number_at l 9Z) && table_fits l (patterns_at l) (number_at l 10Z) && table_end l (patterns_at l) (number_at l 10Z) = amount l
let[@def] can_be_read (l : word list) : bool = not (some_strange l 3Z) && parts_stand l

(* {1 Argument} *)

(* The columns of a figure stand from place [i] up to [stop]. *)
let[@def] rec beyond (l : word list) (i : t) (stop : t) (high : t) : bool = i < stop && (bad_argument l i 1Z high || beyond l (i + 1Z) stop high)
[@@decreases if i < stop then stop - i else 0Z]
let[@def] rec once_more (l : word list) (c : t) (i : t) (stop : t) : bool = i < stop && (number_at l i = c || once_more l c (i + 1Z) stop)
[@@decreases if i < stop then stop - i else 0Z]
let[@def] rec repeated (l : word list) (i : t) (stop : t) : bool = i < stop && (once_more l (number_at l i) (i + 1Z) stop || repeated l (i + 1Z) stop)
[@@decreases if i < stop then stop - i else 0Z]
let[@def] rec uneven (l : word list) (years : t) (i : t) (stop : t) : bool = i < stop && (years_in l (number_at l i) <> years || uneven l years (i + 1Z) stop)
[@@decreases if i < stop then stop - i else 0Z]
let[@def] how_many_things (l : word list) (kind : t) : t = if kind = 8Z then number_at l 8Z else if kind = 7Z then number_at l 7Z else number_at l 6Z
let[@def] bad_extra (l : word list) (kind : t) (i : t) : bool =
  if kind = 5Z then bad_argument l i (-10_000Z * 1_000_000_000_000Z) (10_000Z * 1_000_000_000_000Z) else if kind = 7Z then bad_argument l i 0Z 1Z else bad_argument l i 0Z 0Z
let[@def] bad_number (kind : t) (n : t) : bool = if kind = 4Z || kind = 5Z then outside 1Z n 20Z else if kind = 3Z then n <> 2Z else n <> 1Z
let[@def] bad_wanted (l : word list) (p : t) : bool =
  let kind = number_at l p in let first = p + 4Z in let stop = wanted_end l p in
  bad_argument l p 1Z 8Z || bad_argument l (p + 1Z) 0Z 1Z || bad_extra l kind (p + 2Z) || bad_number kind (stop - first) || beyond l first stop (how_many_things l kind)
  || (kind <> 3Z && repeated l first stop) || ((kind = 3Z || kind = 5Z) && uneven l (years_in l (number_at l first)) first stop) || (kind = 6Z && 2Z <= years_in l (number_at l first))
let[@def] rec bad_wanteds (l : word list) (p : t) (n : t) : bool = 1Z <= n && (bad_wanted l p || bad_wanteds l (wanted_end l p) (n - 1Z))
[@@decreases if n <= 0Z then 0Z else n]
(* The conditions stand from place [c] up to [stop], four words each. *)
let[@def] rec wrong_conditions (l : word list) (c : t) (stop : t) : bool =
  c < stop && (bad_argument l c 1Z (number_at l 9Z) || bad_argument l (c + 1Z) 1Z 6Z || bad_fraction l (c + 2Z) || wrong_conditions l (c + 4Z) stop)
[@@decreases if c < stop then stop - c else 0Z]
let[@def] rec wrong_table (l : word list) (p : t) (n : t) : bool = 1Z <= n && (bad_argument l p 0Z 1Z || wrong_conditions l (p + 2Z) (pattern_end l p) || wrong_table l (pattern_end l p) (n - 1Z))
[@@decreases if n <= 0Z then 0Z else n]
let[@def] engine_argument (l : word list) : bool =
  bad_argument l 3Z 0Z 1Z || bad_argument l 4Z 0Z 1Z || bad_argument l 5Z 0Z 1_000_000_000Z || bad_wanteds l (wanteds_at l) (number_at l 9Z) || wrong_table l (patterns_at l) (number_at l 10Z)

(* {1 Size} *)

let[@def] rec bad_years (l : word list) (p : t) (n : t) : bool = 1Z <= n && (outside 1Z (number_at l p) 1_000Z || bad_years l (column_end l p) (n - 1Z))
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec long_list (l : word list) (p : t) (n : t) : bool = 1Z <= n && (10_001Z <= number_at l (p + 1Z) || long_list l (list_end l p) (n - 1Z))
[@@decreases if n <= 0Z then 0Z else n]
let[@def] how_many_lists (l : word list) : t = if number_at l (lists_at l) = 0Z then 0Z else number_at l (lists_at l + 1Z)
let[@def] engine_size (l : word list) : bool =
  1_001Z <= number_at l 9Z || 101Z <= number_at l 10Z || bad_lengths l (patterns_at l) (number_at l 10Z) || bad_years l 11Z (number_at l 6Z)
  || some_long_name l (names_at l) (all_names_there l) || long_list l (lists_at l + 2Z) (how_many_lists l)

(* {1 Range} *)

(* Column [c] is the second of a figure of the kind 3, among the [n] from place [p] on. *)
let[@def] rec divides (l : word list) (c : t) (p : t) (n : t) : bool = 1Z <= n && ((number_at l p = 3Z && number_at l (p + 5Z) = c) || divides l c (wanted_end l p) (n - 1Z))
[@@decreases if n <= 0Z then 0Z else n]
let[@def] lowest (l : word list) (c : t) : t = if divides l c (wanteds_at l) (number_at l 9Z) then 0Z else -100_000_000Z * 1_000_000Z
let[@def] rec bad_columns_ (l : word list) (c : t) (p : t) (n : t) : bool =
  1Z <= n && (some_bad l (p + 1Z) (column_end l p) (lowest l c) (100_000_000Z * 1_000_000Z) || bad_columns_ l (c + 1Z) (column_end l p) (n - 1Z))
[@@decreases if n <= 0Z then 0Z else n]
let[@def] bad_key (l : word list) (p : t) : bool = not (is_number l p) || number_at l p <= 0Z
let[@def] rec bad_list_key (l : word list) (p : t) (n : t) : bool = 1Z <= n && (bad_key l p || bad_list_key l (list_end l p) (n - 1Z))
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec bad_lines (l : word list) (p : t) (n : t) : bool =
  1Z <= n && (bad_key l p || (not (is_mark l (p + 1Z)) && bad_argument l (p + 1Z) (-100_000_000Z * 1_000_000Z) (100_000_000Z * 1_000_000Z)) || bad_lines l (p + 2Z) (n - 1Z))
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec bad_layers (l : word list) (p : t) (n : t) : bool = 1Z <= n && ((number_at l p <> 0Z && bad_lines l (p + 2Z) (number_at l (p + 1Z))) || bad_layers l (layer_end l p) (n - 1Z))
[@@decreases if n <= 0Z then 0Z else n]
let[@def] engine_range (l : word list) : bool =
  bad_columns_ l 1Z 11Z (number_at l 6Z) || some_bad_name l (names_at l) (all_names_there l) || bad_list_key l (lists_at l + 2Z) (how_many_lists l) || bad_layers l (layers_at l) (number_at l 8Z)
