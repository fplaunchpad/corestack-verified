(* Section 12 a second time: a table of patterns with conditions. Places: 1 unknown, 2 W, 3 F, 4 P, then from 5 on the kinds of the F figures, then the patterns,
   and then the watersheds. A pattern is two words, counted and its number of conditions, and then the conditions of four words each: the number of a figure, a
   sign, and the two parts of the limit. A value is three words: the two parts of a fraction, or the mark twice, and the reason. *)
open Bigint
open Word_spec
open Plain

(* {1 Where things stand} *)

(* The place behind the pattern at place [p], and behind [n] patterns. *)
let[@def] pattern_end (l : word list) (p : t) : t = p + 2Z + 4Z * number_at l (p + 1Z)
let[@def] rec table_end (l : word list) (p : t) (n : t) : t = if n <= 0Z then p else table_end l (pattern_end l p) (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]
let[@def] table_at (l : word list) : t = 5Z + number_at l 3Z
let[@def] watersheds_at (l : word list) : t = table_end l (table_at l) (number_at l 4Z)
(* Figure [f] is a single cell, or else a list. *)
let[@def] is_single (l : word list) (f : t) : bool = number_at l (4Z + f) = 0Z
(* The place behind what a watershed has for figure [f], which starts at place [p]. *)
let[@def] entry_end (l : word list) (f : t) (p : t) : t = if is_single l f then p + 3Z else if number_at l p = 0Z then p + 2Z else p + 2Z + 3Z * number_at l (p + 1Z)
(* The place of figure [g], when figure [f] stands at place [p]. *)
let[@def] rec figure_at (l : word list) (f : t) (p : t) (g : t) : t = if g <= f then p else figure_at l (f + 1Z) (entry_end l f p) g
[@@decreases if g <= f then 0Z else g - f]
let[@def] watershed_end (l : word list) (w : t) : t = figure_at l 1Z w (number_at l 3Z + 1Z)

(* {1 A question} *)

let[@def] rec kinds_fit (l : word list) (p : t) (stop : t) : bool = stop <= p || (is_number l p && (number_at l p = 0Z || number_at l p = 1Z) && kinds_fit l (p + 1Z) stop)
[@@decreases if p < stop then stop - p else 0Z]
let[@def] rec table_fits (l : word list) (p : t) (n : t) : bool =
  n <= 0Z || (is_number l (p + 1Z) && 0Z <= number_at l (p + 1Z) && pattern_end l p <= amount l && table_fits l (pattern_end l p) (n - 1Z))
[@@decreases if n <= 0Z then 0Z else n]
let[@def] entry_fits (l : word list) (f : t) (p : t) : bool =
  entry_end l f p <= amount l && (is_single l f || (is_number l p && p + 2Z <= amount l && (number_at l p = 0Z || (number_at l p = 1Z && is_number l (p + 1Z) && 0Z <= number_at l (p + 1Z)))))
let[@def] rec entries_fit (l : word list) (f : t) (p : t) : bool = number_at l 3Z < f || (entry_fits l f p && entries_fit l (f + 1Z) (entry_end l f p))
[@@decreases if number_at l 3Z < f then 0Z else number_at l 3Z - f + 1Z]
let[@def] rec watersheds_fit (l : word list) (w : t) (n : t) : bool = if n <= 0Z then w = amount l else entries_fit l 1Z w && watersheds_fit l (watershed_end l w) (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]
let[@def] pattern_question (l : word list) : bool =
  5Z <= amount l && is_number l 2Z && is_number l 3Z && is_number l 4Z && 0Z <= number_at l 2Z && 0Z <= number_at l 3Z && 0Z <= number_at l 4Z
  && kinds_fit l 5Z (table_at l) && table_fits l (table_at l) (number_at l 4Z) && watersheds_fit l (watersheds_at l) (number_at l 2Z)

(* {1 Refusals} *)

let[@def] rec hundred_to (n : t) : t = if n <= 0Z then 1Z else hundred_to (n - 1Z) * 100Z
[@@decreases if n <= 0Z then 0Z else n]
(* 10^300. *)
let[@def] greatest (u : unit) : t = hundred_to 150Z
let[@def] bad_fraction (l : word list) (p : t) : bool = bad_argument l p (0Z - greatest ()) (greatest ()) || bad_argument l (p + 1Z) 1Z (greatest ())
let[@def] rec bad_conditions (l : word list) (c : t) (stop : t) : bool =
  c < stop && (bad_argument l c 1Z (number_at l 3Z) || bad_argument l (c + 1Z) 1Z 6Z || bad_fraction l (c + 2Z) || bad_conditions l (c + 4Z) stop)
[@@decreases if c < stop then stop - c else 0Z]
let[@def] rec bad_table (l : word list) (p : t) (n : t) : bool = 1Z <= n && (bad_argument l p 0Z 1Z || bad_conditions l (p + 2Z) (pattern_end l p) || bad_table l (pattern_end l p) (n - 1Z))
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec bad_lengths (l : word list) (p : t) (n : t) : bool = 1Z <= n && (outside 1Z (number_at l (p + 1Z)) 20Z || bad_lengths l (pattern_end l p) (n - 1Z))
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec long_lists (l : word list) (f : t) (p : t) : bool =
  f <= number_at l 3Z && ((not (is_single l f) && number_at l p <> 0Z && 10_001Z <= number_at l (p + 1Z)) || long_lists l (f + 1Z) (entry_end l f p))
[@@decreases if number_at l 3Z < f then 0Z else number_at l 3Z - f + 1Z]
let[@def] rec some_long_list (l : word list) (w : t) (n : t) : bool = 1Z <= n && (long_lists l 1Z w || some_long_list l (watershed_end l w) (n - 1Z))
[@@decreases if n <= 0Z then 0Z else n]
(* A value that may not stand at place [p]. *)
let[@def] bad_value (l : word list) (p : t) : bool = bad_argument l (p + 2Z) 0Z 5Z || (if is_mark l p && is_mark l (p + 1Z) then number_at l (p + 2Z) = 0Z else number_at l (p + 2Z) <> 0Z || bad_fraction l p)
let[@def] rec bad_values (l : word list) (p : t) (stop : t) : bool = p < stop && (bad_value l p || bad_values l (p + 3Z) stop)
[@@decreases if p < stop then stop - p else 0Z]
let[@def] bad_entry (l : word list) (f : t) (p : t) : bool = if is_single l f then bad_value l p else if number_at l p = 0Z then bad_argument l (p + 1Z) 1Z 5Z else bad_values l (p + 2Z) (entry_end l f p)
let[@def] rec bad_entries (l : word list) (f : t) (p : t) : bool = f <= number_at l 3Z && (bad_entry l f p || bad_entries l (f + 1Z) (entry_end l f p))
[@@decreases if number_at l 3Z < f then 0Z else number_at l 3Z - f + 1Z]
let[@def] rec bad_watersheds (l : word list) (w : t) (n : t) : bool = 1Z <= n && (bad_entries l 1Z w || bad_watersheds l (watershed_end l w) (n - 1Z))
[@@decreases if n <= 0Z then 0Z else n]

let[@def] pattern_argument (l : word list) : bool = bad_argument l 1Z 0Z 1Z || bad_table l (table_at l) (number_at l 4Z)
let[@def] pattern_size (l : word list) : bool =
  100_001Z <= number_at l 2Z || outside 1Z (number_at l 3Z) 1_000Z || 101Z <= number_at l 4Z || bad_lengths l (table_at l) (number_at l 4Z) || some_long_list l (watersheds_at l) (number_at l 2Z)
let[@def] pattern_range (l : word list) : bool = bad_watersheds l (watersheds_at l) (number_at l 2Z)

(* {1 A condition}  It stands at place [c], and the watershed at place [w]. *)

(* The value at place [v] is known and meets the condition: u / d is compared with p / q as u q with p d. *)
let[@def] meets (l : word list) (c : t) (v : t) : bool =
  number_at l (v + 2Z) = 0Z && satisfies (number_at l (c + 1Z)) (number_at l v * number_at l (c + 3Z)) (number_at l (c + 2Z) * number_at l (v + 1Z))
let[@def] rec some_meets (l : word list) (c : t) (v : t) (stop : t) : bool = v < stop && (meets l c v || some_meets l c (v + 3Z) stop)
[@@decreases if v < stop then stop - v else 0Z]
let[@def] rec first_mark (l : word list) (v : t) (stop : t) : t = if stop <= v then 0Z else or_else (number_at l (v + 2Z)) (first_mark l (v + 3Z) stop)
[@@decreases if v < stop then stop - v else 0Z]
let[@def] looks_at (l : word list) (w : t) (c : t) : t = figure_at l 1Z w (number_at l c)
let[@def] is_met (l : word list) (w : t) (c : t) : bool =
  let p = looks_at l w c in if is_single l (number_at l c) then meets l c p else number_at l p = 1Z && some_meets l c (p + 2Z) (entry_end l (number_at l c) p)
(* Why the condition is unknown, 0 when it holds or fails. *)
let[@def] open_reason (l : word list) (w : t) (c : t) : t =
  let p = looks_at l w c in
  if is_met l w c || number_at l 1Z = 1Z then 0Z
  else if is_single l (number_at l c) then number_at l (p + 2Z) else if number_at l p = 0Z then number_at l (p + 1Z) else first_mark l (p + 2Z) (entry_end l (number_at l c) p)

(* {1 A pattern}  Its conditions stand from place [c] up to [stop]. *)

let[@def] rec met_count (l : word list) (w : t) (c : t) (stop : t) : t = if stop <= c then 0Z else met_count l w (c + 4Z) stop + flag (is_met l w c)
[@@decreases if c < stop then stop - c else 0Z]
let[@def] rec one_is_wrong (l : word list) (w : t) (c : t) (stop : t) : bool = c < stop && ((not (is_met l w c) && open_reason l w c = 0Z) || one_is_wrong l w (c + 4Z) stop)
[@@decreases if c < stop then stop - c else 0Z]
let[@def] rec first_open (l : word list) (w : t) (c : t) (stop : t) : t = if stop <= c then 0Z else or_else (open_reason l w c) (first_open l w (c + 4Z) stop)
[@@decreases if c < stop then stop - c else 0Z]
let[@def] is_wrong (l : word list) (w : t) (p : t) : bool = one_is_wrong l w (p + 2Z) (pattern_end l p)
let[@def] pattern_reason (l : word list) (w : t) (p : t) : t = if is_wrong l w p then 0Z else first_open l w (p + 2Z) (pattern_end l p)

(* {1 The answer}  Of the [n] patterns from place [p] on, those with counted = 1 that hold, and those that are unknown. *)

let[@def] rec holding (l : word list) (w : t) (p : t) (n : t) : t =
  if n <= 0Z then 0Z else flag (number_at l p = 1Z && not (is_wrong l w p) && pattern_reason l w p = 0Z) + holding l w (pattern_end l p) (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec left_open (l : word list) (w : t) (p : t) (n : t) : t = if n <= 0Z then 0Z else flag (number_at l p = 1Z && pattern_reason l w p <> 0Z) + left_open l w (pattern_end l p) (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec patterns_say (l : word list) (a : t option list) (w : t) (p : t) (n : t) (o : t) : bool =
  n <= 0Z || (is_figure a o (pattern_reason l w p) (flag (not (is_wrong l w p))) && gives a (o + 2Z) (met_count l w (p + 2Z) (pattern_end l p)) && patterns_say l a w (pattern_end l p) (n - 1Z) (o + 3Z))
[@@decreases if n <= 0Z then 0Z else n]
let[@def] watershed_says (l : word list) (a : t option list) (w : t) (o : t) : bool =
  let p = table_at l in let n = number_at l 4Z in patterns_say l a w p n o && gives a (o + 3Z * n) (holding l w p n) && gives a (o + 3Z * n + 1Z) (left_open l w p n)
let[@def] rec watersheds_say (l : word list) (a : t option list) (w : t) (n : t) (o : t) : bool =
  n <= 0Z || (watershed_says l a w o && watersheds_say l a (watershed_end l w) (n - 1Z) (o + 3Z * number_at l 4Z + 2Z))
[@@decreases if n <= 0Z then 0Z else n]
let[@def] pattern_says (l : word list) (a : t option list) : bool = size a = 1Z + number_at l 2Z * (3Z * number_at l 4Z + 2Z) && watersheds_say l a (watersheds_at l) (number_at l 2Z) 1Z

(* {1 The published table}  The limits of areas are in hectares, and a hectare has 10^8 square centimetres. *)

let[@def] hectare (u : unit) : t = 100Z * 1_000_000Z
let[@def] condition_words (figure : t) (op : t) (up : t) (down : t) (rest : word list) : word list = Word (Some figure) :: Word (Some op) :: Word (Some up) :: Word (Some down) :: rest
let[@def] pattern_words (counted : t) (conditions : t) (rest : word list) : word list = Word (Some counted) :: Word (Some conditions) :: rest
(* The kinds of figure [f] to 13. Only the shares of castes and of tribes, 11 and 12, are lists. *)
let[@def] rec kind_words (f : t) (rest : word list) : word list = if 13Z < f then rest else Word (Some (if f = 11Z || f = 12Z then 1Z else 0Z)) :: kind_words (f + 1Z) rest
[@@decreases if 13Z < f then 0Z else 14Z - f]
let[@def] published_words (rest : word list) : word list =
  let few_works = pattern_words 0Z 1Z (condition_words 13Z 4Z 100Z 1Z rest) in
  let castes_and_tribes = pattern_words 0Z 2Z (condition_words 11Z 3Z 17Z 1Z (condition_words 12Z 3Z 33Z 1Z few_works)) in
  let mining = pattern_words 1Z 1Z (condition_words 10Z 5Z 1Z 1Z castes_and_tribes) in
  let forest_loss = pattern_words 1Z 1Z (condition_words 9Z 3Z (50Z * hectare ()) 1Z mining) in
  let low_yield = pattern_words 1Z 2Z (condition_words 7Z 3Z (30Z * hectare ()) 1Z (condition_words 8Z 3Z (30Z * hectare ()) 1Z forest_loss)) in
  let irrigation_risk = pattern_words 1Z 2Z (condition_words 5Z 4Z 30Z 100Z (condition_words 6Z 1Z (-1Z) 1Z low_yield)) in
  let drought = pattern_words 1Z 2Z (condition_words 3Z 5Z 2Z 1Z (condition_words 4Z 5Z 2Z 1Z irrigation_risk)) in
  let groundwater_stress = pattern_words 1Z 2Z (condition_words 1Z 2Z 0Z 1Z (condition_words 2Z 1Z (-1Z) 1Z drought)) in
  Word (Some 13Z) :: Word (Some 8Z) :: kind_words 1Z groundwater_stress
(* What a line asks: one that starts with 120, unknown and W has the published table put behind these. *)
let[@def] in_full (l : word list) : word list =
  match l with kind :: unknown :: watersheds :: rest -> (match kind with Word (Some k) when k = 120Z -> Word (Some 12Z) :: unknown :: watersheds :: published_words rest | _ -> l) | _ -> l
