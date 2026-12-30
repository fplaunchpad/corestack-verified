(* Section 5 of the rule, step 1: the figures of a watershed from its rows, its names and its villages. Definition.

   The totals, means, shares and trends are those of rows_spec.ml, the codes of names those of names_spec.ml, and a figure goes to the conditions of
   pattern_spec.ml as the exact fraction that it is. *)
open Bigint
open Word_spec
open Cell_spec
open Rows_spec
open Grid_spec
open Marked_spec
open Layers_spec

(* A figure by the words of the line. [kind] is 1 mean, 2 trend, 3 part, 4 total, 5 years, 6 there, 7 name and 8 village. [extra] is the limit of 5 and the table
   of 7, and 0 for the others. *)
type wanted = { kind : word; gaps : word; extra : word; columns : word list }
(* What a watershed has: a row in each column, a name in each column of names, and its villages. *)
type own = { rows : cell list list; names : Names_spec.name list; villages : listed }

let[@def] rec row_at (l : cell list list) (i : t) : cell list = match l with [] -> [] | x :: rest -> if i <= 1Z then x else row_at rest (i - 1Z)
let[@def] rec name_at (l : Names_spec.name list) (i : t) : Names_spec.name = match l with [] -> Names_spec.Unnamed (Word (Some 5Z)) | x :: rest -> if i <= 1Z then x else name_at rest (i - 1Z)
let[@def] rec values_at (l : values list) (i : t) : values = match l with [] -> No_layer | x :: rest -> if i <= 1Z then x else values_at rest (i - 1Z)
let[@def] rec rows_at (l : cell list list) (columns : word list) : cell list list = match columns with [] -> [] | i :: rest -> row_at l (number i) :: rows_at l rest
let[@def] first_of (l : word list) : t = match l with [] -> 0Z | i :: _ -> number i
let[@def] second_of (l : word list) : t = match l with _ :: i :: _ -> number i | _ -> 0Z

(* All cells, column by column. *)
let[@def] rec before (a : cell list) (b : cell list) : cell list = match a with [] -> b | c :: rest -> c :: before rest b
let[@def] rec joined (l : cell list list) : cell list = match l with [] -> [] | row :: rest -> before row (joined rest)
(* The first year of some rows, and the years behind it. *)
let[@def] rec one_year (l : cell list list) : cell list = match l with [] -> [] | row :: rest -> (match row with [] -> one_year rest | c :: _ -> c :: one_year rest)
let[@def] rec later_years (l : cell list list) : cell list list = match l with [] -> [] | row :: rest -> (match row with [] -> [] | _ :: more -> more) :: later_years rest
(* For each of [n] years the test whether the sum of its cells is at least [limit]. The sum is strict. *)
let[@def] rec year_tests (limit : t) (n : t) (l : cell list list) : cell list =
  if n <= 0Z then [] else let s = as_cell (total_of 0Z (single (one_year l))) in over s.why (one_if (limit <= num s)) :: year_tests limit (n - 1Z) (later_years l)
[@@decreases if n <= 0Z then 0Z else n]
let[@def] is_there (c : cell) : cell = if c.why = 0Z || c.why = 3Z || c.why = 4Z then known 1Z else if c.why = 2Z then known 0Z else missing c.why
let[@def] rec amounts_of (values : values) (villages : t list) : Pattern_spec.value list = match villages with [] -> [] | v :: rest -> as_value (exactly (amount_of values v)) :: amounts_of values rest

(* With [unrated] = 1 the code 4 of the classes of extraction, not assessed, is a blank. *)
let[@def] rated (unrated : t) (table : t) (c : cell) : cell = if unrated = 1Z && table = 1Z && c.why = 0Z && num c = 4Z then missing 4Z else c

type given = { unrated : t; crit : t; values : values list }
(* A figure of the kinds 1 to 7, each of one number. *)
let[@def] single_figure (q : given) (own : own) (f : wanted) : exact =
  let kind = number f.kind in let gaps = number f.gaps in let i = first_of f.columns in let row = row_at own.rows i in
  if kind = 1Z then mean_of gaps (single row)
  else if kind = 2Z then trend_of 1Z gaps q.crit (single row)
  else if kind = 3Z then ratios_of gaps (beside row (row_at own.rows (second_of f.columns)))
  else if kind = 4Z then total_of gaps (single (joined (rows_at own.rows f.columns)))
  else if kind = 5Z then total_of gaps (single (year_tests (number f.extra) (count row) (rows_at own.rows f.columns)))
  else if kind = 6Z then exactly (match row with [] -> missing 5Z | c :: _ -> is_there c)
  else exactly (rated q.unrated (number f.extra) (Names_spec.code_of (number f.extra) (name_at own.names i)))
let[@def] village_figure (values : values) (villages : listed) : Pattern_spec.entry =
  match villages with Unlisted r -> Pattern_spec.Absent r | Listed l -> Pattern_spec.Any (amounts_of values (different [] l))
let[@def] figure_of (q : given) (own : own) (f : wanted) : Pattern_spec.entry =
  if number f.kind = 8Z then village_figure (values_at q.values (first_of f.columns)) own.villages else Pattern_spec.One (as_value (single_figure q own f))
let[@def] rec figures_of (q : given) (own : own) (l : wanted list) : Pattern_spec.entry list = match l with [] -> [] | f :: rest -> figure_of q own f :: figures_of q own rest
