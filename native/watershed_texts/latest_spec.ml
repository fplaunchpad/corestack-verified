(* Section 11 of the rule: the latest year with figures. Definition.

   A question is [11 w filled years W F Y S], the cells, and S sums, each with how many columns it has and then their numbers. The cells of column 1 come
   first, in a column those of year 1, and in a year those of watershed 1 to W. *)
open Bigint
open Word_spec
open Cell_spec

(* {1 The figures of one column in one year} *)

let[@def] rec cell_in (l : cell list) (i : t) : cell = match l with [] -> missing 5Z | c :: rest -> if i <= 1Z then c else cell_in rest (i - 1Z)
(* [filled] is 0 for nonzero and 1 for known. *)
let[@def] rec some_filled (filled : t) (l : cell list) : bool = match l with [] -> false | c :: rest -> (c.why = 0Z && (filled = 1Z || num c <> 0Z)) || some_filled filled rest
let[@def] rec no_layer (l : cell list) : bool = match l with [] -> true | c :: rest -> c.why = 1Z && no_layer rest

(* Whether some watershed fills it, the cell of the watershed that is asked for, and whether the layer is absent for all. *)
type table = { full : bool; own : cell; absent : bool }
let[@def] rec tables (w : t) (filled : t) (all : t) (n : t) (l : cell list) : table list =
  if n <= 0Z then []
  else let one = first_cells all l in { full = some_filled filled one; own = cell_in one w; absent = no_layer one } :: tables w filled all (n - 1Z) (cells_behind all l)
[@@decreases if n <= 0Z then 0Z else n]
(* That of column [f] and year [y] stands at place (f - 1) Y + y. *)
let[@def] rec table_in (l : table list) (i : t) : table =
  match l with [] -> { full = false; own = missing 5Z; absent = true } | x :: rest -> if i <= 1Z then x else table_in rest (i - 1Z)
let[@def] at_year (l : table list) (last : t) (f : t) (y : t) : table = table_in l ((f - 1Z) * last + y)

(* {1 The year of a column}  0 when there is none. *)

let[@def] rec own_year (l : table list) (last : t) (f : t) (y : t) : t = if y <= 0Z then 0Z else if (at_year l last f y).full then y else own_year l last f (y - 1Z)
[@@decreases if y <= 0Z then 0Z else y]
let[@def] rec all_full (l : table list) (last : t) (y : t) (f : t) : bool = f <= 0Z || ((at_year l last f y).full && all_full l last y (f - 1Z))
[@@decreases if f <= 0Z then 0Z else f]
let[@def] rec common_year (l : table list) (last : t) (columns : t) (y : t) : t = if y <= 0Z then 0Z else if all_full l last y columns then y else common_year l last columns (y - 1Z)
[@@decreases if y <= 0Z then 0Z else y]
let[@def] rec never_there (l : table list) (last : t) (f : t) (y : t) : bool = y <= 0Z || ((at_year l last f y).absent && never_there l last f (y - 1Z))
[@@decreases if y <= 0Z then 0Z else y]

let[@def] column_figure (l : table list) (last : t) (f : t) (y : t) : cell = if y = 0Z then missing (if never_there l last f last then 1Z else 5Z) else (at_year l last f y).own
(* The year and the figure of the columns from [f] on. [shared] is the common year, and -1 when each column has its own. *)
type answer = { year : t; figure_ : cell }
let[@def] rec column_answers (l : table list) (last : t) (columns : t) (shared : t) (f : t) : answer list =
  if columns < f then [] else let year = if shared < 0Z then own_year l last f last else shared in { year; figure_ = column_figure l last f year } :: column_answers l last columns shared (f + 1Z)
[@@decreases if columns < f then 0Z else columns - f + 1Z]
let[@def] rec put_columns (l : answer list) (rest : t option list) : t option list = match l with [] -> rest | x :: more -> Some x.year :: put x.figure_ (put_columns more rest)
let[@def] rec answer_in (l : answer list) (f : t) : cell = match l with [] -> missing 5Z | x :: rest -> if f <= 1Z then x.figure_ else answer_in rest (f - 1Z)
let[@def] rec picked (l : answer list) (columns : word list) : cell list = match columns with [] -> [] | f :: rest -> answer_in l (number f) :: picked l rest
let[@def] rec put_sums (l : answer list) (sums : word list list) : t option list =
  match sums with [] -> [] | columns :: rest -> let figures = picked l columns in put (figure figures true (sum figures)) (put_sums l rest)

(* {1 A question} *)

let[@def] rec words_behind (n : t) (l : word list) : word list = if n <= 0Z then l else match l with [] -> [] | _ :: rest -> words_behind (n - 1Z) rest
(* The first [n] words, and the words behind them. *)
type split = Split of word list * word list | Short
let[@def] rec split (n : t) (l : word list) : split =
  if n <= 0Z then Split ([], l) else match l with [] -> Short | w :: rest -> (match split (n - 1Z) rest with Split (a, b) -> Split (w :: a, b) | Short -> Short)
[@@decreases if n < 0Z then 0Z else n]
type sums_read = Sums of word list list | No_sums
let[@def] rec sums_of (n : t) (l : word list) : sums_read =
  if n <= 0Z then (match l with [] -> Sums [] | _ :: _ -> No_sums)
  else match l with
    | Word (Some k) :: rest when 0Z <= k -> (match split k rest with Short -> No_sums | Split (a, b) -> (match sums_of (n - 1Z) b with Sums more -> Sums (a :: more) | No_sums -> No_sums))
    | _ -> No_sums
[@@decreases if n < 0Z then 0Z else n]

let[@def] rec has (f : t) (l : word list) : bool = match l with [] -> false | w :: rest -> number w = f || has f rest
(* Each is the number of a column, and none stands there twice. *)
let[@def] rec are_columns (columns : t) (l : word list) : bool = match l with [] -> true | w :: rest -> is_from_to 1Z w columns && not (has (number w) rest) && are_columns columns rest
let[@def] rec all_columns (columns : t) (l : word list list) : bool = match l with [] -> true | s :: rest -> are_columns columns s && all_columns columns rest
let[@def] rec none_empty (l : word list list) : bool = match l with [] -> true | s :: rest -> (match s with [] -> false | _ :: _ -> true) && none_empty rest

let[@def] latest_figures (w : t) (filled : t) (years : t) (all : t) (columns : t) (last : t) (cells : cell list) (sums : word list list) : t option list =
  let l = tables w filled all (columns * last) cells in
  let answers = column_answers l last columns (if years = 0Z then -1Z else common_year l last columns last) 1Z in put_columns answers (put_sums answers sums)

let[@def] latest_reply (l : word list) : t option list =
  match l with
  | _ :: w :: filled :: years :: Word (Some all) :: Word (Some columns) :: Word (Some last) :: Word (Some n) :: rest ->
    let cells = columns * last * all in
    if not (0Z <= all && 0Z <= columns && 0Z <= last && 0Z <= n && 2Z * cells <= words rest) then refuse 2Z
    else
      (match sums_of n (words_behind (2Z * cells) rest) with
       | No_sums -> refuse 2Z
       | Sums sums ->
         if not (is_from_to 1Z w all && is_from_to 0Z filled 1Z && is_from_to 0Z years 1Z && all_columns columns sums) then refuse 11Z
         else if 100_000Z < all || columns < 1Z || 20Z < columns || last < 1Z || 100Z < last || 20Z < n || not (none_empty sums) then refuse 12Z
         else
           let figures = first_cells cells (cells_of rest) in
           if not (are_cells (-100_000_000_000_000Z) 100_000_000_000_000Z figures) then refuse 13Z
           else Some 0Z :: latest_figures (number w) (number filled) (number years) all columns last figures sums)
  | _ -> refuse 2Z
