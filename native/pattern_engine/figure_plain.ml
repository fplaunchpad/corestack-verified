(* The words of the laws in figure_laws.ml, for a reader: when a condition holds, how many do, and what a year, a village, a condition or a watershed adds. They are
   comparisons and sums over lists of any length, and use neither the functions of the definition nor the words of the second statement. *)
open Bigint
open Word_spec
open Cell_spec
open Pattern_spec
open Layers_spec
open Reduce_spec
open Engine_spec

(* {1 Lists}  [back] behind [front], so [behind front (x :: back)] has [x] put in at some place, and any place is one of these. *)

let[@def] rec behind (front : ('a : immutable_data) list) (back : ('a : immutable_data) list) : 'a list = match front with [] -> back | x :: more -> x :: behind more back
let[@def] rec many (l : ('a : immutable_data) list) : t = match l with [] -> 0Z | _ :: more -> 1Z + many more
let[@def] if_so (b : bool) : t = if b then 1Z else 0Z

(* {1 A condition}  The signs are 1 =, 2 not =, 3 >, 4 <, 5 >=, and 6 <=. *)

let[@def] compared (op : t) (a : t) (b : t) : bool = (op = 1Z && a = b) || (op = 2Z && (a < b || b < a)) || (op = 3Z && b < a) || (op = 4Z && a < b) || (op = 5Z && not (a < b)) || (op = 6Z && not (b < a))
(* A value a / b and the limit u / d, with b and d above 0. *)
let[@def] value_meets (c : condition) (x : value) : bool = match x.f with None -> false | Some f -> compared (number c.op) (f.up * number c.down_) (number c.up_ * f.down)
let[@def] rec one_meets (c : condition) (l : value list) : bool = match l with [] -> false | x :: more -> value_meets c x || one_meets c more
let[@def] no_value (x : value) : bool = match x.f with None -> true | Some _ -> false
let[@def] rec one_silent (l : value list) : bool = match l with [] -> false | x :: more -> no_value x || one_silent more
let[@def] rec entry_number (l : entry list) (i : t) : entry = match l with [] -> Absent 5Z | x :: more -> if i <= 1Z then x else entry_number more (i - 1Z)
let[@def] meets (x : entry list) (c : condition) : bool = match entry_number x (number c.figure_) with One v -> value_meets c v | Any l -> one_meets c l | Absent _ -> false
(* It does not hold, and a value that is not known could make it hold. *)
let[@def] is_open (x : entry list) (c : condition) : bool = not (meets x c) && (match entry_number x (number c.figure_) with One v -> no_value v | Any l -> one_silent l | Absent _ -> true)
let[@def] rec reason_among (l : value list) : t = match l with [] -> 0Z | x :: more -> if no_value x then x.r else reason_among more
let[@def] open_reason (x : entry list) (c : condition) : t = match entry_number x (number c.figure_) with One v -> v.r | Any l -> reason_among l | Absent r -> r
(* A value has a reason exactly when it has no number. *)
let[@def] is_whole (x : value) : bool = if no_value x then x.r <> 0Z else x.r = 0Z
let[@def] rec are_whole (l : value list) : bool = match l with [] -> true | x :: more -> is_whole x && are_whole more
let[@def] rec whole_entries (l : entry list) : bool = match l with [] -> true | x :: more -> (match x with One v -> is_whole v | Any l -> are_whole l | Absent r -> r <> 0Z) && whole_entries more

(* {1 A pattern} *)

let[@def] rec met (x : entry list) (l : condition list) : t = match l with [] -> 0Z | c :: more -> if_so (meets x c) + met x more
let[@def] rec left_open (x : entry list) (l : condition list) : t = match l with [] -> 0Z | c :: more -> if_so (is_open x c) + left_open x more
let[@def] rec first_open (x : entry list) (l : condition list) : t = match l with [] -> 0Z | c :: more -> if is_open x c then open_reason x c else first_open x more
let[@def] it_holds (x : entry list) (l : condition list) : bool = met x l = many l
(* None fails, and one at least is undecided. *)
let[@def] it_is_open (unknown : t) (x : entry list) (l : condition list) : bool = unknown = 0Z && met x l < many l && met x l + left_open x l = many l
let[@def] rec counted_that_hold (x : entry list) (l : pattern list) : t = match l with [] -> 0Z | p :: more -> if_so (number p.counted = 1Z && it_holds x p.conditions) + counted_that_hold x more
let[@def] rec counted_open (unknown : t) (x : entry list) (l : pattern list) : t = match l with [] -> 0Z | p :: more -> if_so (number p.counted = 1Z && it_is_open unknown x p.conditions) + counted_open unknown x more
let[@def] rec counted_that_fail (unknown : t) (x : entry list) (l : pattern list) : t =
  match l with [] -> 0Z | p :: more -> if_so (number p.counted = 1Z && not (it_holds x p.conditions) && not (it_is_open unknown x p.conditions)) + counted_that_fail unknown x more
let[@def] rec counted_ (l : pattern list) : t = match l with [] -> 0Z | p :: more -> if_so (number p.counted = 1Z) + counted_ more
(* What is said of the patterns of a watershed: 1, 0 or missing with the reason of the first undecided condition, and how many conditions hold. *)
let[@def] rec said (unknown : t) (x : entry list) (l : pattern list) (rest : t option list) : t option list =
  match l with
  | [] -> rest
  | p :: more ->
    let c = p.conditions in
    (if it_holds x c then Some 1Z else if it_is_open unknown x c then None else Some 0Z) :: Some (if it_is_open unknown x c then first_open x c else 0Z) :: Some (met x c) :: said unknown x more rest

(* {1 The tehsil} *)

let[@def] rec holding (c : condition list) (l : entry list list) : t = match l with [] -> 0Z | x :: more -> if_so (it_holds x c) + holding c more
let[@def] rec opening (unknown : t) (c : condition list) (l : entry list list) : t = match l with [] -> 0Z | x :: more -> if_so (it_is_open unknown x c) + opening unknown c more
let[@def] rec somewhere (c : condition list) (l : entry list list) : bool = match l with [] -> false | x :: more -> it_holds x c || somewhere c more
let[@def] rec said_of_all (unknown : t) (table : pattern list) (l : entry list list) : t option list =
  match table with [] -> [] | p :: more -> let c = p.conditions in Some (holding c l) :: Some (opening unknown c l) :: Some (if_so (somewhere c l)) :: said_of_all unknown more l
let[@def] rec all_whole (l : entry list list) : bool = match l with [] -> true | x :: more -> whole_entries x && all_whole more
(* What a watershed has: row [i] of each column and name [i] of each column of names, counted from 0. *)
let[@def] rec row_number (i : t) (l : cell list list) : cell list = match l with [] -> [] | r :: more -> if i <= 0Z then r else row_number (i - 1Z) more
let[@def] rec name_number (i : t) (l : Names_spec.name list) : Names_spec.name = match l with [] -> Names_spec.Unnamed (Word (Some 5Z)) | n :: more -> if i <= 0Z then n else name_number (i - 1Z) more
let[@def] rec rows_of_it (i : t) (l : column list) : cell list list = match l with [] -> [] | c :: more -> row_number i c.rows_ :: rows_of_it i more
let[@def] rec names_of_it (i : t) (l : Names_spec.name list list) : Names_spec.name list = match l with [] -> [] | c :: more -> name_number i c :: names_of_it i more
let[@def] rec watershed_number (i : t) (l : entry list list) : entry list = match l with [] -> [] | x :: more -> if i <= 0Z then x else watershed_number (i - 1Z) more

(* {1 Villages} *)

(* A line for key [k] is there, and each line for it has the amount [v]. *)
let[@def] is_for (k : t) (w : word) : bool = match w with Word (Some v) -> v = k | _ -> false
let[@def] is_the_number (v : t) (w : word) : bool = match w with Word (Some u) -> u = v | _ -> false
let[@def] rec has_line (k : t) (l : value_line list) : bool = match l with [] -> false | x :: more -> is_for k x.village || has_line k more
let[@def] rec each_line (k : t) (v : t) (l : value_line list) : bool = match l with [] -> true | x :: more -> (not (is_for k x.village) || is_the_number v x.amount) && each_line k v more
let[@def] rec no_odd (l : value_line list) : bool = match l with [] -> true | x :: more -> (match x.amount with Odd -> false | Word _ -> true) && no_odd more
(* The amount of the village that a word names meets the condition, or is not known. A word that is no number from 1 on names none. *)
let[@def] amount_meets (values : values) (c : condition) (v : t) : bool = let a = amount_of values v in a.why = 0Z && compared (number c.op) (num a * number c.down_) (number c.up_)
let[@def] village_meets (values : values) (c : condition) (w : word) : bool = match w with Word (Some v) -> 1Z <= v && amount_meets values c v | _ -> false
let[@def] village_silent (values : values) (w : word) : bool = match w with Word (Some v) -> 1Z <= v && (amount_of values v).why <> 0Z | _ -> false
let[@def] rec one_village_meets (values : values) (c : condition) (l : word list) : bool = match l with [] -> false | w :: more -> village_meets values c w || one_village_meets values c more
let[@def] rec one_village_silent (values : values) (l : word list) : bool = match l with [] -> false | w :: more -> village_silent values w || one_village_silent values more
let[@def] rec is_among (v : t) (l : word list) : bool = match l with [] -> false | w :: more -> is_for v w || is_among v more

(* {1 Years} *)

let[@def] is_known (c : cell) : bool = c.why = 0Z
let[@def] rec known_cells (l : cell list) : t = match l with [] -> 0Z | c :: more -> if_so (is_known c) + known_cells more
let[@def] rec known_sum (l : cell list) : t = match l with [] -> 0Z | c :: more -> (if is_known c then num c else 0Z) + known_sum more
(* There is a figure when one cell at least is known, and with [strict], which is 0, when all are. *)
let[@def] is_given (gaps : t) (known : t) (all : t) : bool = 1Z <= known && (gaps = 1Z || known = all)
let[@def] rec all_known_cells (l : cell list list) : t = match l with [] -> 0Z | r :: more -> known_cells r + all_known_cells more
let[@def] rec all_known_sum (l : cell list list) : t = match l with [] -> 0Z | r :: more -> known_sum r + all_known_sum more
let[@def] rec all_cells (l : cell list list) : t = match l with [] -> 0Z | r :: more -> many r + all_cells more
(* Year [j] of several columns, counted from 1: whether each cell is known, and their sum. *)
let[@def] rec cell_number (j : t) (l : cell list) : cell = match l with [] -> { v = None; why = 5Z } | c :: more -> if j <= 1Z then c else cell_number (j - 1Z) more
let[@def] rec year_known (j : t) (l : cell list list) : bool = match l with [] -> true | r :: more -> is_known (cell_number j r) && year_known j more
let[@def] rec year_amount (j : t) (l : cell list list) : t = match l with [] -> 0Z | r :: more -> num (cell_number j r) + year_amount j more
let[@def] rec known_years (l : cell list list) (n : t) : t = if n <= 0Z then 0Z else known_years l (n - 1Z) + if_so (year_known n l)
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec years_at_least (limit : t) (l : cell list list) (n : t) : t = if n <= 0Z then 0Z else years_at_least limit l (n - 1Z) + if_so (year_known n l && limit <= year_amount n l)
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec each_has (n : t) (l : cell list list) : bool = match l with [] -> true | r :: more -> many r = n && each_has n more
(* One more year behind the others: [c] has its cell for each column. *)
let[@def] rec one_year_more (l : cell list list) (c : cell list) : cell list list = match l, c with r :: more, x :: later -> behind r [ x ] :: one_year_more more later | _ -> l
let[@def] rec all_are_known (l : cell list) : bool = match l with [] -> true | c :: more -> is_known c && all_are_known more
let[@def] rec amount_together (l : cell list) : t = match l with [] -> 0Z | c :: more -> num c + amount_together more
(* The whole answer: what is said of each watershed with its intensity and how many counted patterns are unknown, and behind all of them the tehsil. *)
let[@def] rec said_of_each (unknown : t) (table : pattern list) (l : entry list list) (rest : t option list) : t option list =
  match l with [] -> rest | x :: more -> said unknown x table (Some (counted_that_hold x table) :: Some (counted_open unknown x table) :: said_of_each unknown table more rest)
let[@def] said_in_all (unknown : t) (table : pattern list) (l : entry list list) : t option list = said_of_each unknown table l (said_of_all unknown table l)

(* {1 A figure as a whole} *)

(* A figure is one number, up / down, exactly when [there] holds, and else it is missing with a reason. *)
let[@def] gives_number (x : entry) (there : bool) (up : t) (down : t) : bool =
  match x with One v -> (match v.f with None -> not there && v.r <> 0Z | Some f -> there && v.r = 0Z && f.up = up && f.down = down) | Any _ | Absent _ -> false
let[@def] rec row_in (l : cell list list) (i : t) : cell list = match l with [] -> [] | r :: more -> if i <= 1Z then r else row_in more (i - 1Z)
let[@def] rec name_in (l : Names_spec.name list) (i : t) : Names_spec.name = match l with [] -> Names_spec.Unnamed (Word (Some 5Z)) | n :: more -> if i <= 1Z then n else name_in more (i - 1Z)
let[@def] rec rows_in (l : cell list list) (columns : word list) : cell list list = match columns with [] -> [] | c :: more -> row_in l (number c) :: rows_in l more
let[@def] column_number (i : t) (l : word list) : t = match l with [] -> 0Z | a :: more -> if i = 1Z then number a else (match more with [] -> 0Z | b :: _ -> number b)
(* Years beside each other in two columns: a year is known when both cells are, and it is used when the second is above 0 too. The sum of the quotients is up / down. *)
let[@def] rec known_beside (a : cell list) (b : cell list) : t = match a, b with x :: a, y :: b -> if_so (is_known x && is_known y) + known_beside a b | _ -> 0Z
let[@def] rec many_beside (a : cell list) (b : cell list) : t = match a, b with _ :: a, _ :: b -> 1Z + many_beside a b | _ -> 0Z
let[@def] is_divided (x : cell) (y : cell) : bool = is_known x && is_known y && 0Z < num y
let[@def] rec quotients_many (a : cell list) (b : cell list) : t = match a, b with x :: a, y :: b -> if_so (is_divided x y) + quotients_many a b | _ -> 0Z
let[@def] rec quotients_down (a : cell list) (b : cell list) : t = match a, b with x :: a, y :: b -> (if is_divided x y then num y else 1Z) * quotients_down a b | _ -> 1Z
let[@def] rec quotients_up (a : cell list) (b : cell list) : t =
  match a, b with x :: a, y :: b -> if is_divided x y then num x * quotients_down a b + num y * quotients_up a b else quotients_up a b | _ -> 0Z
(* A trend is 1, 0 or -1. *)
let[@def] is_turn (x : entry) (there : bool) : bool = match x with One v -> (match v.f with None -> not there && v.r <> 0Z | Some f -> there && v.r = 0Z && f.down = 1Z && -1Z <= f.up && f.up <= 1Z) | Any _ | Absent _ -> false
(* What a figure of the kinds 1 to 7 is for the watershed that has [own]. A name is looked up as in section 16, and with [unrated] = 1 the code 4 of the classes is missing. *)
let[@def] fits (q : given) (own : own) (f : wanted) (x : entry) : bool =
  let kind = number f.kind in let gaps = number f.gaps in let row = row_in own.rows (column_number 1Z f.columns) in let rows = rows_in own.rows f.columns in
  if kind = 1Z then gives_number x (is_given gaps (known_cells row) (many row)) (known_sum row) (known_cells row)
  else if kind = 2Z then is_turn x (is_given gaps (known_cells row) (many row) && 5Z <= known_cells row)
  else if kind = 3Z then
    (let b = row_in own.rows (column_number 2Z f.columns) in
     gives_number x (is_given gaps (known_beside row b) (many_beside row b) && 1Z <= quotients_many row b) (quotients_up row b) (quotients_many row b * quotients_down row b))
  else if kind = 4Z then gives_number x (is_given gaps (all_known_cells rows) (all_cells rows)) (all_known_sum rows) 1Z
  else if kind = 5Z then gives_number x (is_given gaps (known_years rows (many row)) (many row)) (years_at_least (number f.extra) rows (many row)) 1Z
  else if kind = 6Z then (match row with [] -> false | c :: _ -> gives_number x (c.why = 0Z || c.why = 2Z || c.why = 3Z || c.why = 4Z) (if c.why = 2Z then 0Z else 1Z) 1Z)
  else
    let table = number f.extra in let c = Names_spec.code_of table (name_in own.names (column_number 1Z f.columns)) in
    gives_number x (is_known c && not (q.unrated = 1Z && table = 1Z && num c = 4Z)) (num c) 1Z
(* What has to be so for this, and is in each question that is not refused: as many cells in each column of a figure of years, and one in that of a figure of lines. *)
let[@def] is_even (own : own) (f : wanted) : bool =
  let row = row_in own.rows (column_number 1Z f.columns) in
  (number f.kind <> 5Z || ((match f.columns with [] -> false | _ :: _ -> true) && each_has (many row) (rows_in own.rows f.columns))) && (number f.kind <> 6Z || (match row with [] -> false | _ :: _ -> true))
(* The list of watershed [k] is [e] when it has a line and each of its lines has [e]. *)
let[@def] rec same_as_they_stand (a : word list) (b : word list) : bool =
  match a, b with [], [] -> true | x :: a, y :: b -> (match x, y with Word None, Word None -> true | Word (Some u), Word (Some v) -> u = v | Odd, Odd -> true | _ -> false) && same_as_they_stand a b | _ -> false
let[@def] is_list (e : word list) (b : bag) : bool = match b with Blank -> false | Full l -> same_as_they_stand e l
let[@def] rec has_list (k : t) (l : list_line list) : bool = match l with [] -> false | x :: more -> is_for k x.watershed || has_list k more
let[@def] rec each_list (k : t) (e : word list) (l : list_line list) : bool = match l with [] -> true | x :: more -> (not (is_for k x.watershed) || is_list e x.bag) && each_list k e more
let[@def] rec wanted_number (i : t) (l : wanted list) : wanted = match l with [] -> { kind = Odd; gaps = Odd; extra = Odd; columns = [] } | f :: more -> if i <= 1Z then f else wanted_number (i - 1Z) more

(* {1 What a line asks} *)

type asked = { w : t; unknown : t; unrated_ : t; crit_ : t; q : engine }
(* The line [l] asks this. *)
let[@def] is_asked (l : word list) (x : asked) : bool @ ghost = ghost_ (
  match l with
  | _ :: _ :: Word (Some w) :: Word (Some unknown) :: Word (Some unrated) :: Word (Some crit) :: Word (Some some_c) :: Word (Some some_n) :: Word (Some some_v) :: Word (Some some_f) :: Word (Some some_p) :: rest ->
    w = x.w && unknown = x.unknown && unrated = x.unrated_ && crit = x.crit_ && engine_of w { some_c; some_n; some_v; some_f; some_p } rest === Some x.q
  | _ -> false)
(* What watershed [i] has, counted from 0. *)
let[@def] own_of_it (x : asked) (i : t) : own = { rows = rows_of_it i x.q.columns_; names = names_of_it i x.q.names_; villages = list_at x.q.lists_ (1Z + i) }
let[@def] given_of (x : asked) : given = { unrated = x.unrated_; crit = x.crit_; values = x.q.values_ }
let[@def] figure_asked (x : asked) (i : t) (f : t) : entry = entry_number (watershed_number i (engine_figures x.w x.unrated_ x.crit_ x.q)) f
