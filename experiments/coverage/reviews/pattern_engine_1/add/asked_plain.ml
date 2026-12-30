(* The words of trend_laws, asked_laws, taken_laws and written_laws, for a reader: how a question is written as words, when one is refused, and when a trend is up or down. They are said once more here, and use
   of the definition only the types of what is read. *)
open Bigint
open Word_spec
open Cell_spec
open Pattern_spec
open Layers_spec
open Reduce_spec
open Engine_spec

(* {1 A question as words}  Each writes a thing in front of [rest]. *)

let[@def] rec long (l : ('a : immutable_data) list) : t = match l with [] -> 0Z | _ :: more -> 1Z + long more
let[@def] rec laid_before (a : word list) (rest : word list) : word list = match a with [] -> rest | w :: more -> w :: laid_before more rest
let[@def] rec write_cells (l : cell list) (rest : word list) : word list = match l with [] -> rest | c :: more -> Word c.v :: Word (Some c.why) :: write_cells more rest
let[@def] rec write_rows (l : cell list list) (rest : word list) : word list = match l with [] -> rest | r :: more -> write_cells r (write_rows more rest)
let[@def] rec write_columns (l : column list) (rest : word list) : word list = match l with [] -> rest | c :: more -> Word (Some c.years) :: write_rows c.rows_ (write_columns more rest)
let[@def] rec write_names (l : Names_spec.name list) (rest : word list) : word list =
  match l with
  | [] -> rest
  | n :: more -> (match n with Names_spec.Unnamed w -> Word (Some 0Z) :: w :: write_names more rest | Names_spec.Text a -> Word (Some 1Z) :: Word (Some (long a)) :: laid_before a (write_names more rest))
let[@def] rec write_named (l : Names_spec.name list list) (rest : word list) : word list = match l with [] -> rest | n :: more -> write_names n (write_named more rest)
let[@def] rec write_list_lines (l : list_line list) (rest : word list) : word list =
  match l with [] -> rest | x :: more -> x.watershed :: (match x.bag with Blank -> Word None :: write_list_lines more rest | Full a -> Word (Some (long a)) :: laid_before a (write_list_lines more rest))
let[@def] write_lists (l : lists) (rest : word list) : word list = match l with No_lists -> Word (Some 0Z) :: rest | Lists l -> Word (Some 1Z) :: Word (Some (long l)) :: write_list_lines l rest
let[@def] rec write_amounts (l : value_line list) (rest : word list) : word list = match l with [] -> rest | x :: more -> x.village :: x.amount :: write_amounts more rest
let[@def] rec write_layers (l : values list) (rest : word list) : word list =
  match l with [] -> rest | x :: more -> (match x with No_layer -> Word (Some 0Z) :: write_layers more rest | Layer l -> Word (Some 1Z) :: Word (Some (long l)) :: write_amounts l (write_layers more rest))
let[@def] rec write_wanted (l : wanted list) (rest : word list) : word list = match l with [] -> rest | f :: more -> f.kind :: f.gaps :: f.extra :: Word (Some (long f.columns)) :: laid_before f.columns (write_wanted more rest)
let[@def] rec write_conditions (l : condition list) (rest : word list) : word list = match l with [] -> rest | c :: more -> c.figure_ :: c.op :: c.up_ :: c.down_ :: write_conditions more rest
let[@def] rec write_table (l : pattern list) (rest : word list) : word list = match l with [] -> rest | p :: more -> p.counted :: Word (Some (long p.conditions)) :: write_conditions p.conditions (write_table more rest)
let[@def] write_question (q : engine) : word list = write_columns q.columns_ (write_named q.names_ (write_lists q.lists_ (write_layers q.values_ (write_wanted q.wanted_ (write_table q.table [])))))

(* {1 Trends}  [l] has the known years in their order. *)

let[@def] rec known_numbers (l : cell list) : t list = match l with [] -> [] | c :: more -> if c.why = 0Z then num c :: known_numbers more else known_numbers more
let[@def] rec above_it (v : t) (l : t list) : t = match l with [] -> 0Z | w :: more -> (if v < w then 1Z else 0Z) + above_it v more
let[@def] rec below_it (v : t) (l : t list) : t = match l with [] -> 0Z | w :: more -> (if w < v then 1Z else 0Z) + below_it v more
let[@def] rec equal_to (v : t) (l : t list) : t = match l with [] -> 0Z | w :: more -> (if w = v then 1Z else 0Z) + equal_to v more
(* How many pairs of years go up, and how many go down. *)
let[@def] rec going_up (l : t list) : t = match l with [] -> 0Z | v :: more -> above_it v more + going_up more
let[@def] rec going_down (l : t list) : t = match l with [] -> 0Z | v :: more -> below_it v more + going_down more
(* What years of the same value take from the spread. *)
let[@def] rec same_values (all : t list) (l : t list) : t = match l with [] -> 0Z | v :: more -> (equal_to v all - 1Z) * (2Z * equal_to v all + 5Z) + same_values all more
let[@def] spread_of (l : t list) : t = let k = long l in k * (k - 1Z) * (2Z * k + 5Z) - same_values l l
(* [more] pairs go one way than the other, and that is more than chance. *)
let[@def] stands_out (crit : t) (more : t) (l : t list) : bool = 1Z <= more && crit * spread_of l < 18Z * (more - 1Z) * (more - 1Z) * 100_000_000Z
let[@def] is_direction (crit : t) (l : t list) (v : t) : bool =
  let up = stands_out crit (going_up l - going_down l) l in let down = stands_out crit (going_down l - going_up l) l in (v = 1Z && up) || (v = -1Z && down) || (v = 0Z && not up && not down)

(* {1 When a question is taken}  A word that is a number from [low] to [high]. *)

let[@def] between (low : t) (w : word) (high : t) : bool = match w with Word (Some v) -> not (v < low) && not (high < v) | _ -> false
let[@def] the_number (w : word) : t = match w with Word (Some v) -> v | _ -> 0Z
let[@def] rec each_between (low : t) (l : word list) (high : t) : bool = match l with [] -> true | w :: more -> between low w high && each_between low more high
let[@def] rec has_number (v : t) (l : word list) : bool = match l with [] -> false | w :: more -> the_number w = v || has_number v more
let[@def] rec all_different (l : word list) : bool = match l with [] -> true | w :: more -> not (has_number (the_number w) more) && all_different more
let[@def] rec years_of_column (l : column list) (i : t) : t = match l with [] -> 0Z | c :: more -> if i <= 1Z then c.years else years_of_column more (i - 1Z)
let[@def] rec each_of_years (columns : column list) (years : t) (l : word list) : bool = match l with [] -> true | w :: more -> years_of_column columns (the_number w) = years && each_of_years columns years more
(* How many columns, columns of names and layers of amounts there are. *)
type stock = { of_columns : t; of_names : t; of_layers : t }
let[@def] figure_is_right (columns : column list) (n : stock) (f : wanted) : bool =
  let kind = the_number f.kind in let many = long f.columns in let years = (match f.columns with [] -> 0Z | w :: _ -> years_of_column columns (the_number w)) in
  between 1Z f.kind 8Z && between 0Z f.gaps 1Z
  && (if kind = 5Z then between (-10_000_000_000_000_000Z) f.extra 10_000_000_000_000_000Z else if kind = 7Z then between 0Z f.extra 1Z else between 0Z f.extra 0Z)
  && (if kind = 3Z then many = 2Z else if kind = 4Z || kind = 5Z then 1Z <= many && many <= 20Z else many = 1Z)
  && each_between 1Z f.columns (if kind = 7Z then n.of_names else if kind = 8Z then n.of_layers else n.of_columns)
  && (kind = 3Z || all_different f.columns) && ((kind <> 3Z && kind <> 5Z) || each_of_years columns years f.columns) && (kind <> 6Z || years <= 1Z)
let[@def] rec figures_are_right (columns : column list) (n : stock) (l : wanted list) : bool = match l with [] -> true | f :: more -> figure_is_right columns n f && figures_are_right columns n more
(* 10 with [n] zeros. *)
let[@def] rec with_zeros (n : t) : t = if n <= 0Z then 1Z else 10Z * with_zeros (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec conditions_are_right (top : t) (figures : t) (l : condition list) : bool =
  match l with [] -> true | c :: more -> between 1Z c.figure_ figures && between 1Z c.op 6Z && between (0Z - top) c.up_ top && between 1Z c.down_ top && conditions_are_right top figures more
let[@def] rec table_is_right (top : t) (figures : t) (l : pattern list) : bool = match l with [] -> true | p :: more -> between 0Z p.counted 1Z && conditions_are_right top figures p.conditions && table_is_right top figures more
let[@def] rec table_has_size (l : pattern list) : bool = match l with [] -> true | p :: more -> 1Z <= long p.conditions && long p.conditions <= 20Z && table_has_size more
let[@def] rec years_have_size (l : column list) : bool = match l with [] -> true | c :: more -> 1Z <= c.years && c.years <= 1_000Z && years_have_size more
let[@def] rec lists_have_size (l : list_line list) : bool = match l with [] -> true | x :: more -> (match x.bag with Blank -> true | Full a -> long a <= 10_000Z) && lists_have_size more
let[@def] rec names_are_right (l : Names_spec.name list) : bool =
  match l with [] -> true | n :: more -> (match n with Names_spec.Unnamed w -> between 1Z w 5Z | Names_spec.Text a -> each_between 0Z a 1_114_111Z) && names_are_right more
let[@def] rec all_names_right (l : Names_spec.name list list) : bool = match l with [] -> true | n :: more -> names_are_right n && all_names_right more
let[@def] rec names_have_size (l : Names_spec.name list) : bool = match l with [] -> true | n :: more -> (match n with Names_spec.Unnamed _ -> true | Names_spec.Text a -> long a <= 1_000Z) && names_have_size more
let[@def] rec all_names_size (l : Names_spec.name list list) : bool = match l with [] -> true | n :: more -> names_have_size n && all_names_size more
(* A cell has a value from [low] on and the reason 0, or no value and a reason from 1 to 5. *)
let[@def] cell_is_right (low : t) (c : cell) : bool = match c.v with Some v -> c.why = 0Z && low <= v && v <= 100_000_000_000_000Z | None -> 1Z <= c.why && c.why <= 5Z
let[@def] rec cells_are_right (low : t) (l : cell list) : bool = match l with [] -> true | c :: more -> cell_is_right low c && cells_are_right low more
let[@def] rec rows_are_right (low : t) (l : cell list list) : bool = match l with [] -> true | r :: more -> cells_are_right low r && rows_are_right low more
(* Column [i] is what a share is divided by. *)
let[@def] rec is_divisor (i : t) (l : wanted list) : bool = match l with [] -> false | f :: more -> (the_number f.kind = 3Z && (match f.columns with _ :: w :: _ -> the_number w | _ -> 0Z) = i) || is_divisor i more
let[@def] rec columns_are_right (f : wanted list) (i : t) (l : column list) : bool =
  match l with [] -> true | c :: more -> rows_are_right (if is_divisor i f then 0Z else -100_000_000_000_000Z) c.rows_ && columns_are_right f (i + 1Z) more
let[@def] is_a_key (w : word) : bool = match w with Word (Some v) -> 0Z < v | _ -> false
let[@def] rec list_keys_right (l : list_line list) : bool = match l with [] -> true | x :: more -> is_a_key x.watershed && list_keys_right more
let[@def] is_the_mark (w : word) : bool = match w with Word None -> true | _ -> false
let[@def] rec amounts_right (l : value_line list) : bool =
  match l with [] -> true | x :: more -> is_a_key x.village && (is_the_mark x.amount || between (-100_000_000_000_000Z) x.amount 100_000_000_000_000Z) && amounts_right more
let[@def] rec layers_right (l : values list) : bool = match l with [] -> true | x :: more -> (match x with No_layer -> true | Layer l -> amounts_right l) && layers_right more
(* The three kinds of limits. [n] is how many columns, names and layers the line names, [f] and [p] how many figures and patterns. *)
let[@def] arguments_right (n : stock) (f : t) (q : engine) : bool = figures_are_right q.columns_ n q.wanted_ && table_is_right (with_zeros 300Z) f q.table
let[@def] sizes_right (f : t) (p : t) (q : engine) : bool =
  f <= 1_000Z && p <= 100Z && table_has_size q.table && years_have_size q.columns_ && all_names_size q.names_ && (match q.lists_ with No_lists -> true | Lists l -> lists_have_size l)
let[@def] ranges_right (q : engine) : bool = columns_are_right q.wanted_ 1Z q.columns_ && all_names_right q.names_ && (match q.lists_ with No_lists -> true | Lists l -> list_keys_right l) && layers_right q.values_
(* A question has the shape of a tehsil of [w] watersheds: a row for each in every column, as long as the column says, and a name for each in every column of names. Without a watershed
   the columns of names have no words, and stand in the number alone. *)
let[@def] rec rows_as_long (years : t) (l : cell list list) : bool = match l with [] -> true | r :: more -> long r = years && rows_as_long years more
let[@def] rec columns_for (w : t) (l : column list) : bool = match l with [] -> true | c :: more -> 0Z <= c.years && long c.rows_ = w && rows_as_long c.years c.rows_ && columns_for w more
let[@def] rec named_for (w : t) (l : Names_spec.name list list) : bool = match l with [] -> true | n :: more -> long n = w && named_for w more
let[@def] is_shaped (w : t) (q : engine) : bool = 0Z <= w && columns_for w q.columns_ && (if w = 0Z then long q.names_ = 0Z else named_for w q.names_)
(* A word is neither a number nor the mark. *)
let[@def] rec strange (l : word list) : bool = match l with [] -> false | w :: more -> (match w with Odd -> true | Word _ -> false) || strange more
(* How the answer to a question begins: 11 for an argument, 12 for a size, 13 for a range, by the first kind of limit that it does not keep, and else 0, with figures behind it. *)
let[@def] verdict (w : word) (unknown : word) (unrated : word) (crit : word) (n : stock) (f : t) (p : t) (q : engine) : t =
  if not (between 0Z w 100_000Z && between 0Z unknown 1Z && between 0Z unrated 1Z && between 0Z crit 1_000_000_000Z && arguments_right n f q) then 11Z else if not (sizes_right f p q) then 12Z else if not (ranges_right q) then 13Z else 0Z
