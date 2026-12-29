(* The second statement of section 4. It goes from table to table as the rule does: all lines that there are so far are replaced, then those of the next
   table are looked at. A line so far has its key and, for each table that it has a line of, the names of the columns and the values. *)
open Bigint
open Plain
type words = t list
type line_in = Join_spec.table_line
type table_in = Join_spec.table
type held = Join_spec.gift
type line_so_far = Join_spec.row

(* {1 The same text} *)

let[@def] rec no_difference (a : words) (b : words) : bool = match a, b with c :: a, d :: b -> no_difference a b && c = d | _ -> true
let[@def] alike (a : words) (b : words) : bool = amount a = amount b && no_difference a b
let[@def] rec among (n : words) (l : words list) : bool = match l with [] -> false | m :: rest -> among n rest || alike m n
let[@def] keys_match (a : words option) (b : words option) : bool = match a with None -> false | Some a -> (match b with None -> false | Some b -> alike a b)

(* {1 Joining} *)

let[@def] rec lines_with (key : words option) (l : line_in list) : line_in list = match l with [] -> [] | x :: rest -> let later = lines_with key rest in if keys_match x.Join_spec.key key then x :: later else later
let[@def] rec begun (columns : words list) (l : line_in list) : line_so_far list =
  match l with [] -> [] | x :: rest -> { Join_spec.of_key = x.Join_spec.key; gifts = [ { Join_spec.names = columns; given = x.Join_spec.values } ] } :: begun columns rest
let[@def] rec with_held (l : held list) (g : held) : held list = match l with [] -> [ g ] | h :: rest -> h :: with_held rest g
let[@def] rec one_for_each (r : line_so_far) (columns : words list) (l : line_in list) (more : line_so_far list) : line_so_far list =
  match l with [] -> more | x :: rest -> { r with Join_spec.gifts = with_held r.Join_spec.gifts { Join_spec.names = columns; given = x.Join_spec.values } } :: one_for_each r columns rest more
(* All lines so far, each replaced. [stays]: a line without another one stays as it is. *)
let[@def] rec replaced (stays : bool) (t : table_in) (l : line_so_far list) : line_so_far list =
  match l with
  | [] -> []
  | r :: rest ->
    let later = replaced stays t rest in
    (match lines_with r.Join_spec.of_key t.Join_spec.lines with [] -> if stays then r :: later else later | found -> one_for_each r t.Join_spec.columns found later)
let[@def] rec after_all (stays : bool) (l : line_so_far list) (tables : table_in option list) : line_so_far list =
  match tables with [] -> l | x :: rest -> after_all stays (match x with None -> l | Some t -> replaced stays t l) rest
let[@def] lines_after (stays : bool) (first : table_in) (tables : table_in option list) : line_so_far list = after_all stays (begun first.Join_spec.columns first.Join_spec.lines) tables

(* {1 Columns and values} *)

let[@def] rec names_and (a : words list) (b : words list) : words list = match a with [] -> b | n :: rest -> n :: names_and rest b
let[@def] rec not_there (l : words list) (more : words list) : words list = match more with [] -> [] | n :: rest -> if among n l then not_there l rest else n :: not_there l rest
let[@def] rec columns_after (l : words list) (tables : table_in option list) : words list =
  match tables with [] -> l | x :: rest -> columns_after (match x with None -> l | Some t -> names_and l (not_there l t.Join_spec.columns)) rest
(* The place of a name, from 1, and 0 when it is not there; and the value at a place. *)
let[@def] rec place_of (n : words) (l : words list) : t = match l with [] -> 0Z | m :: rest -> if alike m n then 1Z else let k = place_of n rest in if k = 0Z then 0Z else k + 1Z
let[@def] rec value_at (k : t) (l : words option list) : words option = match l with [] -> None | v :: rest -> if k = 1Z then v else value_at (k - 1Z) rest
(* The known values of a column, table by table. *)
let[@def] rec known_values (n : words) (l : held list) : words list =
  match l with
  | [] -> []
  | g :: rest -> let k = place_of n g.Join_spec.names in let later = known_values n rest in if k = 0Z then later else match value_at k g.Join_spec.given with None -> later | Some v -> v :: later
let[@def] first_of_all (l : words list) : words option = match l with [] -> None | v :: _ -> Some v
let[@def] rec last_one (l : words list) : words option = match l with [] -> None | v :: rest -> (match last_one rest with None -> Some v | w -> w)
let[@def] rec one_unlike (v : words) (l : words list) : bool = match l with [] -> false | w :: rest -> one_unlike v rest || not (alike w v)
let[@def] rec two_differ (l : words list) : bool = match l with [] -> false | v :: rest -> one_unlike v rest || two_differ rest

(* {1 The answer} *)

let[@def] text_said (n : words) : t list = counted n
let[@def] rec texts_said (l : words list) : t list = match l with [] -> [] | n :: rest -> follow (text_said n) (texts_said rest)
let[@def] name_said (n : words option) : t list = match n with None -> [ -1Z ] | Some n -> text_said n
let[@def] rec cells_said (latest : bool) (columns : words list) (l : held list) : t list =
  match columns with [] -> [] | n :: rest -> let known = known_values n l in follow (name_said (if latest then last_one known else first_of_all known)) (cells_said latest rest l)
let[@def] rec doubtful (columns : words list) (l : held list) : words list = match columns with [] -> [] | n :: rest -> let later = doubtful rest l in if two_differ (known_values n l) then n :: later else later
let[@def] row_said (latest : bool) (columns : words list) (r : line_so_far) : t list =
  let d = doubtful columns r.Join_spec.gifts in follow (name_said r.Join_spec.of_key) (follow (cells_said latest columns r.Join_spec.gifts) (amount d :: texts_said d))
let[@def] rec rows_said (latest : bool) (columns : words list) (l : line_so_far list) : t list = match l with [] -> [] | r :: rest -> follow (row_said latest columns r) (rows_said latest columns rest)
let[@def] rec raised (l : t list) : t list = match l with [] -> [] | v :: rest -> (v + 1Z) :: raised rest
let[@def] rec absent_ones (tables : table_in option list) : t list = match tables with [] -> [] | x :: rest -> let later = raised (absent_ones rest) in (match x with None -> 1Z :: later | Some _ -> later)
let[@def] join_said (stays : bool) (latest : bool) (first : table_in) (tables : table_in option list) : t list =
  let columns = columns_after first.Join_spec.columns tables in let rows = lines_after stays first tables in
  follow (amount columns :: texts_said columns) (follow (amount rows :: rows_said latest columns rows) (counted (absent_ones tables)))

(* {1 Refusals} *)

let[@def] is_long (t : table_in) : bool = 1_000Z < amount t.Join_spec.columns || 1_000_000Z < amount t.Join_spec.lines
let[@def] rec one_long (l : table_in option list) : bool = match l with [] -> false | x :: rest -> one_long rest || (match x with None -> false | Some t -> is_long t)
let[@def] rec name_twice (l : words list) : bool = match l with [] -> false | n :: rest -> name_twice rest || among n rest
let[@def] rec one_name_twice (l : table_in option list) : bool = match l with [] -> false | x :: rest -> one_name_twice rest || (match x with None -> false | Some t -> name_twice t.Join_spec.columns)
let[@def] rec one_unfilled (n : t) (l : line_in list) : bool = match l with [] -> false | x :: rest -> one_unfilled n rest || amount x.Join_spec.values <> n
let[@def] rec one_has_unfilled (l : table_in option list) : bool = match l with [] -> false | x :: rest -> one_has_unfilled rest || (match x with None -> false | Some t -> one_unfilled (amount t.Join_spec.columns) t.Join_spec.lines)
(* One of the lines of [l] has a key that is on two lines of [all]. *)
let[@def] rec one_repeated (all : line_in list) (l : line_in list) : bool = match l with [] -> false | x :: rest -> one_repeated all rest || 2Z <= amount (lines_with x.Join_spec.key all)
let[@def] rec place_repeated (l : table_in option list) : t =
  match l with
  | [] -> 0Z
  | x :: rest -> if (match x with None -> false | Some t -> one_repeated t.Join_spec.lines t.Join_spec.lines) then 1Z else let k = place_repeated rest in if k = 0Z then 0Z else k + 1Z
let[@def] rec first_ones (k : t) (l : table_in option list) : table_in option list = if k <= 0Z then [] else match l with [] -> [] | x :: rest -> x :: first_ones (k - 1Z) rest
let[@def] rec is_there (k : t) (l : table_in option list) : bool = match l with [] -> false | x :: rest -> if k = 1Z then (match x with None -> false | Some _ -> true) else is_there (k - 1Z) rest
(* After one of the tables from 1 to [k] there are too many lines. *)
let[@def] rec one_large (stays : bool) (first : table_in) (tables : table_in option list) (k : t) : bool =
  if k <= 0Z then false else one_large stays first tables (k - 1Z) || (is_there k tables && 10_000_000Z < amount (lines_after stays first (first_ones k tables)))
[@@decreases if k <= 0Z then 0Z else k]
let[@def] join_reasons (stays : bool) (once : bool) (first : table_in) (tables : table_in option list) : reason list =
  let place = place_repeated tables in
  [ { given_out = [ 40Z ]; holds_ = 100Z < amount tables || is_long first || one_long tables }; { given_out = [ 41Z ]; holds_ = name_twice first.Join_spec.columns || one_name_twice tables };
    { given_out = [ 42Z ]; holds_ = one_unfilled (amount first.Join_spec.columns) first.Join_spec.lines || one_has_unfilled tables }; { given_out = [ 43Z; place ]; holds_ = once && place <> 0Z };
    { given_out = [ 44Z ]; holds_ = one_large stays first tables (amount tables) } ]
