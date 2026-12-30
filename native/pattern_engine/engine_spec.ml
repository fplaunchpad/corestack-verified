(* Section 5 of the rule, entry 315: from the stored cells to the patterns of each watershed, their number, and the patterns of the tehsil. Definition.

   A question is [5 315 W unknown unrated crit C N V F P], and then
     C columns: how many cells a row has, and W rows of cells, a value and a reason each;
     N columns of names: W times [0 reason], or [1 k] and k characters;
     the lists: 0, or 1, how many lines, and each line a watershed and M, or a watershed, how many entries and the entries;
     V layers of values: 0, or 1, how many lines, and each line a village and an amount or M;
     F figures: [kind gaps extra n] and n numbers of columns;
     P patterns: [counted n] and n times [figure op above below]. *)
open Bigint
open Word_spec
open Cell_spec
open Layers_spec
open Reduce_spec

(* {1 Reading}  Each gives what stands in front, and the words behind it. *)

type column = { years : t; rows_ : cell list list }
type rows_read = Rows of cell list list * word list | No_rows
let[@def] rec rows_of (n : t) (years : t) (l : word list) : rows_read =
  if n <= 0Z then Rows ([], l)
  else match Latest_spec.split (2Z * years) l with
    | Latest_spec.Short -> No_rows
    | Latest_spec.Split (a, b) -> (match rows_of (n - 1Z) years b with Rows (more, b) -> Rows (cells_of a :: more, b) | No_rows -> No_rows)
[@@decreases if n <= 0Z then 0Z else n]
type columns_read = Columns of column list * word list | No_columns
let[@def] rec columns_of (w : t) (n : t) (l : word list) : columns_read =
  if n <= 0Z then Columns ([], l)
  else match l with
    | Word (Some years) :: rest when 0Z <= years ->
      (match rows_of w years rest with
       | No_rows -> No_columns
       | Rows (rows_, b) -> (match columns_of w (n - 1Z) b with Columns (more, b) -> Columns ({ years; rows_ } :: more, b) | No_columns -> No_columns))
    | _ -> No_columns
[@@decreases if n < 0Z then 0Z else n]
type named_read = Named of Names_spec.name list list * word list | No_named
let[@def] rec named_of (w : t) (n : t) (l : word list) : named_read =
  if n <= 0Z then Named ([], l)
  else match Names_spec.names_of w l with Names_spec.No_names -> No_named | Names_spec.Names (a, b) -> (match named_of w (n - 1Z) b with Named (more, b) -> Named (a :: more, b) | No_named -> No_named)
[@@decreases if n < 0Z then 0Z else n]
type list_lines_read = List_lines of list_line list * word list | No_list_lines
let[@def] rec list_lines_of (n : t) (l : word list) : list_lines_read =
  if n <= 0Z then List_lines ([], l)
  else match l with
    | watershed :: Word None :: rest -> (match list_lines_of (n - 1Z) rest with List_lines (more, b) -> List_lines ({ watershed; bag = Blank } :: more, b) | No_list_lines -> No_list_lines)
    | watershed :: Word (Some k) :: rest when 0Z <= k ->
      (match Latest_spec.split k rest with
       | Latest_spec.Short -> No_list_lines
       | Latest_spec.Split (a, b) -> (match list_lines_of (n - 1Z) b with List_lines (more, b) -> List_lines ({ watershed; bag = Full a } :: more, b) | No_list_lines -> No_list_lines))
    | _ -> No_list_lines
[@@decreases if n < 0Z then 0Z else n]
type value_lines_read = Value_lines of value_line list * word list | No_value_lines
let[@def] rec value_lines_of (n : t) (l : word list) : value_lines_read =
  if n <= 0Z then Value_lines ([], l)
  else match l with
    | village :: amount :: rest -> (match value_lines_of (n - 1Z) rest with Value_lines (more, b) -> Value_lines ({ village; amount } :: more, b) | No_value_lines -> No_value_lines)
    | _ -> No_value_lines
[@@decreases if n < 0Z then 0Z else n]
type lists_read = Lists_read of lists * word list | No_lists_read
let[@def] lists_of (l : word list) : lists_read =
  match l with
  | Word (Some there) :: rest ->
    if there = 0Z then Lists_read (No_lists, rest)
    else (match rest with Word (Some n) :: rest when there = 1Z && 0Z <= n -> (match list_lines_of n rest with List_lines (a, b) -> Lists_read (Lists a, b) | No_list_lines -> No_lists_read) | _ -> No_lists_read)
  | _ -> No_lists_read
type layers_read = Values_read of values list * word list | No_values_read
let[@def] rec layers_of (n : t) (l : word list) : layers_read =
  if n <= 0Z then Values_read ([], l)
  else match l with
    | Word (Some there) :: rest ->
      if there = 0Z then (match layers_of (n - 1Z) rest with Values_read (more, b) -> Values_read (No_layer :: more, b) | No_values_read -> No_values_read)
      else
        (match rest with
         | Word (Some k) :: rest when there = 1Z && 0Z <= k ->
           (match value_lines_of k rest with
            | No_value_lines -> No_values_read
            | Value_lines (a, b) -> (match layers_of (n - 1Z) b with Values_read (more, b) -> Values_read (Layer a :: more, b) | No_values_read -> No_values_read))
         | _ -> No_values_read)
    | _ -> No_values_read
[@@decreases if n < 0Z then 0Z else n]
type figures_read = Figures of wanted list * word list | No_figures
let[@def] rec wanted_of (n : t) (l : word list) : figures_read =
  if n <= 0Z then Figures ([], l)
  else match l with
    | kind :: gaps :: extra :: Word (Some k) :: rest when 0Z <= k ->
      (match Latest_spec.split k rest with
       | Latest_spec.Short -> No_figures
       | Latest_spec.Split (a, b) -> (match wanted_of (n - 1Z) b with Figures (more, b) -> Figures ({ kind; gaps; extra; columns = a } :: more, b) | No_figures -> No_figures))
    | _ -> No_figures
[@@decreases if n < 0Z then 0Z else n]
let[@def] rec some_odd (l : word list) : bool = match l with [] -> false | w :: rest -> (match w with Odd -> true | Word _ -> false) || some_odd rest

(* {1 Refusals}  The arguments. *)

let[@def] rec years_at (l : column list) (i : t) : t = match l with [] -> 0Z | x :: rest -> if i <= 1Z then x.years else years_at rest (i - 1Z)
(* Each is the number of one of [high] things. *)
let[@def] rec all_among (high : t) (l : word list) : bool = match l with [] -> true | i :: rest -> is_from_to 1Z i high && all_among high rest
let[@def] rec among (i : t) (l : word list) : bool = match l with [] -> false | j :: rest -> number j = i || among i rest
let[@def] rec none_twice (l : word list) : bool = match l with [] -> true | i :: rest -> not (among (number i) rest) && none_twice rest
let[@def] rec same_years (columns : column list) (years : t) (l : word list) : bool = match l with [] -> true | i :: rest -> years_at columns (number i) = years && same_years columns years rest
type sizes = { columns_there : t; names_there : t; values_there : t }
let[@def] things (n : sizes) (kind : t) : t = if kind = 7Z then n.names_there else if kind = 8Z then n.values_there else n.columns_there
let[@def] right_extra (kind : t) (w : word) : bool = if kind = 5Z then is_from_to (-10_000_000_000_000_000Z) w 10_000_000_000_000_000Z else if kind = 7Z then is_from_to 0Z w 1Z else is_from_to 0Z w 0Z
let[@def] right_number (kind : t) (n : t) : bool = if kind = 3Z then n = 2Z else if kind = 4Z || kind = 5Z then 1Z <= n && n <= 20Z else n = 1Z
let[@def] right_columns (columns : column list) (kind : t) (l : word list) : bool =
  if kind = 3Z then same_years columns (years_at columns (first_of l)) l
  else none_twice l && (if kind = 5Z then same_years columns (years_at columns (first_of l)) l else kind <> 6Z || years_at columns (first_of l) <= 1Z)
let[@def] is_wanted (columns : column list) (n : sizes) (f : wanted) : bool =
  let kind = number f.kind in
  is_from_to 1Z f.kind 8Z && is_from_to 0Z f.gaps 1Z && right_extra kind f.extra && right_number kind (words f.columns) && all_among (things n kind) f.columns && right_columns columns kind f.columns
let[@def] rec are_wanted (columns : column list) (n : sizes) (l : wanted list) : bool = match l with [] -> true | f :: rest -> is_wanted columns n f && are_wanted columns n rest

(* The sizes. *)
let[@def] rec right_years (l : column list) : bool = match l with [] -> true | x :: rest -> 1Z <= x.years && x.years <= 1_000Z && right_years rest
let[@def] rec all_short_names (l : Names_spec.name list list) : bool = match l with [] -> true | x :: rest -> Names_spec.short_names x && all_short_names rest
let[@def] rec short_lines (l : list_line list) : bool = match l with [] -> true | x :: rest -> (match x.bag with Blank -> true | Full e -> words e <= 10_000Z) && short_lines rest
let[@def] lists_short (l : lists) : bool = match l with No_lists -> true | Lists l -> short_lines l

(* The ranges of the cells, of the second numbers of the parts, of the names and of the keys. *)
let[@def] rec rows_fit (low : t) (l : cell list list) : bool = match l with [] -> true | row :: rest -> are_cells low 100_000_000_000_000Z row && rows_fit low rest
let[@def] rec is_second (i : t) (l : wanted list) : bool = match l with [] -> false | f :: rest -> (number f.kind = 3Z && second_of f.columns = i) || is_second i rest
let[@def] rec columns_fit (wanted : wanted list) (i : t) (l : column list) : bool =
  match l with [] -> true | x :: rest -> rows_fit (if is_second i wanted then 0Z else -100_000_000_000_000Z) x.rows_ && columns_fit wanted (i + 1Z) rest
let[@def] rec all_names (l : Names_spec.name list list) : bool = match l with [] -> true | x :: rest -> Names_spec.are_names x && all_names rest
let[@def] is_right_key (w : word) : bool = match w with Word (Some k) -> 1Z <= k | Word None | Odd -> false
let[@def] rec list_keys (l : list_line list) : bool = match l with [] -> true | x :: rest -> is_right_key x.watershed && list_keys rest
let[@def] rec value_lines (l : value_line list) : bool =
  match l with [] -> true | x :: rest -> is_right_key x.village && (match x.amount with Word None -> true | _ -> is_from_to (-100_000_000_000_000Z) x.amount 100_000_000_000_000Z) && value_lines rest
let[@def] rec layers_fit (l : values list) : bool = match l with [] -> true | x :: rest -> (match x with No_layer -> true | Layer l -> value_lines l) && layers_fit rest

(* {1 The watersheds}  Each takes the first row and the first name of every column, and leaves the others for the next. *)

let[@def] rec first_rows (l : column list) : cell list list = match l with [] -> [] | x :: rest -> (match x.rows_ with [] -> [] | row :: _ -> row) :: first_rows rest
let[@def] rec later_rows (l : column list) : column list = match l with [] -> [] | x :: rest -> { years = x.years; rows_ = (match x.rows_ with [] -> [] | _ :: more -> more) } :: later_rows rest
let[@def] rec first_names (l : Names_spec.name list list) : Names_spec.name list = match l with [] -> [] | x :: rest -> (match x with [] -> Names_spec.Unnamed (Word (Some 5Z)) | n :: _ -> n) :: first_names rest
let[@def] rec later_names (l : Names_spec.name list list) : Names_spec.name list list = match l with [] -> [] | x :: rest -> (match x with [] -> [] | _ :: more -> more) :: later_names rest
let[@def] rec watersheds_from (q : given) (lists : lists) (wanted : wanted list) (w : t) (last : t) (columns : column list) (names : Names_spec.name list list) : Pattern_spec.entry list list =
  if last < w then []
  else figures_of q { rows = first_rows columns; names = first_names names; villages = list_at lists w } wanted :: watersheds_from q lists wanted (w + 1Z) last (later_rows columns) (later_names names)
[@@decreases if last < w then 0Z else last - w + 1Z]

(* {1 The tehsil}  In how many watersheds a pattern holds, in how many it is unknown, and whether it holds in one. *)

let[@def] pattern_in (unknown : t) (p : Pattern_spec.pattern) (l : Pattern_spec.entry list) : cell = Pattern_spec.pattern_state (Pattern_spec.states unknown l p.Pattern_spec.conditions)
let[@def] rec holds_in (unknown : t) (p : Pattern_spec.pattern) (l : Pattern_spec.entry list list) : t =
  match l with [] -> 0Z | x :: rest -> let s = pattern_in unknown p x in one_if (s.why = 0Z && num s = 1Z) + holds_in unknown p rest
let[@def] rec unknown_in (unknown : t) (p : Pattern_spec.pattern) (l : Pattern_spec.entry list list) : t =
  match l with [] -> 0Z | x :: rest -> one_if ((pattern_in unknown p x).why <> 0Z) + unknown_in unknown p rest
let[@def] rec tehsil (unknown : t) (table : Pattern_spec.pattern list) (l : Pattern_spec.entry list list) : t option list =
  match table with [] -> [] | p :: rest -> let n = holds_in unknown p l in Some n :: Some (unknown_in unknown p l) :: Some (one_if (0Z < n)) :: tehsil unknown rest l
(* The answers of the watersheds, and behind them [rest]. *)
let[@def] rec watersheds_answers (unknown : t) (table : Pattern_spec.pattern list) (l : Pattern_spec.entry list list) (rest : t option list) : t option list =
  match l with [] -> rest | x :: more -> Pattern_spec.pattern_answers unknown x table 0Z 0Z (watersheds_answers unknown table more rest)
let[@def] engine_answer (unknown : t) (table : Pattern_spec.pattern list) (l : Pattern_spec.entry list list) : t option list = watersheds_answers unknown table l (tehsil unknown table l)

(* {1 A question} *)

type engine = { columns_ : column list; names_ : Names_spec.name list list; lists_ : lists; values_ : values list; wanted_ : wanted list; table : Pattern_spec.pattern list }
(* How many columns, columns of names, layers of values, figures and patterns there are. *)
type counts = { some_c : t; some_n : t; some_v : t; some_f : t; some_p : t }
let[@def] engine_of (w : t) (k : counts) (l : word list) : engine option =
  match columns_of w k.some_c l with
  | No_columns -> None
  | Columns (columns_, l) ->
    (* Without a watershed a column of names has no word, so these are not counted down: their number could be of any size. *)
    (match named_of w (if w = 0Z then 0Z else k.some_n) l with
     | No_named -> None
     | Named (names_, l) ->
       (match lists_of l with
        | No_lists_read -> None
        | Lists_read (lists_, l) ->
          (match layers_of k.some_v l with
           | No_values_read -> None
           | Values_read (values_, l) ->
             (match wanted_of k.some_f l with
              | No_figures -> None
              | Figures (wanted_, l) -> (match Pattern_spec.table_of k.some_p l with Pattern_spec.Table (table, []) -> Some { columns_; names_; lists_; values_; wanted_; table } | _ -> None)))))
let[@def] right_arguments (k : counts) (q : engine) : bool =
  are_wanted q.columns_ { columns_there = k.some_c; names_there = k.some_n; values_there = k.some_v } q.wanted_ && Pattern_spec.is_table (Pattern_spec.ten_to 300Z) k.some_f q.table
let[@def] right_sizes (k : counts) (q : engine) : bool = k.some_f <= 1_000Z && k.some_p <= 100Z && Pattern_spec.none_long q.table && right_years q.columns_ && all_short_names q.names_ && lists_short q.lists_
let[@def] right_ranges (q : engine) : bool =
  columns_fit q.wanted_ 1Z q.columns_ && all_names q.names_ && (match q.lists_ with No_lists -> true | Lists l -> list_keys l) && layers_fit q.values_
let[@def] engine_figures (w : t) (unrated : t) (crit : t) (q : engine) : Pattern_spec.entry list list = watersheds_from { unrated; crit; values = q.values_ } q.lists_ q.wanted_ 1Z w q.columns_ q.names_
(* A number of watersheds that is out of its range is seen before the rest is read. *)
let[@def] engine_reply (l : word list) : t option list =
  match l with
  | _ :: _ :: Odd :: _ -> refuse 2Z
  | _ :: _ :: w :: rest ->
    if not (is_from_to 0Z w 100_000Z) then refuse 11Z
    else if some_odd rest then refuse 2Z
    else
      (match rest with
       | unknown :: unrated :: crit :: Word (Some c) :: Word (Some n) :: Word (Some v) :: Word (Some f) :: Word (Some p) :: rest ->
         if not (0Z <= c && 0Z <= n && 0Z <= v && 0Z <= f && 0Z <= p) then refuse 2Z
         else
           let k = { some_c = c; some_n = n; some_v = v; some_f = f; some_p = p } in
           (match engine_of (number w) k rest with
            | None -> refuse 2Z
            | Some q ->
              if not (is_from_to 0Z unknown 1Z && is_from_to 0Z unrated 1Z && is_from_to 0Z crit 1_000_000_000Z && right_arguments k q) then refuse 11Z
              else if not (right_sizes k q) then refuse 12Z else if not (right_ranges q) then refuse 13Z
              else Some 0Z :: engine_answer (number unknown) q.table (engine_figures (number w) (number unrated) (number crit) q))
       | _ -> refuse 2Z)
  | _ -> refuse 2Z
