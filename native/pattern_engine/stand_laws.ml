(* What engine_spec.ml reads from a line stands at the places that lines_plain.ml names, and both take the same lines for questions. *)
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

(* {1 Columns} *)

let rec (row_read @ total) (l : word list) (p : t) (n : {n : t | 0Z <= n}) (a : {a : word list | Latest_laws.words_stand l p a && words a = 2Z * n}) : {u : unit | let c = cells_of a in reads l p c && count c = n} =
  Latest_laws.words_stand_def l p a; words_def a; cells_of_def a; let c = cells_of a in reads_def l p c; count_def c;
  match a with
  | [] -> ()
  | [ _ ] -> words_def []
  | v :: w :: more -> amount_up more; Latest_laws.words_stand_def l (p + 1Z) (w :: more); words_def (w :: more); is_read_def l p (cell_of v w); row_read l (p + 2Z) (n - 1Z) more
[@@decreases n]
let rec (row_range @ total) (l : word list) (p : t) (c : {c : cell list | reads l p c}) (low : t) (high : t) :
    {u : unit | let stop = p + 2Z * count c in are_cells low high c === not (some_bad l p stop low high) && (not (are_cells low high c) || stand l p c)} =
  let stop = p + 2Z * count c in reads_def l p c; count_def c; are_cells_def low high c; some_bad_def l p stop low high; stand_def l p c;
  match c with [] -> () | x :: more -> count_up more; is_read_def l p x; cell_is l p low high; row_range l (p + 2Z) more low high

let[@def] rec rows_here (l : word list) (p : t) (years : t) (x : cell list list) : bool @ ghost = ghost_ (match x with [] -> true | r :: more -> reads l p r && count r = years && rows_here l (p + 2Z * years) years more)
let[@def] rec how_many_rows (x : cell list list) : t = match x with [] -> 0Z | _ :: more -> 1Z + how_many_rows more
let rec (rows_read_ @ total) (l : word list) (p : {p : t | 0Z <= p && p <= amount l}) (years : {y : t | 0Z <= y}) (n : {n : t | 0Z <= n}) :
    {u : unit | let e = p + 2Z * (years * n) in 0Z <= years * n && (match rows_of n years (rest_at l p) with
      | No_rows -> amount l < e
      | Rows (x, b) -> e <= amount l && how_many_rows x = n && rows_here l p years x && b === rest_at l e)} =
  rows_of_def n years (rest_at l p); how_many_rows_def []; rows_here_def l p years []; not_less years n;
  if n = 0Z then () else begin
    one_less years n; not_less years (n - 1Z); Latest_laws.split_is l p (2Z * years);
    match Latest_spec.split (2Z * years) (rest_at l p) with
    | Latest_spec.Short -> ()
    | Latest_spec.Split (a, b) -> row_read l p years a; rows_read_ l (p + 2Z * years) years (n - 1Z);
      (match rows_of (n - 1Z) years b with No_rows -> () | Rows (more, _) -> let x = cells_of a :: more in how_many_rows_def x; rows_here_def l p years x) end
[@@decreases n]

(* The rows of a column from watershed [w] on. The column stands at place [p]. *)
let[@def] is_column (l : word list) (w : t) (p : t) (x : column) : bool @ ghost = ghost_ (
  x.years = number_at l p && 0Z <= x.years && rows_here l (p + 1Z + 2Z * (x.years * (w - 1Z))) x.years x.rows_ && how_many_rows x.rows_ = number_at l 2Z - w + 1Z)
let[@def] rec columns_here (l : word list) (w : t) (p : t) (x : column list) : bool @ ghost = ghost_ (match x with [] -> true | c :: more -> is_column l w p c && columns_here l w (column_end l p) more)
let[@def] rec how_many_columns (x : column list) : t = match x with [] -> 0Z | _ :: more -> 1Z + how_many_columns more
let rec (columns_read_ @ total) (l : {l : word list | 0Z <= number_at l 2Z}) (p : {p : t | 0Z <= p && p <= amount l}) (n : {n : t | 0Z <= n}) :
    {u : unit | match columns_of (number_at l 2Z) n (rest_at l p) with
      | No_columns -> not (columns_stand l p n)
      | Columns (x, b) -> columns_stand l p n && how_many_columns x = n && columns_here l 1Z p x && (let e = columns_end l p n in p <= e && e <= amount l && b === rest_at l e)} =
  let w = number_at l 2Z in let r = rest_at l p in columns_of_def w n r; columns_stand_def l p n; columns_end_def l p n; how_many_columns_def []; columns_here_def l 1Z p []; column_end_def l p; is_length_def l p; step l p; word_is l p;
  if n = 0Z then () else match r with
    | Word (Some years) :: rest when 0Z <= years ->
      rows_read_ l (p + 1Z) years w;
      (match rows_of w years rest with
       | No_rows -> ()
       | Rows (rows_, b) -> columns_read_ l (column_end l p) (n - 1Z);
         (match columns_of w (n - 1Z) b with
          | Columns (more, _) -> let c = { years; rows_ } in let _ : {u : unit | years * (1Z - 1Z) = 0Z} = () in is_column_def l 1Z p c; how_many_columns_def (c :: more); columns_here_def l 1Z p (c :: more)
          | No_columns -> ()))
    | _ -> ()
[@@decreases n]

(* {1 Names}  Names behind names. *)

let rec (names_behind @ total) (l : word list) (p : t) (a : {a : t | 0Z <= a}) (b : {b : t | 0Z <= b}) :
    {u : unit | let q = names_end l p a in names_end l p (a + b) = names_end l q b && names_fit l p (a + b) === (names_fit l p a && names_fit l q b)
      && some_long_name l p (a + b) === (some_long_name l p a || some_long_name l q b) && some_bad_name l p (a + b) === (some_bad_name l p a || some_bad_name l q b)} =
  names_end_def l p a; names_end_def l p (a + b); names_fit_def l p a; names_fit_def l p (a + b); some_long_name_def l p a; some_long_name_def l p (a + b); some_bad_name_def l p a; some_bad_name_def l p (a + b);
  if a = 0Z then () else names_behind l (name_end l p) (a - 1Z) b
[@@decreases a]
(* The names of the columns from watershed [w] on. The first column stands at place [p]. *)
let[@def] are_names_of (l : word list) (w : t) (p : t) (x : Names_spec.name list) : bool @ ghost = ghost_ (names_here l (names_end l p (w - 1Z)) x && how_many_names x = number_at l 2Z - w + 1Z)
let[@def] rec named_here (l : word list) (w : t) (p : t) (x : Names_spec.name list list) : bool @ ghost = ghost_ (match x with [] -> true | c :: more -> are_names_of l w p c && named_here l w (names_end l p (number_at l 2Z)) more)
let[@def] rec how_many_named (x : Names_spec.name list list) : t = match x with [] -> 0Z | _ :: more -> 1Z + how_many_named more
let rec (named_read_ @ total) (l : {l : word list | 0Z <= number_at l 2Z}) (p : {p : t | 0Z <= p && p <= amount l}) (n : {n : t | 0Z <= n}) :
    {u : unit | let all = n * number_at l 2Z in match named_of (number_at l 2Z) n (rest_at l p) with
      | No_named -> not (names_fit l p all)
      | Named (x, b) -> names_fit l p all && how_many_named x = n && named_here l 1Z p x && (let e = names_end l p all in p <= e && e <= amount l && b === rest_at l e)} =
  let w = number_at l 2Z in named_of_def w n (rest_at l p); how_many_named_def []; named_here_def l 1Z p []; names_fit_def l p 0Z; names_end_def l p 0Z;
  if n = 0Z then () else begin
    let _ : {u : unit | n * w = w + (n - 1Z) * w} = () in not_less (n - 1Z) w; names_behind l p w ((n - 1Z) * w); names_are l p w;
    match Names_spec.names_of w (rest_at l p) with
    | Names_spec.No_names -> ()
    | Names_spec.Names (a, b) -> named_read_ l (names_end l p w) (n - 1Z);
      (match named_of w (n - 1Z) b with Named (more, _) -> are_names_of_def l 1Z p a; how_many_named_def (a :: more); named_here_def l 1Z p (a :: more) | No_named -> ()) end
[@@decreases n]

(* {1 Lists and layers of values} *)

(* The list of a line that starts at place [p]. *)
let[@def] is_bag (l : word list) (p : t) (b : bag) : bool @ ghost = ghost_ (match b with
  | Blank -> is_mark l (p + 1Z)
  | Full a -> is_number l (p + 1Z) && number_at l (p + 1Z) = words a && 0Z <= words a && Latest_laws.words_stand l (p + 2Z) a)
let[@def] is_list_line (l : word list) (p : t) (x : list_line) : bool @ ghost = ghost_ (x.watershed === word_at l p && is_bag l p x.bag)
let[@def] rec list_lines_here (l : word list) (p : t) (x : list_line list) : bool @ ghost = ghost_ (match x with [] -> true | c :: more -> is_list_line l p c && list_lines_here l (list_end l p) more)
let[@def] rec how_many_list_lines (x : list_line list) : t = match x with [] -> 0Z | _ :: more -> 1Z + how_many_list_lines more
let rec (list_lines_read_ @ total) (l : word list) (p : {p : t | 0Z <= p && p <= amount l}) (n : {n : t | 0Z <= n}) :
    {u : unit | match list_lines_of n (rest_at l p) with
      | No_list_lines -> not (lists_stand l p n)
      | List_lines (x, b) -> lists_stand l p n && how_many_list_lines x = n && list_lines_here l p x && (let e = lists_end l p n in p <= e && e <= amount l && b === rest_at l e)} =
  let r = rest_at l p in list_lines_of_def n r; lists_stand_def l p n; lists_end_def l p n; how_many_list_lines_def []; list_lines_here_def l p []; list_end_def l p; is_length_def l (p + 1Z); step l p; step l (p + 1Z); word_is l (p + 1Z);
  if n = 0Z then () else match r with
    | watershed :: Word None :: rest -> list_lines_read_ l (p + 2Z) (n - 1Z);
      (match list_lines_of (n - 1Z) rest with List_lines (more, _) -> let c = { watershed; bag = Blank } in is_bag_def l p c.bag; is_list_line_def l p c; how_many_list_lines_def (c :: more); list_lines_here_def l p (c :: more) | No_list_lines -> ())
    | watershed :: Word (Some k) :: rest when 0Z <= k ->
      Latest_laws.split_is l (p + 2Z) k;
      (match Latest_spec.split k rest with
       | Latest_spec.Short -> ()
       | Latest_spec.Split (a, b) -> list_lines_read_ l (p + 2Z + k) (n - 1Z);
         (match list_lines_of (n - 1Z) b with List_lines (more, _) -> let c = { watershed; bag = Full a } in is_bag_def l p c.bag; is_list_line_def l p c; how_many_list_lines_def (c :: more); list_lines_here_def l p (c :: more) | No_list_lines -> ()))
    | _ -> ()
[@@decreases n]
let[@def] lists_here (l : word list) (p : t) (x : lists) : bool @ ghost = ghost_ (match x with
  | No_lists -> number_at l p = 0Z
  | Lists y -> number_at l p = 1Z && number_at l (p + 1Z) = how_many_list_lines y && list_lines_here l (p + 2Z) y)
let (lists_read_ @ total) (l : word list) (p : {p : t | 0Z <= p && p <= amount l}) :
    {u : unit | let fit = is_layer l p && (number_at l p = 0Z || lists_stand l (p + 2Z) (number_at l (p + 1Z))) in match lists_of (rest_at l p) with
      | No_lists_read -> not fit
      | Lists_read (x, b) -> fit && lists_here l p x && (let e = if number_at l p = 0Z then p + 1Z else lists_end l (p + 2Z) (number_at l (p + 1Z)) in p <= e && e <= amount l && b === rest_at l e)} =
  let r = rest_at l p in lists_of_def r; is_layer_def l p; is_length_def l (p + 1Z); step l p; step l (p + 1Z); word_is l p; word_is l (p + 1Z);
  match r with
  | Word (Some there) :: rest ->
    if there = 0Z then lists_here_def l p No_lists
    else (match rest with Word (Some n) :: more when there = 1Z && 0Z <= n -> list_lines_read_ l (p + 2Z) n; (match list_lines_of n more with List_lines (a, _) -> lists_here_def l p (Lists a) | No_list_lines -> ()) | _ -> ())
  | _ -> ()

let[@def] rec value_lines_here (l : word list) (p : t) (x : value_line list) : bool @ ghost = ghost_ (match x with [] -> true | c :: more -> c.village === word_at l p && c.amount === word_at l (p + 1Z) && value_lines_here l (p + 2Z) more)
let[@def] rec how_many_value_lines (x : value_line list) : t = match x with [] -> 0Z | _ :: more -> 1Z + how_many_value_lines more
let rec (value_lines_read_ @ total) (l : word list) (p : {p : t | 0Z <= p && p <= amount l}) (n : {n : t | 0Z <= n}) :
    {u : unit | match value_lines_of n (rest_at l p) with
      | No_value_lines -> amount l < p + 2Z * n
      | Value_lines (x, b) -> p + 2Z * n <= amount l && how_many_value_lines x = n && value_lines_here l p x && b === rest_at l (p + 2Z * n)} =
  let r = rest_at l p in value_lines_of_def n r; how_many_value_lines_def []; value_lines_here_def l p []; step l p; step l (p + 1Z);
  if n = 0Z then () else match r with
    | village :: amount :: rest -> value_lines_read_ l (p + 2Z) (n - 1Z);
      (match value_lines_of (n - 1Z) rest with Value_lines (more, _) -> let c = { village; amount } :: more in how_many_value_lines_def c; value_lines_here_def l p c | No_value_lines -> ())
    | _ -> ()
[@@decreases n]
let[@def] is_values (l : word list) (p : t) (x : values) : bool @ ghost = ghost_ (match x with
  | No_layer -> number_at l p = 0Z
  | Layer y -> number_at l p = 1Z && number_at l (p + 1Z) = how_many_value_lines y && value_lines_here l (p + 2Z) y)
let[@def] rec layers_here (l : word list) (p : t) (x : values list) : bool @ ghost = ghost_ (match x with [] -> true | c :: more -> is_values l p c && layers_here l (layer_end l p) more)
let[@def] rec how_many_layers (x : values list) : t = match x with [] -> 0Z | _ :: more -> 1Z + how_many_layers more
let rec (layers_read_ @ total) (l : word list) (p : {p : t | 0Z <= p && p <= amount l}) (n : {n : t | 0Z <= n}) :
    {u : unit | match layers_of n (rest_at l p) with
      | No_values_read -> not (layers_stand l p n)
      | Values_read (x, b) -> layers_stand l p n && how_many_layers x = n && layers_here l p x && (let e = layers_end l p n in p <= e && e <= amount l && b === rest_at l e)} =
  let r = rest_at l p in layers_of_def n r; layers_stand_def l p n; layers_end_def l p n; how_many_layers_def []; layers_here_def l p []; layer_end_def l p; is_layer_def l p; is_length_def l (p + 1Z); step l p; step l (p + 1Z); word_is l p; word_is l (p + 1Z);
  if n = 0Z then () else match r with
    | Word (Some there) :: rest ->
      if there = 0Z then begin
        layers_read_ l (p + 1Z) (n - 1Z); match layers_of (n - 1Z) rest with Values_read (more, _) -> is_values_def l p No_layer; how_many_layers_def (No_layer :: more); layers_here_def l p (No_layer :: more) | No_values_read -> () end
      else
        (match rest with
         | Word (Some k) :: rest when there = 1Z && 0Z <= k -> value_lines_read_ l (p + 2Z) k;
           (match value_lines_of k rest with
            | No_value_lines -> ()
            | Value_lines (a, b) -> layers_read_ l (layer_end l p) (n - 1Z);
              (match layers_of (n - 1Z) b with Values_read (more, _) -> let c = Layer a in is_values_def l p c; how_many_layers_def (c :: more); layers_here_def l p (c :: more) | No_values_read -> ()))
         | _ -> ())
    | _ -> ()
[@@decreases n]

(* {1 Figures} *)

let[@def] is_wanted_at (l : word list) (p : t) (x : wanted) : bool @ ghost = ghost_ (
  x.kind === word_at l p && x.gaps === word_at l (p + 1Z) && x.extra === word_at l (p + 2Z) && number_at l (p + 3Z) = words x.columns && 0Z <= words x.columns && Latest_laws.words_stand l (p + 4Z) x.columns)
let[@def] rec wanteds_here (l : word list) (p : t) (x : wanted list) : bool @ ghost = ghost_ (match x with [] -> true | c :: more -> is_wanted_at l p c && wanteds_here l (wanted_end l p) more)
let[@def] rec how_many_wanted (x : wanted list) : t = match x with [] -> 0Z | _ :: more -> 1Z + how_many_wanted more
let rec (wanteds_read_ @ total) (l : word list) (p : {p : t | 0Z <= p && p <= amount l}) (n : {n : t | 0Z <= n}) :
    {u : unit | match wanted_of n (rest_at l p) with
      | No_figures -> not (wanteds_stand l p n)
      | Figures (x, b) -> wanteds_stand l p n && how_many_wanted x = n && wanteds_here l p x && (let e = wanteds_end l p n in p <= e && e <= amount l && b === rest_at l e)} =
  let r = rest_at l p in wanted_of_def n r; wanteds_stand_def l p n; wanteds_end_def l p n; how_many_wanted_def []; wanteds_here_def l p []; wanted_end_def l p; is_length_def l (p + 3Z); step l p; step l (p + 1Z); step l (p + 2Z); step l (p + 3Z); word_is l (p + 3Z);
  if n = 0Z then () else match r with
    | kind :: gaps :: extra :: Word (Some k) :: rest when 0Z <= k -> Latest_laws.split_is l (p + 4Z) k;
      (match Latest_spec.split k rest with
       | Latest_spec.Short -> ()
       | Latest_spec.Split (a, b) -> wanteds_read_ l (p + 4Z + k) (n - 1Z);
         (match wanted_of (n - 1Z) b with Figures (more, _) -> let c = { kind; gaps; extra; columns = a } in is_wanted_at_def l p c; how_many_wanted_def (c :: more); wanteds_here_def l p (c :: more) | No_figures -> ()))
    | _ -> ()
[@@decreases n]

(* {1 The whole question} *)

let rec (odd_is @ total) (l : word list) (p : {p : t | 0Z <= p}) : {u : unit | some_odd (rest_at l p) === some_strange l p} =
  some_odd_def (rest_at l p); some_strange_def l p; step l p; word_is l p; if p < amount l then odd_is l (p + 1Z) else ()
[@@decreases if p < amount l then amount l - p else 0Z]

(* What was read of a question that can be read. *)
let[@def] is_read_as (l : word list) (q : engine) : bool @ ghost = ghost_ (
  columns_here l 1Z 11Z q.columns_ && how_many_columns q.columns_ = number_at l 6Z
  && named_here l 1Z (names_at l) q.names_ && (number_at l 2Z = 0Z || how_many_named q.names_ = number_at l 7Z) && (number_at l 2Z <> 0Z || q.names_ === [])
  && lists_here l (lists_at l) q.lists_ && layers_here l (layers_at l) q.values_ && how_many_layers q.values_ = number_at l 8Z
  && wanteds_here l (wanteds_at l) q.wanted_ && how_many_wanted q.wanted_ = number_at l 9Z && table_here l (patterns_at l) q.table && how_many_patterns q.table = number_at l 10Z)
let[@def] lengths_right (l : word list) : bool = is_length l 6Z && is_length l 7Z && is_length l 8Z && is_length l 9Z && is_length l 10Z
let[@def] counts_in (l : word list) : counts = { some_c = number_at l 6Z; some_n = number_at l 7Z; some_v = number_at l 8Z; some_f = number_at l 9Z; some_p = number_at l 10Z }
let (engine_read @ total) (l : {l : word list | 11Z <= amount l && 0Z <= number_at l 2Z && lengths_right l}) :
    {u : unit | match engine_of (number_at l 2Z) (counts_in l) (rest_at l 11Z) with None -> not (parts_stand l) | Some q -> parts_stand l && is_read_as l q} =
  let w = number_at l 2Z in let k = counts_in l in counts_in_def l; lengths_right_def l; engine_of_def w k (rest_at l 11Z); parts_stand_def l; is_length_def l 6Z; is_length_def l 7Z; is_length_def l 8Z; is_length_def l 9Z; is_length_def l 10Z;
  names_at_def l; all_names_there_def l; lists_at_def l; layers_at_def l; wanteds_at_def l; patterns_at_def l;
  columns_read_ l 11Z (number_at l 6Z);
  match columns_of w k.some_c (rest_at l 11Z) with
  | No_columns -> ()
  | Columns (columns_, b) ->
    let n = if w = 0Z then 0Z else number_at l 7Z in named_read_ l (names_at l) n; let _ : {u : unit | n * w = number_at l 7Z * w} = () in named_of_def w 0Z b;
    (match named_of w n b with
     | No_named -> ()
     | Named (names_, b) ->
       lists_read_ l (lists_at l);
       (match lists_of b with
        | No_lists_read -> ()
        | Lists_read (lists_, b) ->
          layers_read_ l (layers_at l) (number_at l 8Z);
          (match layers_of k.some_v b with
           | No_values_read -> ()
           | Values_read (values_, b) ->
             wanteds_read_ l (wanteds_at l) (number_at l 9Z);
             (match wanted_of k.some_f b with
              | No_figures -> ()
              | Figures (wanted_, b) ->
                table_read l (patterns_at l) (number_at l 10Z);
                (match Pattern_spec.table_of k.some_p b with
                 | Pattern_spec.No_table -> ()
                 | Pattern_spec.Table (table, b) ->
                   let e = table_end l (patterns_at l) (number_at l 10Z) in amount_rest l e; amount_def b; (match b with [] -> () | _ :: more -> amount_up more);
                   is_read_as_def l { columns_; names_; lists_; values_; wanted_; table })))))
