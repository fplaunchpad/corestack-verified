(* What engine_of reads from a line is the question that the line writes: nothing is left out, changed or put in, and it has a row and a name for each watershed. *)
open Bigint
open Word_spec
open Cell_spec
open Pattern_spec
open Layers_spec
open Reduce_spec
open Engine_spec
open Asked_plain

(* {1 Reading} *)

let rec (split_whole @ total) (n : t) (l : word list) : {u : unit | match Latest_spec.split n l with Latest_spec.Short -> true | Latest_spec.Split (a, b) -> l === laid_before a b && long a = (if n <= 0Z then 0Z else n)} =
  Latest_spec.split_def n l; if n <= 0Z then begin laid_before_def [] l; let e : word list = [] in long_def e end
  else match l with [] -> () | w :: more -> split_whole (n - 1Z) more; (match Latest_spec.split (n - 1Z) more with Latest_spec.Short -> () | Latest_spec.Split (a, b) -> laid_before_def (w :: a) b; long_def (w :: a))
[@@decreases if n <= 0Z then 0Z else n]
(* Cells that can be in a question say both of their words. *)
let[@def] rec all_told (l : cell list) : bool = match l with [] -> true | c :: more -> 0Z <= c.why && all_told more
let[@def] rec rows_told (l : cell list list) : bool = match l with [] -> true | r :: more -> all_told r && rows_told more
let[@def] rec columns_told (l : column list) : bool = match l with [] -> true | c :: more -> rows_told c.rows_ && columns_told more
let rec (never_below @ total) (l : word list) : {u : unit | 0Z <= long l} = long_def l; match l with [] -> () | _ :: more -> never_below more
let rec (cells_whole @ total) (n : t) (a : {a : word list | 0Z <= n && long a = 2Z * n}) (rest : word list) : {u : unit | not (all_told (cells_of a)) || write_cells (cells_of a) rest === laid_before a rest} =
  long_def a; cells_of_def a; laid_before_def a rest; write_cells_def (cells_of a) rest; all_told_def (cells_of a);
  match a with
  | [] -> ()
  | v :: b -> long_def b; laid_before_def b rest; (match b with [] -> () | w :: more -> cell_of_def v w; never_below more; cells_whole (n - 1Z) more rest)
[@@decreases if n <= 0Z then 0Z else n]
let rec (rows_whole @ total) (n : t) (years : {y : t | 0Z <= y}) (l : word list) : {u : unit | match rows_of n years l with No_rows -> true | Rows (x, b) -> not (rows_told x) || l === write_rows x b} =
  rows_of_def n years l;
  if n <= 0Z then write_rows_def [] l
  else begin split_whole (2Z * years) l; match Latest_spec.split (2Z * years) l with
    | Latest_spec.Short -> ()
    | Latest_spec.Split (a, b) -> rows_whole (n - 1Z) years b;
      (match rows_of (n - 1Z) years b with No_rows -> () | Rows (more, c) -> let x = cells_of a :: more in rows_told_def x; write_rows_def x c; cells_whole years a b) end
[@@decreases if n <= 0Z then 0Z else n]
let rec (columns_whole @ total) (w : t) (n : t) (l : word list) : {u : unit | match columns_of w n l with No_columns -> true | Columns (x, b) -> long x = (if n <= 0Z then 0Z else n) && (not (columns_told x) || l === write_columns x b)} =
  columns_of_def w n l; let none : column list = [] in long_def none;
  if n <= 0Z then write_columns_def [] l
  else match l with
    | Word (Some years) :: rest when 0Z <= years -> rows_whole w years rest;
      (match rows_of w years rest with
       | No_rows -> ()
       | Rows (rows_, b) -> columns_whole w (n - 1Z) b; (match columns_of w (n - 1Z) b with No_columns -> () | Columns (more, c) -> let x = { years; rows_ } :: more in columns_told_def x; long_def x; write_columns_def x c))
    | _ -> ()
[@@decreases if n <= 0Z then 0Z else n]
let rec (names_whole @ total) (n : t) (l : word list) : {u : unit | match Names_spec.names_of n l with Names_spec.No_names -> true | Names_spec.Names (x, b) -> l === write_names x b} =
  Names_spec.names_of_def n l;
  if n <= 0Z then write_names_def [] l
  else match l with
    | Word (Some there) :: w :: rest ->
      if there = 0Z then begin names_whole (n - 1Z) rest; match Names_spec.names_of (n - 1Z) rest with Names_spec.Names (a, b) -> write_names_def (Names_spec.Unnamed w :: a) b | Names_spec.No_names -> () end
      else (match w with
        | Word (Some k) when there = 1Z && 0Z <= k -> split_whole k rest;
          (match Latest_spec.split k rest with
           | Latest_spec.Short -> ()
           | Latest_spec.Split (a, rest) -> names_whole (n - 1Z) rest; (match Names_spec.names_of (n - 1Z) rest with Names_spec.Names (more, b) -> write_names_def (Names_spec.Text a :: more) b | Names_spec.No_names -> ()))
        | _ -> ())
    | _ -> ()
[@@decreases if n <= 0Z then 0Z else n]
let rec (named_whole @ total) (w : t) (n : t) (l : word list) : {u : unit | match named_of w n l with No_named -> true | Named (x, b) -> l === write_named x b} =
  named_of_def w n l;
  if n <= 0Z then write_named_def [] l
  else begin names_whole w l; match Names_spec.names_of w l with Names_spec.No_names -> () | Names_spec.Names (a, b) -> named_whole w (n - 1Z) b; (match named_of w (n - 1Z) b with No_named -> () | Named (more, c) -> write_named_def (a :: more) c) end
[@@decreases if n <= 0Z then 0Z else n]
let rec (list_lines_whole @ total) (n : {n : t | 0Z <= n}) (l : word list) : {u : unit | match list_lines_of n l with No_list_lines -> true | List_lines (x, b) -> l === write_list_lines x b && long x = n} =
  list_lines_of_def n l; let none : list_line list = [] in long_def none;
  if n <= 0Z then write_list_lines_def [] l
  else match l with
    | watershed :: Word None :: rest -> list_lines_whole (n - 1Z) rest; (match list_lines_of (n - 1Z) rest with No_list_lines -> () | List_lines (more, b) -> let x = { watershed; bag = Blank } :: more in long_def x; write_list_lines_def x b)
    | watershed :: Word (Some k) :: rest when 0Z <= k -> split_whole k rest;
      (match Latest_spec.split k rest with
       | Latest_spec.Short -> ()
       | Latest_spec.Split (a, b) -> list_lines_whole (n - 1Z) b; (match list_lines_of (n - 1Z) b with No_list_lines -> () | List_lines (more, c) -> let x = { watershed; bag = Full a } :: more in long_def x; write_list_lines_def x c))
    | _ -> ()
[@@decreases n]
let (lists_whole @ total) (l : word list) : {u : unit | match lists_of l with No_lists_read -> true | Lists_read (x, b) -> l === write_lists x b} =
  lists_of_def l;
  match l with
  | Word (Some there) :: rest ->
    if there = 0Z then write_lists_def No_lists rest
    else (match rest with Word (Some n) :: rest when there = 1Z && 0Z <= n -> list_lines_whole n rest; (match list_lines_of n rest with No_list_lines -> () | List_lines (a, b) -> write_lists_def (Lists a) b) | _ -> ())
  | _ -> ()
let rec (amounts_whole @ total) (n : {n : t | 0Z <= n}) (l : word list) : {u : unit | match value_lines_of n l with No_value_lines -> true | Value_lines (x, b) -> l === write_amounts x b && long x = n} =
  value_lines_of_def n l; let none : value_line list = [] in long_def none;
  if n <= 0Z then write_amounts_def [] l
  else match l with
    | village :: amount :: rest -> amounts_whole (n - 1Z) rest; (match value_lines_of (n - 1Z) rest with No_value_lines -> () | Value_lines (more, b) -> let x = { village; amount } :: more in long_def x; write_amounts_def x b)
    | _ -> ()
[@@decreases n]
let rec (layers_whole @ total) (n : t) (l : word list) : {u : unit | match layers_of n l with No_values_read -> true | Values_read (x, b) -> l === write_layers x b && long x = (if n <= 0Z then 0Z else n)} =
  layers_of_def n l; let none : values list = [] in long_def none;
  if n <= 0Z then write_layers_def [] l
  else match l with
    | Word (Some there) :: rest ->
      if there = 0Z then begin layers_whole (n - 1Z) rest; match layers_of (n - 1Z) rest with No_values_read -> () | Values_read (more, b) -> long_def (No_layer :: more); write_layers_def (No_layer :: more) b end
      else (match rest with
        | Word (Some k) :: rest when there = 1Z && 0Z <= k -> amounts_whole k rest;
          (match value_lines_of k rest with
           | No_value_lines -> ()
           | Value_lines (a, b) -> layers_whole (n - 1Z) b; (match layers_of (n - 1Z) b with No_values_read -> () | Values_read (more, c) -> long_def (Layer a :: more); write_layers_def (Layer a :: more) c))
        | _ -> ())
    | _ -> ()
[@@decreases if n <= 0Z then 0Z else n]
let rec (wanted_whole @ total) (n : t) (l : word list) : {u : unit | match wanted_of n l with No_figures -> true | Figures (x, b) -> l === write_wanted x b && long x = (if n <= 0Z then 0Z else n)} =
  wanted_of_def n l; let none : wanted list = [] in long_def none;
  if n <= 0Z then write_wanted_def [] l
  else match l with
    | kind :: gaps :: extra :: Word (Some k) :: rest when 0Z <= k -> split_whole k rest;
      (match Latest_spec.split k rest with
       | Latest_spec.Short -> ()
       | Latest_spec.Split (a, b) -> wanted_whole (n - 1Z) b; (match wanted_of (n - 1Z) b with No_figures -> () | Figures (more, c) -> long_def ({ kind; gaps; extra; columns = a } :: more); write_wanted_def ({ kind; gaps; extra; columns = a } :: more) c))
    | _ -> ()
[@@decreases if n <= 0Z then 0Z else n]
let rec (conditions_whole @ total) (n : {n : t | 0Z <= n}) (l : word list) : {u : unit | match conditions_of n l with No_conditions -> true | Conditions (x, b) -> l === write_conditions x b && long x = n} =
  conditions_of_def n l; let none : condition list = [] in long_def none;
  if n <= 0Z then write_conditions_def [] l
  else match l with
    | figure_ :: op :: up_ :: down_ :: rest -> conditions_whole (n - 1Z) rest; (match conditions_of (n - 1Z) rest with No_conditions -> () | Conditions (a, b) -> let x = { figure_; op; up_; down_ } :: a in long_def x; write_conditions_def x b)
    | _ -> ()
[@@decreases n]
let rec (table_whole @ total) (n : t) (l : word list) : {u : unit | match table_of n l with No_table -> true | Table (x, b) -> l === write_table x b && long x = (if n <= 0Z then 0Z else n)} =
  table_of_def n l; let none : pattern list = [] in long_def none;
  if n <= 0Z then write_table_def [] l
  else match l with
    | counted :: Word (Some m) :: rest when 0Z <= m -> conditions_whole m rest;
      (match conditions_of m rest with
       | No_conditions -> ()
       | Conditions (conditions, b) -> table_whole (n - 1Z) b; (match table_of (n - 1Z) b with No_table -> () | Table (more, c) -> long_def ({ counted; conditions } :: more); write_table_def ({ counted; conditions } :: more) c))
    | _ -> ()
[@@decreases if n <= 0Z then 0Z else n]
let[@def transparent] up_from (n : t) : t = if n <= 0Z then 0Z else n
let (engine_whole @ total) (w : t) (k : counts) (l : word list) : {u : unit | match engine_of w k l with None -> true | Some q -> long q.columns_ = up_from k.some_c && long q.values_ = up_from k.some_v && long q.wanted_ = up_from k.some_f && long q.table = up_from k.some_p && (not (columns_told q.columns_) || l === write_question q)} =
  engine_of_def w k l; columns_whole w k.some_c l;
  match columns_of w k.some_c l with
  | No_columns -> ()
  | Columns (columns_, l) -> let n = if w = 0Z then 0Z else k.some_n in named_whole w n l;
    (match named_of w n l with
     | No_named -> ()
     | Named (names_, l) -> lists_whole l;
       (match lists_of l with
        | No_lists_read -> ()
        | Lists_read (lists_, l) -> layers_whole k.some_v l;
          (match layers_of k.some_v l with
           | No_values_read -> ()
           | Values_read (values_, l) -> wanted_whole k.some_f l;
             (match wanted_of k.some_f l with
              | No_figures -> ()
              | Figures (wanted_, l) -> table_whole k.some_p l; (match table_of k.some_p l with Table (table, []) -> write_question_def { columns_; names_; lists_; values_; wanted_; table } | _ -> ())))))

(* Cells in their range say both words. *)
let rec (fit_told @ total) (low : t) (high : t) (l : {l : cell list | are_cells low high l}) : {u : unit | all_told l} = are_cells_def low high l; all_told_def l; match l with [] -> () | c :: more -> is_cell_def low high c; fit_told low high more
let rec (rows_fit_told @ total) (low : t) (l : {l : cell list list | rows_fit low l}) : {u : unit | rows_told l} = rows_fit_def low l; rows_told_def l; match l with [] -> () | r :: more -> fit_told low 100_000_000_000_000Z r; rows_fit_told low more
let rec (columns_fit_told @ total) (f : wanted list) (i : t) (l : {l : column list | columns_fit f i l}) : {u : unit | columns_told l} =
  columns_fit_def f i l; columns_told_def l; match l with [] -> () | c :: more -> rows_fit_told (if is_second i f then 0Z else -100_000_000_000_000Z) c.rows_; columns_fit_told f (i + 1Z) more

(* {1 The shape of what is read}  [w] rows in each column, each as long as the column says, and [w] names in each column of names. *)

let rec (cells_long @ total) (y : t) (a : {a : word list | 0Z <= y && long a = 2Z * y}) : {u : unit | long (cells_of a) = y} =
  long_def a; cells_of_def a; long_def (cells_of a); match a with [] -> () | _ :: b -> long_def b; (match b with [] -> () | _ :: more -> never_below more; cells_long (y - 1Z) more)
[@@decreases if y <= 0Z then 0Z else y]
let rec (rows_shaped @ total) (n : {n : t | 0Z <= n}) (years : {y : t | 0Z <= y}) (l : word list) : {u : unit | match rows_of n years l with No_rows -> true | Rows (x, _) -> long x = n && rows_as_long years x} =
  rows_of_def n years l; let none : cell list list = [] in long_def none; rows_as_long_def years none;
  if n <= 0Z then () else begin split_whole (2Z * years) l; match Latest_spec.split (2Z * years) l with
    | Latest_spec.Short -> ()
    | Latest_spec.Split (a, b) -> cells_long years a; rows_shaped (n - 1Z) years b; (match rows_of (n - 1Z) years b with No_rows -> () | Rows (more, _) -> let x = cells_of a :: more in long_def x; rows_as_long_def years x) end
[@@decreases n]
let rec (columns_shaped @ total) (w : {w : t | 0Z <= w}) (n : t) (l : word list) : {u : unit | match columns_of w n l with No_columns -> true | Columns (x, _) -> columns_for w x} =
  columns_of_def w n l; columns_for_def w [];
  if n <= 0Z then () else match l with
    | Word (Some years) :: rest when 0Z <= years -> rows_shaped w years rest;
      (match rows_of w years rest with No_rows -> () | Rows (rows_, b) -> columns_shaped w (n - 1Z) b; (match columns_of w (n - 1Z) b with No_columns -> () | Columns (more, _) -> columns_for_def w ({ years; rows_ } :: more)))
    | _ -> ()
[@@decreases if n <= 0Z then 0Z else n]
let rec (names_shaped @ total) (n : {n : t | 0Z <= n}) (l : word list) : {u : unit | match Names_spec.names_of n l with Names_spec.No_names -> true | Names_spec.Names (x, _) -> long x = n} =
  Names_spec.names_of_def n l; let none : Names_spec.name list = [] in long_def none;
  if n <= 0Z then () else match l with
    | Word (Some there) :: w :: rest ->
      if there = 0Z then begin names_shaped (n - 1Z) rest; match Names_spec.names_of (n - 1Z) rest with Names_spec.Names (a, _) -> long_def (Names_spec.Unnamed w :: a) | Names_spec.No_names -> () end
      else (match w with
        | Word (Some k) when there = 1Z && 0Z <= k ->
          (match Latest_spec.split k rest with
           | Latest_spec.Short -> ()
           | Latest_spec.Split (a, rest) -> names_shaped (n - 1Z) rest; (match Names_spec.names_of (n - 1Z) rest with Names_spec.Names (more, _) -> long_def (Names_spec.Text a :: more) | Names_spec.No_names -> ()))
        | _ -> ())
    | _ -> ()
[@@decreases n]
let rec (named_shaped @ total) (w : {w : t | 0Z <= w}) (n : t) (l : word list) : {u : unit | match named_of w n l with No_named -> true | Named (x, _) -> named_for w x && long x = up_from n} =
  named_of_def w n l; let none : Names_spec.name list list = [] in long_def none; named_for_def w none;
  if n <= 0Z then () else begin names_shaped w l; match Names_spec.names_of w l with
    | Names_spec.No_names -> ()
    | Names_spec.Names (a, b) -> named_shaped w (n - 1Z) b; (match named_of w (n - 1Z) b with No_named -> () | Named (more, _) -> let x = a :: more in long_def x; named_for_def w x) end
[@@decreases if n <= 0Z then 0Z else n]
let (engine_shaped @ total) (w : {w : t | 0Z <= w}) (k : counts) (l : word list) : {u : unit | match engine_of w k l with None -> true | Some q -> is_shaped w q && long q.names_ = (if w = 0Z then 0Z else up_from k.some_n)} =
  engine_of_def w k l; columns_shaped w k.some_c l; (match engine_of w k l with None -> () | Some q -> is_shaped_def w q);
  match columns_of w k.some_c l with No_columns -> () | Columns (_, l) -> named_shaped w (if w = 0Z then 0Z else k.some_n) l

(* An answered line is the question that is read from it, word for word, and this question has the shape of a tehsil of so many watersheds. *)
let (line_is_question @ total) (l : word list) (a : {a : t option list | Close_laws.is_answered l a}) (x : {x : Figure_plain.asked | Figure_plain.is_asked l x}) :
    {u : unit | match l with _ :: _ :: _ :: _ :: _ :: _ :: Word (Some c) :: Word (Some n) :: Word (Some v) :: Word (Some f) :: Word (Some p) :: rest ->
      let q = x.Figure_plain.q in let w = x.Figure_plain.w in rest === write_question q && is_shaped w q && long q.columns_ = c && (w = 0Z || long q.names_ = n) && long q.values_ = v && long q.wanted_ = f && long q.table = p
    | _ -> false} =
  Close_laws.is_answered_def l a; Figure_plain.is_asked_def l x; Rule_laws.reply_is_right l; let r = Question_spec.reply l in Rule_laws.one_answer l a r; Plain.gives_def a 0Z 0Z; Plain.out_def a 0Z; refuse_def 2Z; refuse_def 11Z; refuse_def 12Z; refuse_def 13Z; Question_spec.reply_def l; engine_reply_def l;
  match l with
  | _ :: _ :: Word (Some w) :: Word (Some _) :: Word (Some _) :: Word (Some _) :: Word (Some some_c) :: Word (Some some_n) :: Word (Some some_v) :: Word (Some some_f) :: Word (Some some_p) :: rest ->
    let q = x.Figure_plain.q in number_def (Word (Some w)); let k = { some_c; some_n; some_v; some_f; some_p } in is_from_to_def 0Z (Word (Some w)) 100_000Z; engine_whole w k rest; (if 0Z <= w then engine_shaped w k rest else ()); right_ranges_def q; if right_ranges q then columns_fit_told q.wanted_ 1Z q.columns_ else ()
  | _ -> ()
