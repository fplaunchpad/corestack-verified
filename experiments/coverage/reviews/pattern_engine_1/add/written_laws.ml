(* Every question that is written out is read, and as itself. With [line_is_question] a line is a question exactly when it is one that is written out. *)
open Bigint
open Word_spec
open Cell_spec
open Pattern_spec
open Layers_spec
open Reduce_spec
open Engine_spec
open Asked_plain

let rec (long_up @ total) (l : ('a : immutable_data) list) : {u : unit | 0Z <= long l} = long_def l; match l with [] -> () | _ :: more -> long_up more
let rec (split_back @ total) (a : word list) (b : word list) : {u : unit | Latest_spec.split (long a) (laid_before a b) === Latest_spec.Split (a, b)} =
  long_def a; laid_before_def a b; Latest_spec.split_def (long a) (laid_before a b); match a with [] -> () | _ :: more -> long_up more; split_back more b
let rec (cells_back @ total) (r : cell list) (rest : word list) : {a : word list | write_cells r rest === laid_before a rest && cells_of a === r && long a = 2Z * long r} =
  ghost_ (write_cells_def r rest; long_def r);
  match r with
  | [] -> let a : word list = [] in ghost_ (laid_before_def a rest; cells_of_def a; long_def a); a
  | c :: more -> let b = cells_back more rest in let v = Word c.v in let w = Word (Some c.why) in let a = v :: w :: b in ghost_ (laid_before_def a rest; laid_before_def (w :: b) rest; cells_of_def a; cell_of_def v w; long_def a; long_def (w :: b)); a
let rec (rows_back @ total) (years : {y : t | 0Z <= y}) (x : {x : cell list list | rows_as_long years x}) (b : word list) : {u : unit | rows_of (long x) years (write_rows x b) === Rows (x, b)} =
  rows_as_long_def years x; long_def x; write_rows_def x b; rows_of_def (long x) years (write_rows x b);
  match x with [] -> () | r :: more -> long_up more; let rest = write_rows more b in let a = cells_back r rest in split_back a rest; rows_back years more b
let rec (columns_back @ total) (w : t) (x : {x : column list | columns_for w x}) (b : word list) : {u : unit | columns_of w (long x) (write_columns x b) === Columns (x, b)} =
  columns_for_def w x; long_def x; write_columns_def x b; columns_of_def w (long x) (write_columns x b); match x with [] -> () | c :: more -> long_up more; rows_back c.years c.rows_ (write_columns more b); columns_back w more b
let rec (names_back @ total) (x : Names_spec.name list) (b : word list) : {u : unit | Names_spec.names_of (long x) (write_names x b) === Names_spec.Names (x, b)} =
  long_def x; write_names_def x b; Names_spec.names_of_def (long x) (write_names x b);
  match x with [] -> () | n :: more -> long_up more; names_back more b; (match n with Names_spec.Unnamed _ -> () | Names_spec.Text a -> long_up a; split_back a (write_names more b))
let rec (named_back @ total) (w : t) (x : {x : Names_spec.name list list | named_for w x}) (b : word list) : {u : unit | named_of w (long x) (write_named x b) === Named (x, b)} =
  named_for_def w x; long_def x; write_named_def x b; named_of_def w (long x) (write_named x b); match x with [] -> () | n :: more -> long_up more; names_back n (write_named more b); named_back w more b
let rec (list_lines_back @ total) (x : list_line list) (b : word list) : {u : unit | list_lines_of (long x) (write_list_lines x b) === List_lines (x, b)} =
  long_def x; write_list_lines_def x b; list_lines_of_def (long x) (write_list_lines x b);
  match x with [] -> () | c :: more -> long_up more; list_lines_back more b; (match c.bag with Blank -> () | Full a -> long_up a; split_back a (write_list_lines more b))
let (lists_back @ total) (x : lists) (b : word list) : {u : unit | lists_of (write_lists x b) === Lists_read (x, b)} =
  write_lists_def x b; lists_of_def (write_lists x b); match x with No_lists -> () | Lists l -> long_up l; list_lines_back l b
let rec (amounts_back @ total) (x : value_line list) (b : word list) : {u : unit | value_lines_of (long x) (write_amounts x b) === Value_lines (x, b)} =
  long_def x; write_amounts_def x b; value_lines_of_def (long x) (write_amounts x b); match x with [] -> () | _ :: more -> long_up more; amounts_back more b
let rec (layers_back @ total) (x : values list) (b : word list) : {u : unit | layers_of (long x) (write_layers x b) === Values_read (x, b)} =
  long_def x; write_layers_def x b; layers_of_def (long x) (write_layers x b); match x with [] -> () | c :: more -> long_up more; layers_back more b; (match c with No_layer -> () | Layer l -> long_up l; amounts_back l (write_layers more b))
let rec (wanted_back @ total) (x : wanted list) (b : word list) : {u : unit | wanted_of (long x) (write_wanted x b) === Figures (x, b)} =
  long_def x; write_wanted_def x b; wanted_of_def (long x) (write_wanted x b); match x with [] -> () | f :: more -> long_up more; long_up f.columns; split_back f.columns (write_wanted more b); wanted_back more b
let rec (conditions_back @ total) (x : condition list) (b : word list) : {u : unit | conditions_of (long x) (write_conditions x b) === Conditions (x, b)} =
  long_def x; write_conditions_def x b; conditions_of_def (long x) (write_conditions x b); match x with [] -> () | _ :: more -> long_up more; conditions_back more b
let rec (table_back @ total) (x : pattern list) (b : word list) : {u : unit | table_of (long x) (write_table x b) === Table (x, b)} =
  long_def x; write_table_def x b; table_of_def (long x) (write_table x b); match x with [] -> () | p :: more -> long_up more; long_up p.conditions; conditions_back p.conditions (write_table more b); table_back more b
(* [n] is how many columns of names the line names: without a watershed it can be any number. *)
let (written_is_read @ total) (w : t) (q : {q : engine | is_shaped w q}) (n : {n : t | w = 0Z || n = long q.names_}) :
    {u : unit | engine_of w { some_c = long q.columns_; some_n = n; some_v = long q.values_; some_f = long q.wanted_; some_p = long q.table } (write_question q) === Some q} =
  let k = { some_c = long q.columns_; some_n = n; some_v = long q.values_; some_f = long q.wanted_; some_p = long q.table } in is_shaped_def w q; write_question_def q; engine_of_def w k (write_question q);
  let e = write_table q.table [] in let d = write_wanted q.wanted_ e in let c = write_layers q.values_ d in let b = write_lists q.lists_ c in let a = write_named q.names_ b in
  columns_back w q.columns_ a; long_def q.names_; (if w = 0Z then begin (match q.names_ with [] -> () | _ :: more -> long_up more); named_of_def w 0Z a; write_named_def q.names_ b end else named_back w q.names_ b); lists_back q.lists_ c; layers_back q.values_ d; wanted_back q.wanted_ e; table_back q.table []
