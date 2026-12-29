(* Which lines of a join met no line of a table. Each further table has a column of its own, its mark, with a value on every line. Of the lines of [left]
   those with a value in every mark are the lines of [inner], in the same order. Absent tables have no mark. *)
open Bigint
open Basic_spec
open Join_spec

let[@def] gives (m : letters) (g : gift) : bool = match value_in m g.names g.given with None -> false | Some _ -> true
let[@def] rec met (m : letters) (l : gift list) : bool = match l with [] -> false | g :: rest -> gives m g || met m rest
let[@def] rec all_met (marks : letters list) (l : gift list) : bool = match marks with [] -> true | m :: rest -> met m l && all_met rest l
let[@def] rec kept (marks : letters list) (ways : gift list list) (more : gift list list) : gift list list =
  match ways with [] -> more | w :: rest -> if all_met marks w then w :: kept marks rest more else kept marks rest more

(* A value in the answer is there exactly when one of the tables gives one. *)
let rec (chosen_met @ total) (latest : bool) (m : letters) (l : gift list) : {u : unit | met m l === (match chosen latest m l with None -> false | Some _ -> true)} =
  met_def m l; chosen_def latest m l; match l with [] -> () | g :: rest -> gives_def m g; chosen_met latest m rest

(* {1 What is asked of the marks} *)

let[@def] rec none_has (marks : letters list) (names : letters list) : bool = match marks with [] -> true | m :: rest -> not (has_text m names) && none_has rest names
let[@def] rec on_each_line (m : letters) (names : letters list) (l : table_line list) : bool =
  match l with [] -> true | x :: rest -> (match value_in m names x.values with None -> false | Some _ -> true) && on_each_line m names rest
let[@def] rec in_no_table (m : letters) (tables : table option list) : bool =
  match tables with [] -> true | None :: rest -> in_no_table m rest | Some t :: rest -> not (has_text m t.columns) && in_no_table m rest
let[@def] rec marked (marks : letters list) (tables : table option list) : bool =
  match tables with
  | [] -> (match marks with [] -> true | _ -> false)
  | None :: rest -> marked marks rest
  | Some t :: rest -> (match marks with [] -> false | m :: later -> on_each_line m t.columns t.lines && in_no_table m rest && none_has later t.columns && marked later rest)

(* {1 The proof} *)

let rec (not_given @ total) (m : letters) (names : letters list) (given : letters option list) : {u : unit | has_text m names || value_in m names given === None} =
  has_text_def m names; value_in_def m names given; match names, given with _ :: n, _ :: g -> not_given m n g | _ -> ()
let rec (skip_one @ total) (marks : letters list) (g : gift) (w : gift list) : {u : unit | not (none_has marks g.names) || (all_met marks (g :: w) === all_met marks w)} =
  none_has_def marks g.names; all_met_def marks (g :: w); all_met_def marks w;
  match marks with [] -> () | m :: rest -> met_def m (g :: w); gives_def m g; not_given m g.names g.given; skip_one rest g w
let rec (found_marked @ total) (m : letters) (names : letters list) (key : letters option) (l : {l : table_line list | on_each_line m names l}) : {u : unit | on_each_line m names (with_key key l)} =
  on_each_line_def m names l; with_key_def key l;
  match l with [] -> on_each_line_def m names (with_key key l) | x :: rest -> found_marked m names key rest; on_each_line_def m names (x :: with_key key rest)

let[@def] rec none_meets (m : letters) (ways : gift list list) : bool = match ways with [] -> true | w :: rest -> not (met m w) && none_meets m rest
let rec (none_one @ total) (m : letters) (g : {g : gift | not (has_text m g.names)}) (ways : {l : gift list list | none_meets m l}) (more : {l : gift list list | none_meets m l}) : {u : unit | none_meets m (one_before g ways more)} =
  none_meets_def m ways; one_before_def g ways more;
  match ways with [] -> () | w :: rest -> none_one m g rest more; none_meets_def m ((g :: w) :: one_before g rest more); met_def m (g :: w); gives_def m g; not_given m g.names g.given
let rec (none_each @ total) (m : letters) (names : {n : letters list | not (has_text m n)}) (found : table_line list) (ways : {l : gift list list | none_meets m l}) : {u : unit | none_meets m (each_before names found ways)} =
  each_before_def names found ways; none_meets_def m [];
  match found with [] -> () | x :: rest -> none_each m names rest ways; none_one m { names; given = x.values } ways (each_before names rest ways)
let rec (none_after @ total) (m : letters) (outer : bool) (key : letters option) (tables : {l : table option list | in_no_table m l}) : {u : unit | none_meets m (ways outer key tables)} =
  in_no_table_def m tables; ways_def outer key tables; none_meets_def m []; none_meets_def m [ [] ]; met_def m [];
  match tables with
  | [] -> ()
  | None :: rest -> none_after m outer key rest
  | Some t :: rest -> none_after m outer key rest; (match with_key key t.lines with [] -> () | x :: more -> none_each m t.columns (x :: more) (ways outer key rest))
let rec (none_kept @ total) (m : letters) (later : letters list) (ways : {l : gift list list | none_meets m l}) : {u : unit | kept (m :: later) ways [] === []} =
  none_meets_def m ways; kept_def (m :: later) ways []; match ways with [] -> () | w :: rest -> all_met_def (m :: later) w; none_kept m later rest

let rec (kept_one @ total) (m : letters) (later : letters list) (g : {g : gift | gives m g && none_has later g.names}) (ways : gift list list) (more : gift list list) :
    {u : unit | kept (m :: later) (one_before g ways more) [] === one_before g (kept later ways []) (kept (m :: later) more [])} =
  one_before_def g ways more; kept_def later ways []; one_before_def g (kept later ways []) (kept (m :: later) more []);
  match ways with
  | [] -> ()
  | w :: rest ->
    kept_one m later g rest more; kept_def (m :: later) ((g :: w) :: one_before g rest more) []; all_met_def (m :: later) (g :: w); met_def m (g :: w); skip_one later g w;
    one_before_def g (w :: kept later rest []) (kept (m :: later) more [])
let rec (kept_each @ total) (m : letters) (later : letters list) (names : {n : letters list | none_has later n}) (found : {l : table_line list | on_each_line m names l}) (ways : gift list list) :
    {u : unit | kept (m :: later) (each_before names found ways) [] === each_before names found (kept later ways [])} =
  each_before_def names found ways; each_before_def names found (kept later ways []); on_each_line_def m names found; kept_def (m :: later) [] [];
  match found with [] -> () | x :: rest -> let g = { names; given = x.values } in gives_def m g; kept_each m later names rest ways; kept_one m later g ways (each_before names rest ways)
let rec (ways_kept @ total) (marks : letters list) (key : letters option) (tables : {l : table option list | marked marks l}) : {u : unit | kept marks (ways true key tables) [] === ways false key tables} =
  marked_def marks tables; ways_def true key tables; ways_def false key tables;
  match tables with
  | [] -> kept_def marks [ [] ] []; kept_def marks [] []; all_met_def marks []
  | None :: rest -> ways_kept marks key rest
  | Some t :: rest ->
    (match marks with
     | [] -> ()
     | m :: later ->
       ways_kept later key rest; found_marked m t.columns key t.lines;
       (match with_key key t.lines with [] -> none_after m true key rest; none_kept m later (ways true key rest) | x :: more -> kept_each m later t.columns (x :: more) (ways true key rest)))

(* {1 The lines of the answer} *)

let[@def] rec kept_rows (marks : letters list) (l : row list) : row list = match l with [] -> [] | r :: rest -> if all_met marks r.gifts then r :: kept_rows marks rest else kept_rows marks rest
let rec (kept_with @ total) (marks : letters list) (key : letters option) (g : {g : gift | none_has marks g.names}) (ways : gift list list) (more : row list) :
    {u : unit | kept_rows marks (rows_with key g ways more) === rows_with key g (kept marks ways []) (kept_rows marks more)} =
  rows_with_def key g ways more; kept_def marks ways []; rows_with_def key g (kept marks ways []) (kept_rows marks more);
  match ways with
  | [] -> ()
  | w :: rest -> kept_with marks key g rest more; skip_one marks g w; kept_rows_def marks ({ of_key = key; gifts = g :: w } :: rows_with key g rest more); rows_with_def key g (w :: kept marks rest []) (kept_rows marks more)
let rec (left_is_inner @ total) (marks : letters list) (columns : {c : letters list | none_has marks c}) (first : table_line list) (tables : {l : table option list | marked marks l}) :
    {u : unit | kept_rows marks (all_rows true columns first tables) === all_rows false columns first tables} =
  all_rows_def true columns first tables; all_rows_def false columns first tables; kept_rows_def marks [];
  match first with
  | [] -> ()
  | x :: rest -> left_is_inner marks columns rest tables; ways_kept marks x.key tables; kept_with marks x.key { names = columns; given = x.values } (ways true x.key tables) (all_rows true columns rest tables)

(* {1 In the words of the second statement} *)

let (left_and_inner @ total) (marks : letters list) (first : {t : table | none_has marks t.columns}) (tables : {l : table option list | marked marks l}) :
    {u : unit | kept_rows marks (Plain_join.lines_after true first tables) === Plain_join.lines_after false first tables} =
  Join_laws.after_told true first tables; Join_laws.after_told false first tables; left_is_inner marks first.columns first.lines tables
let (mark_seen @ total) (latest : bool) (m : letters) (l : gift list) :
    {u : unit | met m l === (match (if latest then Plain_join.last_one (Plain_join.known_values m l) else Plain_join.first_of_all (Plain_join.known_values m l)) with None -> false | Some _ -> true)} =
  chosen_met latest m l; Join_laws.chosen_is latest m l

(* {1 A table with a mark}  One column more in front, with the same value on each line. *)

let[@def] rec lines_marked (v : letters) (l : table_line list) : table_line list = match l with [] -> [] | x :: rest -> { key = x.key; values = Some v :: x.values } :: lines_marked v rest
let[@def] with_mark (m : letters) (v : letters) (t : table) : table = { columns = m :: t.columns; lines = lines_marked v t.lines }
let rec (each_marked @ total) (m : letters) (v : letters) (names : letters list) (l : table_line list) : {u : unit | on_each_line m (m :: names) (lines_marked v l)} =
  lines_marked_def v l; on_each_line_def m (m :: names) (lines_marked v l);
  match l with [] -> () | x :: rest -> value_in_def m (m :: names) (Some v :: x.values); Join_laws.same_text_is m m; each_marked m v names rest
let (one_table_more @ total) (m : letters) (v : letters) (t : table) (later : {l : letters list | none_has l (m :: t.columns)}) (rest : {l : table option list | in_no_table m l && marked later l}) :
    {u : unit | marked (m :: later) (Some (with_mark m v t) :: rest)} =
  with_mark_def m v t; each_marked m v t.columns t.lines; marked_def (m :: later) (Some (with_mark m v t) :: rest)
