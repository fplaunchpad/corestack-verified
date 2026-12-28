(* The laws of [laws.ml] and [known_years.ml] for what [Program.run] returns. The same holds for [Program.run_text],
   whose [found] is a result of this kind for the rows of the text. *)
open Values
open Borrow_iarray
open Area_spec
open Tables
open Format
open Program

let[@def] rec figure_of (l : figure list) (i : int) : figure option = match l with [] -> None | f :: later -> if i = 0 then Some f else figure_of later (i - 1)
let[@def] rec line_of (l : Plain.line list) (i : int) : Plain.line option = match l with [] -> None | g :: later -> if i = 0 then Some g else line_of later (i - 1)

(* A result with the header and the rows that it belongs to. *)
type case = { job : job; rows : grid; sheet : sheet; input : input }

let[@def] is_case (a : case) : bool @ ghost = ghost_ (is_result a.job a.rows (Some a.sheet) (Some a.input))

(* Both programs give such a case, or no sheet. *)
let (case_of @ total) (j : job) (rows : grid) (r : {r : result | is_result j rows r.sheet r.input}) :
    {c : case option | match c with None -> r.sheet === None | Some a -> is_case a && a.job === j && a.rows === rows && r.sheet === Some a.sheet && r.input === Some a.input} @ ghost = ghost_ (
  is_result_def j rows r.sheet r.input;
  match r.sheet, r.input with
  | Some sheet, Some input -> let a = { job = j; rows; sheet; input } in is_case_def a; Some a
  | _ -> None)

let (sheet_of @ total) (a : {a : case | is_case a}) : {u : unit | accepted a.input && pixels_ok a.input && is_sheet a.input a.sheet && a.input.sheds = a.job.w && a.input.rows = a.job.h && a.input.cols = a.job.d} =
  is_case_def a; is_result_def a.job a.rows (Some a.sheet) (Some a.input); is_answer_def a.input (Some a.sheet); accepted_def a.input; is_input_def a.job a.rows a.input

let rec (column_at @ total) (x : input) (most : int) (l : {l : figure list | figures_ok (Iarray.length x.maps) most l}) (o : {o : column list | are_columns x l o}) (i : {i : int | 0 <= i}) (f : figure) (a : column)
    (there : {u : unit | Told.figure_at o i === Some a && figure_of l i === Some f}) : {u : unit | is_column x f a && figure_ok (Iarray.length x.maps) f} =
  figures_ok_def (Iarray.length x.maps) most l; are_columns_def x l o; Told.figure_at_def o i; figure_of_def l i;
  match l, o with _ :: l, _ :: o -> if i = 0 then () else column_at x (most - 1) l o (i - 1) f a () | _ -> ()

(* Any way to fill in the classes that are missing after step 1, for figure [i] of the table. *)
let (filled_in @ total) (a : {a : case | is_case a}) (b : {b : case | is_case b && Laws.alike a.input b.input}) (i : {i : int | 0 <= i}) (k : {k : int | 1 <= k && k <= a.job.w})
    (f : figure) (o : column) (p : {p : column | figure_of a.input.figures i === Some f && Told.figure_at a.sheet.columns i === Some o && Told.figure_at b.sheet.columns i === Some p})
    (more : ((m : int) -> (r : {r : int | 0 <= r && r < a.job.h}) -> (c : {c : int | 0 <= c && c < a.job.d}) ->
      {t : unit | known_class a.input m r c = -1_000_000 || known_class b.input m r c = known_class a.input m r c}) @ total) :
    {t : unit | let before = item o.area (k - 1) in let after = item p.area (k - 1) in let opened = item o.opened (k - 1) in
      (before = -1_000_000 && after = -1_000_000 && opened = -1_000_000)
      || (0 <= before && before <= after && Bigint.( <= ) (Bigint.of_int after) (Bigint.add (Bigint.of_int before) (Bigint.mul (Laws.weights f.terms) (Bigint.of_int opened)))
          && (match f.terms with [{ weight = 1; _ }] -> after - before <= opened | _ -> true))} =
  let x = a.input in let y = b.input in
  sheet_of a; sheet_of b; Laws.alike_def x y; is_sheet_def x a.sheet; is_sheet_def y b.sheet; accepted_def x; accepted_def y; table_ok_def x; table_ok_def y;
  column_at x 200 x.figures a.sheet.columns i f o (); column_at y 200 y.figures b.sheet.columns i f p ();
  is_column_def x f o; is_column_def y f p; Laws.figures_at x f o x.sheds k; Laws.figures_at y f p y.sheds k;
  Laws.filled_in x y f o p k (fun m r c -> more m r c)

(* The places [i] and [j] of a row exchanged, in the ids and on all maps. *)
let (exchanged @ total) (a : {a : case | is_case a}) (b : {b : case | is_case b && Laws.same_table a.input b.input && a.job.h = b.job.h && a.job.d = b.job.d && a.input.ground === b.input.ground})
    (row : {r : int | 0 <= r && r < a.job.h}) (i : {i : int | 0 <= i && i < a.job.d}) (j : {j : int | i < j && j < a.job.d})
    (ids : ((r : {r : int | 0 <= r && r < a.job.h}) -> (c : {c : int | 0 <= c && c < a.job.d}) -> {u : unit | cell b.input.ids r c = cell a.input.ids r (Laws.other row i j r c)}) @ total)
    (classes : ((m : int) -> (r : {r : int | 0 <= r && r < a.job.h}) -> (c : {c : int | 0 <= c && c < a.job.d}) -> {u : unit | known_class b.input m r c = known_class a.input m r (Laws.other row i j r c)}) @ total) :
    {u : unit | a.sheet === b.sheet} =
  sheet_of a; sheet_of b; Laws.exchanged a.input b.input row i j (fun r c -> ids r c) (fun m r c -> classes m r c) a.sheet b.sheet

(* Other classes where the id is 0. *)
let (outside @ total) (a : {a : case | is_case a}) (b : {b : case | is_case b && Laws.same_table a.input b.input && a.job.h = b.job.h && a.job.d = b.job.d && a.input.ground === b.input.ground && a.input.ids === b.input.ids})
    (classes : ((m : int) -> (r : {r : int | 0 <= r && r < a.job.h}) -> (c : {c : int | 0 <= c && c < a.job.d}) -> {u : unit | cell a.input.ids r c = 0 || known_class b.input m r c = known_class a.input m r c}) @ total) :
    {u : unit | a.sheet === b.sheet} =
  sheet_of a; sheet_of b; Laws.outside a.input b.input (fun m r c -> classes m r c) a.sheet b.sheet

(* One more pixel with the id 0 in every row. *)
let (wider @ total) (a : {a : case | is_case a}) (b : {b : case | is_case b && Laws.same_table a.input b.input && a.job.h = b.job.h && b.job.d = a.job.d + 1 && a.input.ground === b.input.ground})
    (ids : ((r : {r : int | 0 <= r && r < a.job.h}) -> (c : {c : int | 0 <= c && c <= a.job.d}) -> {u : unit | cell b.input.ids r c = (if c = a.job.d then 0 else cell a.input.ids r c)}) @ total)
    (classes : ((m : int) -> (r : {r : int | 0 <= r && r < a.job.h}) -> (c : {c : int | 0 <= c && c < a.job.d}) -> {u : unit | known_class b.input m r c = known_class a.input m r c}) @ total) :
    {u : unit | a.sheet === b.sheet} =
  sheet_of a; sheet_of b; Laws.wider a.input b.input (fun r c -> ids r c) (fun m r c -> classes m r c) a.sheet b.sheet

(* One more row of such pixels. *)
let (longer @ total) (a : {a : case | is_case a}) (b : {b : case | is_case b && Laws.same_table a.input b.input && b.job.h = a.job.h + 1 && a.job.d = b.job.d})
    (ground : ((r : {r : int | 0 <= r && r < a.job.h}) -> {u : unit | item a.input.ground r = item b.input.ground r}) @ total)
    (ids : ((r : {r : int | 0 <= r && r <= a.job.h}) -> (c : {c : int | 0 <= c && c < a.job.d}) -> {u : unit | cell b.input.ids r c = (if r = a.job.h then 0 else cell a.input.ids r c)}) @ total)
    (classes : ((m : int) -> (r : {r : int | 0 <= r && r < a.job.h}) -> (c : {c : int | 0 <= c && c < a.job.d}) -> {u : unit | known_class b.input m r c = known_class a.input m r c}) @ total) :
    {u : unit | a.sheet === b.sheet} =
  sheet_of a; sheet_of b; Laws.longer a.input b.input (fun r -> ground r) (fun r c -> ids r c) (fun m r c -> classes m r c) a.sheet b.sheet

(* {1 Entry 118 with every year known} *)

let rec (line_at @ total) (x : input) (k : int) (l : Plain.line list) (o : {o : column list | Plain.tell_all x k l o}) (i : {i : int | 0 <= i}) (g : Plain.line) (a : column)
    (there : {u : unit | line_of l i === Some g && Told.figure_at o i === Some a}) : {u : unit | Plain.tells x k g a} =
  Plain.tell_all_def x k l o; line_of_def l i; Told.figure_at_def o i;
  match l, o with _ :: l, _ :: o -> if i = 0 then () else line_at x k l o (i - 1) g a () | _ -> ()

(* Figure [i] is the intensity of the year on map [m], in a watershed with pixels that all have a class in all years. *)
let (all_known @ total) (a : {a : case | is_case a}) (last : int) (wanted : {l : int list | a.job.form === Entry (Intensity (last, l))}) (i : {i : int | 0 <= i}) (m : {m : int | 0 <= m && m < last - 2016}) (o : column)
    (k : {k : int | 1 <= k && k <= a.job.w && not (Plain.size a.input k Plain.Everything = 0Z) && Told.figure_at a.sheet.columns i === Some o
      && line_of (Plain.lines (Intensity (last, wanted))) i === Some (Plain.Crops_grown (m, last - 2016))})
    (known : ((m : {m : int | 0 <= m && m < last - 2016}) -> (r : {r : int | 0 <= r && r < a.input.rows}) -> (c : {c : int | 0 <= c && c < a.input.cols && Plain.shed_of a.input r c = k}) ->
      {u : unit | not (Plain.gap (Plain.seen a.input m r c))}) @ total) :
    {u : unit | let ever = Plain.size a.input k (Plain.Ever (Plain.A_crop, last - 2016)) in
      Plain.at o.opened k = 0 && Bigint.of_int (Plain.at o.area k) = Plain.crop_area a.input k m && Bigint.of_int (Plain.at o.under k) = ever
      && (ever = 0Z || Plain.nearest (Plain.crop_area a.input k m) ever (Plain.at o.share k))} =
  let x = a.input in let c = Intensity (last, wanted) in let years = last - 2016 in let g = Plain.Crops_grown (m, years) in
  sheet_of a; is_case_def a; is_result_def a.job a.rows (Some a.sheet) (Some x); shape_ok_def a.job a.rows; header_ok_def a.job; form_ok_def a.job.form; choice_ok_def c;
  accepted_def x; table_ok_def x; is_sheet_def x a.sheet; is_input_def a.job a.rows x; table_of_def a.job.form x.fill x.figures; Entries.entry_ok_def x c;
  Entries.entry_tells x c a.sheet.columns k; line_at x k (Plain.lines c) a.sheet.columns i g o ();
  Known_years.all_known x k m years o (fun m r c -> known m r c)
