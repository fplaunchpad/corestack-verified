(* What is read is what was written, and all that is written is read. *)
open Area_spec
open Tables
open Format

(* {1 What is read was written so} *)

let rec (things_were @ total) : ('a : immutable_data). (put : ('a -> words -> words)) @ total -> (read : (words -> 'a got)) @ total ->
    (one : ((w : words) -> {u : unit | match read w with Got (v, rest) -> w === put v rest | Nope -> true})) @ total -> (n : int) -> (w : words) ->
    {u : unit | match read_things read n w with Got (l, rest) -> w === put_things put l rest && len l = n | Nope -> true} =
  fun put read one n w ->
  read_things_def read n w;
  if n < 0 then () else if n = 0 then (match read_things read n w with Nope -> () | Got (l, _) -> put_things_def put l w; len_def l)
  else begin
    one w;
    match read w with
    | Nope -> ()
    | Got (v, u) ->
      things_were put read (fun w -> one w) (n - 1) u;
      match read_things read (n - 1) u with Nope -> () | Got (l, rest) -> put_things_def put (v :: l) rest; len_def (v :: l)
  end
[@@decreases let n : int = n in if 0 < n then n else 0]

let (list_was @ total) : ('a : immutable_data). (put : ('a -> words -> words)) @ total -> (read : (words -> 'a got)) @ total ->
    (one : ((w : words) -> {u : unit | match read w with Got (v, rest) -> w === put v rest | Nope -> true})) @ total -> (w : words) ->
    {u : unit | match read_list read w with Got (l, rest) -> w === put_list put l rest | Nope -> true} =
  fun put read one w ->
  read_list_def read w;
  match w with
  | [] -> ()
  | n :: u -> things_were put read (fun w -> one w) n u; (match read_things read n u with Nope -> () | Got (l, rest) -> put_list_def put l rest)

let (int_was @ total) (w : words) : {u : unit | match read_int w with Got (v, rest) -> w === put_int v rest | Nope -> true} =
  read_int_def w; match w with [] -> () | v :: rest -> put_int_def v rest

let (range_was @ total) (w : words) : {u : unit | match read_range w with Got (v, rest) -> w === put_range v rest | Nope -> true} =
  read_range_def w; match w with lo :: hi :: rest -> put_range_def { lo; hi } rest | _ -> ()

let (test_was @ total) (w : words) : {u : unit | match read_test w with Got (v, rest) -> w === put_test v rest | Nope -> true} =
  read_test_def w;
  match w with [] -> () | map :: u -> list_was put_range read_range (fun w -> range_was w) u; (match read_list read_range u with Nope -> () | Got (ranges, rest) -> put_test_def { map; ranges } rest)

let (selection_was @ total) (w : words) : {u : unit | match read_selection w with Got (v, rest) -> w === put_selection v rest | Nope -> true} =
  read_selection_def w;
  match w with [] -> () | word :: u -> list_was put_test read_test (fun w -> test_was w) u; (match read_list read_test u with Nope -> () | Got (tests, rest) -> put_selection_def { word; tests } rest)

let (term_was @ total) (w : words) : {u : unit | match read_term w with Got (v, rest) -> w === put_term v rest | Nope -> true} =
  read_term_def w; match w with [] -> () | weight :: u -> selection_was u; (match read_selection u with Nope -> () | Got (what, rest) -> put_term_def { weight; what } rest)

let (below_was @ total) (w : words) : {u : unit | match read_below w with Got (v, rest) -> w === put_below v rest | Nope -> true} =
  read_below_def w; match w with [] -> () | _ :: u -> selection_was u; put_below_def None u; (match read_selection u with Nope -> () | Got (b, rest) -> put_below_def (Some b) rest)

let (figure_was @ total) (w : words) : {u : unit | match read_figure w with Got (v, rest) -> w === put_figure v rest | Nope -> true} =
  read_figure_def w; list_was put_term read_term (fun w -> term_was w) w;
  match read_list read_term w with Nope -> () | Got (terms, u) -> below_was u; (match read_below u with Nope -> () | Got (below, rest) -> put_figure_def { terms; below } rest)

let (form_was @ total) (w : words) : {u : unit | match read_form w with Got (v, rest) -> w === put_form v rest | Nope -> true} =
  read_form_def w;
  let ints (w : words) : {u : unit | match read_list read_int w with Got (l, rest) -> w === put_list put_int l rest | Nope -> true} = list_was put_int read_int (fun w -> int_was w) w in
  let ranges (w : words) : {u : unit | match read_list read_range w with Got (l, rest) -> w === put_list put_range l rest | Nope -> true} = list_was put_range read_range (fun w -> range_was w) w in
  let figures (w : words) : {u : unit | match read_list read_figure w with Got (l, rest) -> w === put_list put_figure l rest | Nope -> true} = list_was put_figure read_figure (fun w -> figure_was w) w in
  match w with
  | [] -> ()
  | _ :: u ->
    ints u; ranges u; (match read_list read_int u with Nope -> () | Got (_, u) -> figures u);
    (match u with [] -> () | _ :: u -> ints u; ranges u);
    match read_form w with Nope -> () | Got (v, rest) -> put_form_def v rest

let rec (areas_are @ total) (l : words) : {u : unit | put_things put_int l [] === l} =
  put_things_def put_int l []; match l with [] -> () | v :: later -> put_int_def v (put_things put_int later []); areas_are later

let (job_was @ total) (l : words) : {u : unit | match read_job l with Read j -> l === put_job j | Unread -> true} =
  read_job_def l; form_was l;
  match read_form l with
  | Nope -> ()
  | Got (_, u) -> (match u with _ :: _ :: _ :: _ :: areas -> areas_are areas; (match read_job l with Read j -> put_job_def j | Unread -> ()) | _ -> ())

(* {1 All that is written is read}  [fine] says that no list in a thing is too long to have a length. *)

let[@def] rec all_fine : ('a : immutable_data). ('a -> bool) @ total -> 'a list @ immutable total -> bool = fun fine l -> match l with [] -> true | v :: later -> fine v && all_fine fine later
let[@def] list_fine : ('a : immutable_data). ('a -> bool) @ total -> 'a list @ immutable total -> bool = fun fine l -> 0 <= len l && all_fine fine l

let[@def] fine_int (_ : int) = true
let[@def] fine_range (_ : range) = true
let[@def] fine_test (t : test) = list_fine fine_range t.ranges
let[@def] fine_selection (s : selection) = list_fine fine_test s.tests
let[@def] fine_term (t : term) = fine_selection t.what
let[@def] fine_figure (f : figure) = list_fine fine_term f.terms && (match f.below with None -> true | Some b -> fine_selection b)
let[@def] fine_form (f : form) =
  match f with
  | Any_table (fill, figures) -> list_fine fine_int fill && list_fine fine_figure figures
  | Entry (Intensity (_, wanted)) -> list_fine fine_int wanted
  | Entry (Classes ranges) | Entry (Ever_classes (_, ranges)) -> list_fine fine_range ranges
  | Entry _ -> true

let rec (things_back @ total) : ('a : immutable_data). (put : ('a -> words -> words)) @ total -> (read : (words -> 'a got)) @ total -> (fine : ('a -> bool)) @ total ->
    (one : ((v : {v : 'a | fine v}) @ immutable total -> (rest : words) -> {u : unit | read (put v rest) === Got (v, rest)})) @ total ->
    (l : {l : 'a list | 0 <= len l && all_fine fine l}) @ immutable total -> (rest : words) -> {u : unit | read_things read (len l) (put_things put l rest) === Got (l, rest)} =
  fun put read fine one l rest ->
  len_def l; all_fine_def fine l; put_things_def put l rest; read_things_def read (len l) (put_things put l rest);
  match l with [] -> () | v :: later -> one v (put_things put later rest); things_back put read fine (fun v rest -> one v rest) later rest

let (list_back @ total) : ('a : immutable_data). (put : ('a -> words -> words)) @ total -> (read : (words -> 'a got)) @ total -> (fine : ('a -> bool)) @ total ->
    (one : ((v : {v : 'a | fine v}) @ immutable total -> (rest : words) -> {u : unit | read (put v rest) === Got (v, rest)})) @ total ->
    (l : {l : 'a list | list_fine fine l}) @ immutable total -> (rest : words) -> {u : unit | read_list read (put_list put l rest) === Got (l, rest)} =
  fun put read fine one l rest ->
  list_fine_def fine l; put_list_def put l rest; read_list_def read (put_list put l rest); things_back put read fine (fun v rest -> one v rest) l rest

let (int_back @ total) (v : int) (rest : words) : {u : unit | read_int (put_int v rest) === Got (v, rest)} = put_int_def v rest; read_int_def (put_int v rest)
let (range_back @ total) (v : range) (rest : words) : {u : unit | read_range (put_range v rest) === Got (v, rest)} = put_range_def v rest; read_range_def (put_range v rest)

let (test_back @ total) (t : {t : test | fine_test t}) (rest : words) : {u : unit | read_test (put_test t rest) === Got (t, rest)} =
  fine_test_def t; put_test_def t rest; read_test_def (put_test t rest); list_back put_range read_range fine_range (fun v rest -> range_back v rest) t.ranges rest

let (selection_back @ total) (s : {s : selection | fine_selection s}) (rest : words) : {u : unit | read_selection (put_selection s rest) === Got (s, rest)} =
  fine_selection_def s; put_selection_def s rest; read_selection_def (put_selection s rest); list_back put_test read_test fine_test (fun v rest -> test_back v rest) s.tests rest

let (term_back @ total) (t : {t : term | fine_term t}) (rest : words) : {u : unit | read_term (put_term t rest) === Got (t, rest)} =
  fine_term_def t; put_term_def t rest; read_term_def (put_term t rest); selection_back t.what rest

let (figure_back @ total) (f : {f : figure | fine_figure f}) (rest : words) : {u : unit | read_figure (put_figure f rest) === Got (f, rest)} =
  let after = put_below f.below rest in
  fine_figure_def f; put_figure_def f rest; read_figure_def (put_figure f rest); list_back put_term read_term fine_term (fun v rest -> term_back v rest) f.terms after;
  put_below_def f.below rest; read_below_def after; match f.below with None -> () | Some b -> selection_back b rest

let (form_back @ total) (f : {f : form | fine_form f}) (rest : words) : {u : unit | read_form (put_form f rest) === Got (f, rest)} =
  fine_form_def f; put_form_def f rest; read_form_def (put_form f rest);
  let ints (l : {l : int list | list_fine fine_int l}) (rest : words) : {u : unit | read_list read_int (put_list put_int l rest) === Got (l, rest)} = list_back put_int read_int fine_int (fun v rest -> int_back v rest) l rest in
  let ranges (l : {l : range list | list_fine fine_range l}) (rest : words) : {u : unit | read_list read_range (put_list put_range l rest) === Got (l, rest)} = list_back put_range read_range fine_range (fun v rest -> range_back v rest) l rest in
  match f with
  | Any_table (fill, figures) -> ints fill (put_list put_figure figures rest); list_back put_figure read_figure fine_figure (fun v rest -> figure_back v rest) figures rest
  | Entry c -> (match c with Intensity (_, wanted) -> ints wanted rest | Classes l | Ever_classes (_, l) -> ranges l rest | _ -> ())

(* Every table and grid can be given to the program. *)
let (job_back @ total) (j : {j : job | fine_form j.form}) : {u : unit | read_job (put_job j) === Read j} =
  let after = j.w :: j.h :: j.d :: j.k :: put_things put_int j.areas [] in
  put_job_def j; read_job_def (put_job j); form_back j.form after; areas_are j.areas
