(* The arguments, tables and cells of ask_spec.ml stand at the places of ask_plain.ml, and what the lists of cells give is what the places add up to. *)
open Bigint
open Cell_spec
open Question_spec
open Ask_spec
open Plain
open Ask_plain
open Place_laws
open Cell_laws

(* {1 Arguments} *)

let rec (arg_is @ total) (l : word list) (i : t) : {u : unit | arg l i = number_at l i && is_odd_arg l i === odd_at l i} =
  arg_def l i; is_odd_arg_def l i; number_at_def l i; odd_at_def l i; match l with [] -> () | w :: r -> number_def w; is_odd_def w; if i <= 0Z then () else arg_is r (i - 1Z)
let rec (odd_args_are @ total) (l : word list) (i : t) (stop : t) : {u : unit | odd_args l i stop === some_odd l i stop} =
  odd_args_def l i stop; some_odd_def l i stop; arg_is l i; if i < stop then odd_args_are l (i + 1Z) stop else ()
[@@decreases if i < stop then stop - i else 0Z]
let (choice_is @ total) (v : t) : {u : unit | is_choice v === not (outside 0Z v 1Z)} = is_choice_def v

(* {1 Tables} *)

let[@def] rec all_shapes (l : shape list) : bool = match l with [] -> true | s :: rest -> is_shape s.g s.h && all_shapes rest
(* The place behind tables of these shapes is the end of the line. *)
let[@def] rec tables_fit (l : word list) (p : t) (shapes : shape list) : bool = match shapes with [] -> p = amount l | s :: rest -> tables_fit l (behind_table l p s.g s.h) rest
let[@def] rec tables_stand (l : word list) (p : t) (shapes : shape list) (xs : layer list) : bool @ ghost = ghost_ (
  match shapes, xs with [], [] -> p = amount l | s :: shapes, x :: xs -> let next = behind_table l p s.g s.h in 0Z <= p && p < next && next <= amount l && layer_stands l p s.g s.h x && tables_stand l next shapes xs | _ -> false)
let rec (never_fit @ total) (l : word list) (shapes : shape list) : {u : unit | not (tables_fit l (-1Z) shapes)} =
  tables_fit_def l (-1Z) shapes; amount_up l; match shapes with [] -> () | s :: rest -> behind_table_def l (-1Z) s.g s.h; never_fit l rest
let rec (tables_are @ total) (l : word list) (p : {p : t | 0Z <= p && p <= amount l}) (shapes : {s : shape list | all_shapes s}) :
    {u : unit | match tables_of shapes (rest_at l p) with No_tables -> not (tables_fit l p shapes) | Tables xs -> tables_fit l p shapes && tables_stand l p shapes xs} =
  let r = rest_at l p in tables_of_def shapes r; tables_fit_def l p shapes; all_shapes_def shapes; tables_stand_def l p shapes []; step l p;
  match shapes with
  | [] -> ()
  | s :: rest ->
    layer_is s.g s.h l p; let next = behind_table l p s.g s.h in
    (match layer_of s.g s.h r with
     | No_layer -> never_fit l rest
     | Layer (x, b) -> tables_are l next rest; (match tables_of rest b with No_tables -> () | Tables xs -> tables_stand_def l p shapes (x :: xs)))
let (tables_told @ total) (l : word list) (n : {n : t | 0Z <= n}) (shapes : {s : shape list | all_shapes s && (match s with [] -> false | _ :: _ -> true)}) :
    {u : unit | match tables_behind n shapes l with No_tables -> not (tables_fit l n shapes) | Tables xs -> tables_fit l n shapes && tables_stand l n shapes xs && n <= amount l} =
  tables_behind_def n shapes l; amount_up l; rest_at_def l 0Z; split_is n l 0Z; tables_fit_def l n shapes;
  match split n l with
  | Split _ -> tables_are l n shapes
  | Short -> (match shapes with [] -> () | s :: rest -> behind_table_def l n s.g s.h; never_fit l rest)
let (table_first @ total) (l : word list) (p : t) (shapes : shape list) (xs : {xs : layer list | tables_stand l p shapes xs}) :
    {u : unit | match shapes, xs with [], [] -> p = amount l | s :: shapes, x :: xs -> let next = behind_table l p s.g s.h in 0Z <= p && p < next && next <= amount l && layer_stands l p s.g s.h x && tables_stand l next shapes xs | _ -> false} = tables_stand_def l p shapes xs
(* The lines of a layer that is there, or no lines. *)
let (lines_there @ total) (l : word list) (p : t) (g : t) (h : t) (x : {x : layer | layer_stands l p g h x}) :
    {u : unit | 0Z <= p && lines_stand l (p + 2Z) g h (lines_in x) && line_count l p = how_many (lines_in x) && 0Z <= how_many (lines_in x)
      && (match x with Absent -> number_at l p = 0Z | Lines xs -> number_at l p = 1Z && number_at l (p + 1Z) = how_many xs)} =
  layer_stands_def l p g h x; lines_in_def x; line_count_def l p; how_many_def []; lines_stand_def l (p + 2Z) g h []; many_up (lines_in x)
let rec (odd_lines @ total) (l : word list) (p : t) (g : t) (h : t) (xs : {xs : line list | lines_stand l p g h xs}) : {u : unit | some_odd_line l p g h (how_many xs) === not (none_odd xs)} =
  Refusal_laws.first_line l p g h xs; some_odd_line_def l p g h (how_many xs); none_odd_def xs; match xs with [] -> () | x :: r -> line_stands_def l p g h x; odd_lines l (behind_line l p g h) g h r

(* {1 Cells} *)

let[@def] rec cells_stand (l : word list) (i : t) (cs : figure list) : bool = match cs with [] -> true | c :: rest -> number_at l i = c.v && number_at l (i + 1Z) = c.why && cells_stand l (i + 2Z) rest
let rec (cells_are @ total) (l : word list) (i : t) (a : {a : t list | nums_at l i a}) (n : {n : t | length a = 2Z * n}) : {u : unit | cells_stand l i (cells_of a) && count (cells_of a) = n} =
  nums_at_def l i a; length_def a; cells_of_def a; cells_stand_def l i (cells_of a); count_def (cells_of a);
  match a with [] -> () | _ :: b -> length_def b; length_up b; nums_at_def l (i + 1Z) b; (match b with [] -> () | _ :: r -> length_up r; cells_are l (i + 2Z) r (n - 1Z))
let (cell_first @ total) (l : word list) (i : t) (cs : {c : figure list | cells_stand l i c}) :
    {u : unit | match cs with [] -> count cs = 0Z | c :: rest -> number_at l i = c.v && number_at l (i + 1Z) = c.why && cells_stand l (i + 2Z) rest && count cs = 1Z + count rest && 0Z <= count rest} =
  cells_stand_def l i cs; count_def cs; match cs with [] -> () | _ :: r -> count_up r
let rec (wrong_cells @ total) (l : word list) (i : t) (cs : {c : figure list | cells_stand l i c}) (low : t) (high : t) : {u : unit | some_wrong_cell l i (i + 2Z * count cs) low high === not (cells_right low high cs)} =
  cell_first l i cs; some_wrong_cell_def l i (i + 2Z * count cs) low high; cells_right_def low high cs;
  match cs with [] -> () | c :: r -> is_wrong_cell_def l i low high; cell_right_def low high c; from_to_def low c.v high; from_to_def 1Z c.why 5Z; wrong_cells l (i + 2Z) r low high

(* What is known, the sum and the first reason, with the cells without a line as 0 or as they are. *)
let rec (sums_are @ total) (l : word list) (i : t) (cs : {c : figure list | cells_stand l i c}) (absent : t) :
    {u : unit | let f = all_filled absent cs in let stop = i + 2Z * count cs in
      count f = count cs && knowns f = known_cells l i stop absent && first_missing f = first_lack l i stop absent && sum f = worth_cells l i stop} =
  let f = all_filled absent cs in let stop = i + 2Z * count cs in
  cell_first l i cs; all_filled_def absent cs; known_cells_def l i stop absent; first_lack_def l i stop absent; worth_cells_def l i stop; knowns_def f; first_missing_def f; sum_def f; count_def f;
  match cs with [] -> () | c :: r -> let d = filled absent c in filled_def absent c; known_def 0Z; lack_def l i absent; worth_def l i; one_if_def (d.why = 0Z); sums_are l (i + 2Z) r absent
let rec (as_they_are @ total) (cs : figure list) : {u : unit | all_filled 0Z cs === cs} = all_filled_def 0Z cs; match cs with [] -> () | c :: r -> filled_def 0Z c; as_they_are r
let (total_is @ total) (gaps : t) (f : figure list) :
    {u : unit | let t = total gaps f in t.why = why_gaps gaps (count f) (knowns f) (first_missing f) && t.v = (if t.why = 0Z then sum f else gone ()) && 0Z <= knowns f && knowns f <= count f} =
  total_def gaps f; gaps_are gaps f; over_is (gap_reason gaps f) (sum f); count_up f

(* {1 The answer to a question} *)

let (settled_so @ total) (argument : bool) (size_ : bool) (range : bool) (body : t list) (says : {s : bool | not (argument && size_ && range) || s}) :
    {u : unit | let why = reason argument size_ range in settled true (not argument) (not size_) (not range) says (if why <> 0Z then [ why ] else 0Z :: body)} =
  let why = reason argument size_ range in let a = if why <> 0Z then [ why ] else 0Z :: body in reason_def argument size_ range; settled_def true (not argument) (not size_) (not range) says a;
  alone_def a why; size_def [ why ]; size_def []; out_def [ why ] 0Z; out_def (0Z :: body) 0Z
let (no_question @ total) (argument : bool) (size_ : bool) (range : bool) (says : bool) : {u : unit | settled false argument size_ range says [ 2Z ]} =
  let a = [ 2Z ] in settled_def false argument size_ range says a; alone_def a 2Z; size_def a; size_def []; out_def a 0Z
(* The numbers of the answer behind the 0. *)
let (behind_zero @ total) (body : t list) : {u : unit | is_tail (0Z :: body) 1Z body} = tail_all (0Z :: body); is_tail_def (0Z :: body) 0Z (0Z :: body)
