(* Each kind of figure of one number: single_figure of reduce_spec.ml is what patterns_plain.ml says of the place where the figure stands. *)
open Bigint
open Word_spec
open Cell_spec
open Rows_spec
open Grid_spec
open Marked_spec
open Layers_spec
open Reduce_spec
open Plain
open Rows_plain
open Names_plain
open Lines_plain
open Patterns_plain
open Place_laws
open Rows_laws
open Names_laws
open Stand_laws
open Refuse_laws
open Reduce_laws

(* A figure at place [p] that is not refused, of a watershed whose rows and names were read, in a question whose columns have a year. *)
type figure_at = { h : here; p : t; f : wanted; q : given }
let[@def] is_figure_here (x : figure_at) : bool @ ghost = ghost_ (
  let l = x.h.l in is_here x.h && is_wanted_at l x.p x.f && not (bad_wanted l x.p) && x.q.unrated = number_at l 4Z && x.q.crit = number_at l 5Z && number_at l x.p <> 8Z)
(* The exact figure [e] is the one that is said of place [p]. *)
let[@def] tells (l : word list) (w : t) (p : t) (e : exact) : bool @ ghost = ghost_ (e.lack = number_why l w p && (e.lack <> 0Z || (e.top = number_top l w p && e.under = number_under l w p && 0Z < e.under)))

let rec (years_up @ total) (l : word list) (p : t) (n : t) (c : {c : t | not (bad_years l p n) && 1Z <= c && c <= n}) : {u : unit | 1Z <= number_at l (columns_end l p (c - 1Z))} =
  bad_years_def l p n; columns_end_def l p (c - 1Z); outside_def 1Z (number_at l p) 1_000Z; if c = 1Z then () else years_up l (column_end l p) (n - 1Z) (c - 1Z)
[@@decreases if n <= 0Z then 0Z else n]
let (has_a_year @ total) (l : {l : word list | not (bad_years l 11Z (number_at l 6Z))}) (c : {c : t | 1Z <= c && c <= number_at l 6Z}) : {u : unit | 1Z <= years_in l c} = years_up l 11Z (number_at l 6Z) c; years_in_def l c; column_at_def l c

(* What a figure of a kind that looks at columns has: its first column, and the others. *)
let (first_column @ total) (x : {x : figure_at | is_figure_here x && number_at x.h.l x.p <> 7Z}) :
    {u : unit | let l = x.h.l in let k = x.f.columns in let i = x.p + 4Z in let c = number_at l i in
      1Z <= number_at l x.p && number_at l x.p <= 6Z && Latest_laws.words_stand l i k && 1Z <= words k && wanted_end l x.p = i + words k && Engine_spec.all_among (number_at l 6Z) k && first_of k = c && 1Z <= c && c <= number_at l 6Z
      && number x.f.kind = number_at l x.p && number x.f.gaps = number_at l (x.p + 1Z) && number x.f.extra = number_at l (x.p + 2Z)} =
  let l = x.h.l in let p = x.p in let k = x.f.columns in is_figure_here_def x; is_wanted_at_def l p x.f; bad_wanted_def l p; wanted_end_def l p; argument_is l p 1Z 8Z; argument_is l (p + 1Z) 0Z 1Z; argument_is l (p + 2Z) 0Z 0Z; bad_number_def (number_at l p) (words k); outside_def 1Z (words k) 20Z;
  how_many_things_def l (number_at l p); among_is l (p + 4Z) (number_at l 6Z) k; first_of_def k; words_def k; Engine_spec.all_among_def (number_at l 6Z) k; Latest_laws.words_stand_def l (p + 4Z) k; argument_is l (p + 4Z) 1Z (number_at l 6Z)

let[@def transparent] is_kind (x : figure_at) (kind : t) : bool @ ghost = ghost_ (is_figure_here x && number_at x.h.l x.p = kind)
let[@def transparent] own_of (x : figure_at) (villages : listed) : own = { rows = x.h.rows_; names = x.h.names_; villages }
let (mean_tells @ total) (x : {x : figure_at | is_kind x 1Z && not (bad_years x.h.l 11Z (number_at x.h.l 6Z))}) (v : listed) : {u : unit | tells x.h.l x.h.w x.p (single_figure x.q (own_of x v) x.f)} =
  let l = x.h.l in let w = x.h.w in let p = x.p in first_column x; is_figure_here_def x; single_figure_def x.q (own_of x v) x.f; let c = number_at l (p + 4Z) in row_stands x.h c; let r = alone_ l c w in let e = single (row_at x.h.rows_ c) in let gaps = number_at l (p + 1Z) in
  mean_is l r gaps e; why_is l r gaps e; sums_are l r 1Z e; unweighted l r 1Z; number_why_def l w p; number_top_def l w p; number_under_def l w p; tells_def l w p (mean_of gaps e); no_answer_if_def (weights l r 1Z <= 0Z); or_else_def (row_why l r gaps) (no_answer_if (weights l r 1Z <= 0Z))
let (trend_tells @ total) (x : {x : figure_at | is_kind x 2Z}) (v : listed) : {u : unit | tells x.h.l x.h.w x.p (single_figure x.q (own_of x v) x.f)} =
  let l = x.h.l in let w = x.h.w in let p = x.p in first_column x; is_figure_here_def x; single_figure_def x.q (own_of x v) x.f; let c = number_at l (p + 4Z) in row_stands x.h c; let r = alone_ l c w in let e = single (row_at x.h.rows_ c) in let gaps = number_at l (p + 1Z) in
  turns_is l r 1Z gaps x.q.crit e; number_why_def l w p; number_top_def l w p; number_under_def l w p; tells_def l w p (trend_of 1Z gaps x.q.crit e)
let rec (column_up @ total) (l : {l : word list | 0Z <= number_at l 2Z}) (p : {p : t | 0Z <= p}) (n : t) (c : {c : t | columns_stand l p n && 1Z <= c && c <= n}) : {u : unit | let q = columns_end l p (c - 1Z) in 0Z <= q && 0Z <= number_at l q} =
  columns_stand_def l p n; columns_end_def l p (c - 1Z); is_length_def l p; column_end_def l p; Grid_laws.not_less (number_at l p) (number_at l 2Z); if c = 1Z then () else column_up l (column_end l p) (n - 1Z) (c - 1Z)
[@@decreases if n <= 0Z then 0Z else n]
let (place_up @ total) (h : {h : here | is_here h && columns_stand h.l 11Z (number_at h.l 6Z)}) (c : {c : t | 1Z <= c && c <= number_at h.l 6Z}) : {u : unit | 0Z <= row_place h.l c h.w} =
  is_here_def h; column_up h.l 11Z (number_at h.l 6Z) c; row_place_def h.l c h.w; years_in_def h.l c; column_at_def h.l c; Grid_laws.not_less (years_in h.l c) (h.w - 1Z)
let (part_tells @ total) (x : {x : figure_at | is_kind x 3Z && columns_stand x.h.l 11Z (number_at x.h.l 6Z)}) (v : listed) : {u : unit | tells x.h.l x.h.w x.p (single_figure x.q (own_of x v) x.f)} =
  let l = x.h.l in let w = x.h.w in let p = x.p in first_column x; is_figure_here_def x; single_figure_def x.q (own_of x v) x.f; let k = x.f.columns in let c = number_at l (p + 4Z) in let d = number_at l (p + 5Z) in
  bad_wanted_def l p; bad_number_def 3Z (words k); uneven_def l (years_in l c) (p + 4Z) (p + 6Z); uneven_def l (years_in l c) (p + 5Z) (p + 6Z); beyond_def l (p + 4Z) (p + 6Z) (number_at l 6Z); beyond_def l (p + 5Z) (p + 6Z) (number_at l 6Z); how_many_things_def l 3Z; argument_is l (p + 5Z) 1Z (number_at l 6Z);
  second_of_def k; words_def k; Latest_laws.words_stand_def l (p + 4Z) k; (match k with [] -> () | _ :: more -> words_def more; Latest_laws.words_stand_def l (p + 5Z) more);
  place_up x.h d; pair_stands x.h c d; let r = against l c d w in let e = beside (row_at x.h.rows_ c) (row_at x.h.rows_ d) in let gaps = number_at l (p + 1Z) in
  ratios_is l r gaps e; number_why_def l w p; number_top_def l w p; number_under_def l w p; tells_def l w p (ratios_of gaps e)
let (total_tells @ total) (x : {x : figure_at | is_kind x 4Z && not (bad_years x.h.l 11Z (number_at x.h.l 6Z))}) (v : listed) : {u : unit | tells x.h.l x.h.w x.p (single_figure x.q (own_of x v) x.f)} =
  let l = x.h.l in let w = x.h.w in let p = x.p in first_column x; is_figure_here_def x; single_figure_def x.q (own_of x v) x.f; let k = x.f.columns in let c = number_at l (p + 4Z) in let gaps = number_at l (p + 1Z) in
  let rows = rows_at x.h.rows_ k in let all = joined rows in let e = single all in columns_sum x.h (p + 4Z) k; has_a_year l c; row_is_here x.h c; rows_at_def x.h.rows_ k; joined_def rows; words_def k; Latest_laws.words_stand_def l (p + 4Z) k; argument_is l (p + 4Z) 1Z (number_at l 6Z);
  let row = row_at x.h.rows_ c in count_def row; single_def all; (match k with [] -> () | _ :: more -> before_def row (joined (rows_at x.h.rows_ more)));
  total_says gaps e; number_why_def l w p; number_top_def l w p; number_under_def l w p; tells_def l w p (total_of gaps e)
let (years_tell @ total) (x : {x : figure_at | is_kind x 5Z && not (bad_years x.h.l 11Z (number_at x.h.l 6Z))}) (v : listed) : {u : unit | tells x.h.l x.h.w x.p (single_figure x.q (own_of x v) x.f)} =
  let l = x.h.l in let w = x.h.w in let p = x.p in first_column x; is_figure_here_def x; single_figure_def x.q (own_of x v) x.f; bad_wanted_def l p; let k = x.f.columns in let i = p + 4Z in let c = number_at l i in let gaps = number_at l (p + 1Z) in let limit = number_at l (p + 2Z) in
  let last = years_in l c in let rows = rows_at x.h.rows_ k in has_a_year l c; row_is_here x.h c; first_year x.h last i k; words_def k; tests_are x.h limit 1Z last i k rows; let e = single (year_tests limit last rows) in
  total_says gaps e; number_why_def l w p; number_top_def l w p; number_under_def l w p; tells_def l w p (total_of gaps e)
let (there_tells @ total) (x : {x : figure_at | is_kind x 6Z && not (bad_years x.h.l 11Z (number_at x.h.l 6Z))}) (v : listed) : {u : unit | tells x.h.l x.h.w x.p (single_figure x.q (own_of x v) x.f)} =
  let l = x.h.l in let w = x.h.w in let p = x.p in first_column x; is_figure_here_def x; single_figure_def x.q (own_of x v) x.f; let c = number_at l (p + 4Z) in has_a_year l c; row_is_here x.h c; let row = row_at x.h.rows_ c in count_def row; let q = row_place l c w in stand_def l q row;
  number_why_def l w p; number_top_def l w p; number_under_def l w p;
  match row with
  | [] -> ()
  | y :: _ -> num_is l q y; is_there_def y; let z = is_there y in exactly_def z; known_def 1Z; known_def 0Z; missing_def y.why; num_def z; flag_def (why l q <> 2Z); tells_def l w p (exactly z)
let (name_tells @ total) (x : {x : figure_at | is_kind x 7Z}) (v : listed) : {u : unit | tells x.h.l x.h.w x.p (single_figure x.q (own_of x v) x.f)} =
  let l = x.h.l in let w = x.h.w in let p = x.p in is_figure_here_def x; single_figure_def x.q (own_of x v) x.f; is_wanted_at_def l p x.f; bad_wanted_def l p; let k = x.f.columns in wanted_end_def l p; argument_is l p 1Z 8Z; bad_extra_def l 7Z (p + 2Z); argument_is l (p + 2Z) 0Z 1Z; bad_number_def 7Z (words k);
  how_many_things_def l 7Z; beyond_def l (p + 4Z) (p + 5Z) (number_at l 7Z); argument_is l (p + 4Z) 1Z (number_at l 7Z); first_of_def k; words_def k; Latest_laws.words_stand_def l (p + 4Z) k; let c = number_at l (p + 4Z) in name_is_here x.h c; let q = name_place l c w in let table = number_at l (p + 2Z) in let n = name_at x.h.names_ c in
  some_bad_name_def l q 1Z; code_is l table q n; let r = code_reason l table q in let code = code_at l table q in let z = Names_spec.code_of table n in over_def r code; missing_def r; known_def code; num_def z; let z' = rated x.q.unrated table z in rated_def x.q.unrated table z; missing_def 4Z; num_def z'; code_why_def l table q;
  exactly_def z'; number_why_def l w p; number_top_def l w p; number_under_def l w p; tells_def l w p (exactly z')
let (number_tells @ total) (x : {x : figure_at | is_figure_here x && columns_stand x.h.l 11Z (number_at x.h.l 6Z) && not (bad_years x.h.l 11Z (number_at x.h.l 6Z))}) (v : listed) : {u : unit | tells x.h.l x.h.w x.p (single_figure x.q (own_of x v) x.f)} =
  let k = number_at x.h.l x.p in is_figure_here_def x; bad_wanted_def x.h.l x.p; argument_is x.h.l x.p 1Z 8Z;
  if k = 1Z then mean_tells x v else if k = 2Z then trend_tells x v else if k = 3Z then part_tells x v else if k = 4Z then total_tells x v else if k = 5Z then years_tell x v else if k = 6Z then there_tells x v else name_tells x v
