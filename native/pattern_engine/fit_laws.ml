(* Each figure is what [fits] of figure_plain.ml says, and the list of a watershed is that of its lines. *)
open Bigint
open Word_spec
open Cell_spec
open Rows_spec
open Grid_spec
open Marked_spec
open Pattern_spec
open Layers_spec
open Reduce_spec
open Figure_plain
open Value_laws

let rec (row_in_is @ total) (l : cell list list) (i : t) : {u : unit | row_at l i === row_in l i} = row_at_def l i; row_in_def l i; match l with [] -> () | _ :: more -> row_in_is more (i - 1Z)
let rec (name_in_is @ total) (l : Names_spec.name list) (i : t) : {u : unit | name_at l i === name_in l i} = name_at_def l i; name_in_def l i; match l with [] -> () | _ :: more -> name_in_is more (i - 1Z)
let rec (rows_in_is @ total) (l : cell list list) (k : word list) : {u : unit | rows_at l k === rows_in l k} = rows_at_def l k; rows_in_def l k; match k with [] -> () | c :: more -> row_in_is l (number c); rows_in_is l more
let (columns_are @ total) (k : word list) : {u : unit | first_of k = column_number 1Z k && second_of k = column_number 2Z k} =
  first_of_def k; second_of_def k; column_number_def 1Z k; column_number_def 2Z k; match k with [] -> () | _ :: more -> (match more with [] -> () | _ :: _ -> ())
let rec (count_is_many @ total) (l : cell list) : {u : unit | count l = many l} = count_def l; many_def l; match l with [] -> () | _ :: more -> count_is_many more
let (number_given @ total) (e : exact) (there : bool) (up : t) (down : {d : t | (e.lack = 0Z) === there && (not there || (e.top = up && e.under = d))}) : {u : unit | gives_number (One (as_value e)) there up down} =
  as_value_def e; gives_number_def (One (as_value e)) there up down
let rec (beside_told @ total) (a : cell list) (b : cell list) :
    {u : unit | let e = beside a b in let q = quotients e in used_pairs e = known_beside a b && 0Z <= known_beside a b && known_beside a b <= many_beside a b && (first_gap_of e = 0Z) === (known_beside a b = many_beside a b) && (e === []) === (many_beside a b = 0Z)
      && q.m = quotients_many a b && 0Z <= q.m && q.above = quotients_up a b && q.below = quotients_down a b} =
  let e = beside a b in beside_def a b; used_pairs_def e; first_gap_of_def e; quotients_def e; known_beside_def a b; many_beside_def a b; quotients_many_def a b; quotients_up_def a b; quotients_down_def a b;
  match a, b with
  | x :: a, y :: b -> beside_told a b; gap_of_def { x; y }; is_known_def x; is_known_def y; if_so_def (is_known x && is_known y); one_if_def (gap_of { x; y } = 0Z); is_divided_def x y; if_so_def (is_divided x y)
  | _ -> ()
let (share_told @ total) (gaps : {g : t | 0Z <= g && g <= 1Z}) (a : cell list) (b : cell list) :
    {u : unit | gives_number (One (as_value (ratios_of gaps (beside a b)))) (is_given gaps (known_beside a b) (many_beside a b) && 1Z <= quotients_many a b) (quotients_up a b) (quotients_many a b * quotients_down a b)} =
  let e = beside a b in beside_told a b; why_pairs_def gaps e; is_given_def gaps (known_beside a b) (many_beside a b); ratios_of_def gaps e; let q = quotients e in answered_def (why_pairs gaps e) (0Z < q.m) q.above (q.m * q.below);
  number_given (ratios_of gaps e) (is_given gaps (known_beside a b) (many_beside a b) && 1Z <= quotients_many a b) (quotients_up a b) (quotients_many a b * quotients_down a b)
let (turn_told @ total) (gaps : {g : t | 0Z <= g && g <= 1Z}) (crit : t) (l : cell list) : {u : unit | is_turn (One (as_value (trend_of 1Z gaps crit (single l)))) (is_given gaps (known_cells l) (many l) && 5Z <= known_cells l)} =
  trend_told gaps crit l; let e = single l in trend_of_def 1Z gaps crit e; let v = values e in answered_def (why_pairs gaps e) (5Z <= length v) (trend_sign crit v) 1Z; trend_sign_def crit v; let f = trend_of 1Z gaps crit e in as_value_def f; is_turn_def (One (as_value f)) (is_given gaps (known_cells l) (many l) && 5Z <= known_cells l)

(* A figure of the kinds 1 to 7. *)
let (figure_fits @ total) (q : given) (own : own) (f : {f : wanted | 1Z <= number f.kind && number f.kind <= 7Z && 0Z <= number f.gaps && number f.gaps <= 1Z && is_even own f}) : {u : unit | fits q own f (figure_of q own f)} =
  let kind = number f.kind in let gaps = number f.gaps in let k = f.columns in figure_of_def q own f; let e = single_figure q own f in let x = One (as_value e) in single_figure_def q own f; fits_def q own f x; is_even_def own f; columns_are k;
  row_in_is own.rows (first_of k); let row = row_in own.rows (column_number 1Z k) in let rows = rows_in own.rows k in rows_in_is own.rows k;
  if kind = 1Z then begin mean_told gaps row; number_given e (is_given gaps (known_cells row) (many row)) (known_sum row) (known_cells row) end
  else if kind = 2Z then turn_told gaps q.crit row
  else if kind = 3Z then begin row_in_is own.rows (second_of k); share_told gaps row (row_in own.rows (column_number 2Z k)) end
  else if kind = 4Z then begin total_told gaps rows; number_given e (is_given gaps (all_known_cells rows) (all_cells rows)) (all_known_sum rows) 1Z end
  else if kind = 5Z then begin count_is_many row; cells_up row; rows_in_def own.rows k; years_told gaps (number f.extra) (many row) rows; number_given e (is_given gaps (known_years rows (many row)) (many row)) (years_at_least (number f.extra) rows (many row)) 1Z end
  else if kind = 6Z then (match row with [] -> () | c :: _ -> there_told c; number_given e (c.why = 0Z || c.why = 2Z || c.why = 3Z || c.why = 4Z) (if c.why = 2Z then 0Z else 1Z) 1Z)
  else begin
    name_in_is own.names (first_of k); let table = number f.extra in let c = Names_spec.code_of table (name_in own.names (column_number 1Z k)) in rated_def q.unrated table c; exactly_def (rated q.unrated table c); missing_def 4Z; is_known_def c;
    number_given e (is_known c && not (q.unrated = 1Z && table = 1Z && num c = 4Z)) (num c) 1Z end

(* {1 The list of a watershed} *)

let rec (same_told @ total) (a : word list) (b : word list) : {u : unit | same_entries a b === same_as_they_stand a b && same_as_they_stand a b === (a === b)} =
  same_entries_def a b; same_as_they_stand_def a b; match a, b with x :: a, y :: b -> same_word_def x y; same_told a b | _ -> ()
let rec (lists_are @ total) (k : t) (l : list_line list) (e : word list) : {u : unit | (bags_at k l === []) === not (has_list k l) && all_same_bags (Full e) (bags_at k l) === each_list k e l} =
  bags_at_def k l; has_list_def k l; each_list_def k e l; all_same_bags_def (Full e) (bags_at k l);
  match l with [] -> () | x :: more -> lists_are k more e; is_key_def k x.watershed; is_for_def k x.watershed; is_list_def e x.bag; same_bag_def (Full e) x.bag; (match x.bag with Blank -> () | Full b -> same_told e b); all_same_bags_def (Full e) (x.bag :: bags_at k more)
(* A watershed has the list [e] exactly when it has a line and each of its lines has [e], entry by entry as they stand. *)
let (list_told @ total) (l : list_line list) (k : t) (e : word list) : {u : unit | (list_at (Lists l) k === Listed e) === (has_list k l && each_list k e l)} =
  list_at_def (Lists l) k; lists_are k l e; all_same_bags_def (Full e) (bags_at k l); match bags_at k l with [] -> () | b :: _ -> same_bag_def (Full e) b; (match b with Blank -> () | Full x -> same_told e x)
