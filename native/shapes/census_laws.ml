(* The second statement and the definition agree in section 6. *)
open Bigint
open Shape_spec
open Text_order
open Meet_spec
open Census_spec
open Question_spec
open Plain
open Plain_laws
open Plain_maps
open Plain_lists
open Maps_laws
open Lists_laws

(* {1 The best} *)

let rec (before_told @ total) (j : key) (i : t) (l : key option list) : {u : unit | none_before j l === (match (best_of i l).key with None -> true | Some q -> not (better q j))} =
  none_before_def j l; best_of_def i l; match l with [] -> () | k :: rest -> before_told j (i + 1Z) rest; comes_before_def k j; (match k with None -> () | Some p -> better_def p j; (match (best_of (i + 1Z) rest).key with None -> () | Some q -> better_def q p; better_def q j))
let rec (first_told @ total) (all : key option list) (r : {r : key | match (best_of 1Z all).key with None -> false | Some q -> q === r}) (i : t) (l : {l : key option list | match (best_of i l).key with None -> true | Some q -> not (better q r)}) :
    {u : unit | first_best all i l = (match (best_of i l).key with None -> 0Z | Some q -> if better r q then 0Z else (best_of i l).at_)} =
  first_best_def all i l; best_of_def i l;
  match l with [] -> () | k :: rest ->
    let b = best_of (i + 1Z) rest in
    (match k with None -> () | Some p -> before_told p 1Z all; better_def r p; better_def p r; (match b.key with None -> () | Some q -> better_def q p; better_def q r; better_def r q));
    first_told all r (i + 1Z) rest
let rec (no_best @ total) (all : key option list) (i : t) (l : {l : key option list | match (best_of i l).key with None -> true | Some _ -> false}) : {u : unit | first_best all i l = 0Z && (best_of i l).at_ = 0Z} =
  first_best_def all i l; best_of_def i l; match l with [] -> () | _ :: rest -> no_best all (i + 1Z) rest
let (best_agrees @ total) (l : key option list) : {u : unit | (best_of 1Z l).at_ = first_best l 1Z l} = match (best_of 1Z l).key with None -> no_best l 1Z l | Some r -> better_def r r; first_told l r 1Z l

(* {1 Choices} *)

let rec (close_agrees @ total) (reach : t) (p : point) (l : edge list) : {u : unit | one_near p.pkx p.pky reach 1Z l p.px p.py === one_close reach p l} = one_near_def p.pkx p.pky reach 1Z l p.px p.py; one_close_def reach p l; match l with [] -> () | _ :: rest -> close_agrees reach p rest
let (near_told @ total) (reach : t) (p : point) (o : outline) : {u : unit | near reach o p === is_close reach p o} = near_def reach o p; is_close_def reach p o; of_agrees o p.px p.py; close_agrees reach p (all_edges o)
let (point_sizes_told @ total) (a : t) (b : t) : {u : unit | gap a b = between_sizes a b} = gap_def a b; between_sizes_def a b; most_def (a - b) (b - a)
let[@def transparent] size_or_0 (p : point) : t = match p.psize with None -> 0Z | Some s -> s
let rec (keys_agree @ total) (c : census) (p : point) (l : water list) : {u : unit | near_keys c.reach (size_or_0 p) l p === keys_of_waters c p l} =
  near_keys_def c.reach (size_or_0 p) l p; keys_of_waters_def c p l; match l with [] -> () | w :: rest -> near_told c.reach p w.land_; point_sizes_told w.size_ (size_or_0 p); keys_agree c p rest
let rec (there_agree @ total) (l : key option list) : {u : unit | candidates l = keys_there l} = candidates_def l; keys_there_def l; match l with [] -> () | _ :: rest -> there_agree rest
let (choice_agrees @ total) (c : census) (p : point) : {u : unit | choice c p = chosen_by c p} = choice_def c p; chosen_by_def c p; keys_agree c p c.waters; let l = keys_of_waters c p c.waters in there_agree l; best_agrees l
let rec (choices_agree @ total) (c : census) (l : point list) : {u : unit | choices c l === all_chosen c l} = choices_def c l; all_chosen_def c l; match l with [] -> () | p :: rest -> choice_agrees c p; choices_agree c rest
let rec (point_keys_agree @ total) (c : census) (w : water) (b : t) (l : point list) (chosen : t list) : {u : unit | keep_keys c w.size_ b l chosen === keys_of_points c w b l chosen} =
  keep_keys_def c w.size_ b l chosen; keys_of_points_def c w b l chosen;
  match l, chosen with p :: rest, _ :: later -> keep_key_def c w.size_ p; key_of_point_def c w p; point_sizes_told w.size_ (size_or_0 p); point_keys_agree c w b rest later | _ -> ()
let rec (kept_agree @ total) (c : census) (b : t) (l : water list) (chosen : t list) : {u : unit | kept c b l chosen === all_kept c b l chosen} =
  kept_def c b l chosen; all_kept_def c b l chosen; match l with [] -> () | w :: rest -> point_keys_agree c w b c.points chosen; best_agrees (keys_of_points c w b c.points chosen); kept_agree c (b + 1Z) rest chosen

(* {1 Columns and values} *)

let rec (either_order @ total) (a : t list) (b : t list) : {u : unit | same_text a b === same_text b a} = same_text_def a b; same_text_def b a; match a, b with _ :: a, _ :: b -> either_order a b | _ -> ()
let (uid_told @ total) (n : t list) : {u : unit | is_uid n === same_text n (uid ())} = is_uid_def n; uid_def (); equal_told n (uid ()); either_order n (uid ())
let rec (added_agree @ total) (own : t list list) (l : t list list) : {u : unit | new_columns own l === added_columns own l} = new_columns_def own l; added_columns_def own l; match l with [] -> () | n :: rest -> uid_told n; named_told n own; added_agree own rest
let rec (after_told @ total) (a : t list list) (b : t list list) : {u : unit | names_and a b === one_after a b} = names_and_def a b; one_after_def a b; match a with [] -> () | _ :: rest -> after_told rest b
let rec (under_told @ total) (n : t list) (names : t list list) (values : t list option list) : {u : unit | value_of names values n === value_under n names values} =
  value_of_def names values n; value_under_def n names values; match names, values with m :: names, _ :: values -> equal_told n m; under_told n names values | _ -> ()
let rec (point_told @ total) (l : point list) (i : t) : {u : unit | point_no l i === point_with l i} = point_no_def l i; point_with_def l i; match l with [] -> () | _ :: rest -> point_told rest (i - 1Z)
let rec (values_row_agrees @ total) (c : census) (w : water) (p : point option) (l : t list list) (more : t list) : {u : unit | fields_written (values_in c w p l) more === row_told c w p l more} =
  values_in_def c w p l; row_told_def c w p l more; fields_written_def (values_in c w p l) more;
  match l with [] -> () | n :: rest ->
    values_row_agrees c w p rest more; value_in_def c w p n; census_value_def c p n; uid_told n; under_told n c.columns w.own; (match p with None -> () | Some p -> under_told n c.census_columns p.fields); name_agrees (value_in c w p n) (row_told c w p rest more)
let rec (values_rows_agree @ total) (c : census) (columns : {k : t list list | k === all_columns c}) (l : water list) (keeps : t list) : {u : unit | tables_written (all_values c l keeps) === rows_told c columns l keeps} =
  all_values_def c l keeps; rows_told_def c columns l keeps; tables_written_def (all_values c l keeps); match l, keeps with w :: rest, k :: later -> point_told c.points k; values_rows_agree c columns rest later; values_row_agrees c w (point_with c.points k) columns (rows_told c columns rest later) | _ -> ()
let rec (texts_agree @ total) (l : t list list) (more : t list) : {u : unit | names_written l more === texts_told l more} = names_written_def l more; texts_told_def l more; match l with [] -> () | n :: rest -> texts_agree rest more; text_agrees n (texts_told rest more)
let (census_agrees @ total) (c : census) : {u : unit | census_answer c === records_told c} =
  census_answer_def c; records_told_def c; choices_agree c c.points; let chosen = all_chosen c c.points in kept_agree c 1Z c.waters chosen; let keeps = all_kept c 1Z c.waters chosen in
  all_columns_def c; added_agree c.columns c.census_columns; after_told c.columns (added_columns c.columns c.census_columns); let columns = all_columns c in many_told columns;
  values_rows_agree c columns c.waters keeps; let rows = rows_told c columns c.waters keeps in texts_agree columns rows; let more = amount columns :: texts_told columns rows in counted_told keeps more; counted_told chosen (behind (counted keeps) more)
