(* The trend of a figure is up or down exactly when more pairs of years go that way than chance gives, in the words of asked_plain.ml. *)
open Bigint
open Word_spec
open Cell_spec
open Rows_spec
open Grid_spec
open Marked_spec
open Pattern_spec
open Reduce_spec
open Asked_plain

let rec (numbers_are @ total) (l : cell list) : {u : unit | values (single l) === known_numbers l} =
  let e = single l in single_def l; values_def e; known_numbers_def l; match l with [] -> () | c :: more -> numbers_are more; gap_of_def { x = c; y = known 1Z }; known_def 1Z
let rec (long_is @ total) (l : t list) : {u : unit | length l = long l && 0Z <= long l} = length_def l; long_def l; match l with [] -> () | _ :: more -> long_is more
let rec (lead_told @ total) (v : t) (l : t list) : {u : unit | lead v l = above_it v l - below_it v l} = lead_def v l; above_it_def v l; below_it_def v l; match l with [] -> () | _ :: more -> lead_told v more
let rec (leads_told @ total) (l : t list) : {u : unit | leads l = going_up l - going_down l} = leads_def l; going_up_def l; going_down_def l; match l with [] -> () | v :: more -> lead_told v more; leads_told more
let rec (equal_told @ total) (v : t) (l : t list) : {u : unit | same_as v l = equal_to v l} = same_as_def v l; equal_to_def v l; match l with [] -> () | w :: more -> one_if_def (w = v); equal_told v more
let rec (ties_told @ total) (all : t list) (l : t list) : {u : unit | ties all l = same_values all l} = ties_def all l; same_values_def all l; match l with [] -> () | v :: more -> equal_told v all; ties_told all more
let (sign_told @ total) (crit : t) (l : t list) : {u : unit | is_direction crit l (trend_sign crit l)} =
  let v = trend_sign crit l in trend_sign_def crit l; is_direction_def crit l v; leads_told l; long_is l; ties_told l l; spread_of_def l; stands_out_def crit (going_up l - going_down l) l; stands_out_def crit (going_down l - going_up l) l
(* A trend that is there has the direction of the known years of its column. *)
let (trend_goes @ total) (q : given) (own : own) (f : {f : wanted | number f.kind = 2Z}) :
    {u : unit | match figure_of q own f with One { f = Some d; _ } -> is_direction q.crit (known_numbers (Figure_plain.row_in own.rows (Figure_plain.column_number 1Z f.columns))) d.up && d.down = 1Z | One { f = None; _ } -> true | Any _ | Absent _ -> false} =
  figure_of_def q own f; single_figure_def q own f; Fit_laws.columns_are f.columns; Fit_laws.row_in_is own.rows (first_of f.columns); let row = row_at own.rows (first_of f.columns) in let e = single row in
  numbers_are row; let gaps = number f.gaps in trend_of_def 1Z gaps q.crit e; let v = values e in answered_def (why_pairs gaps e) (5Z <= length v) (trend_sign q.crit v) 1Z; sign_told q.crit v; as_value_def (trend_of 1Z gaps q.crit e)
(* Figure [f] of watershed [i] of an answered line, when it is a trend. *)
let (trends_go @ total) (l : word list) (a : {a : t option list | Close_laws.is_answered l a}) (x : {x : Figure_plain.asked | Figure_plain.is_asked l x}) (i : {i : t | 0Z <= i && i < x.Figure_plain.w}) (f : {f : t | 1Z <= f && f <= Plain.number_at l 9Z}) :
    {u : unit | let g = Figure_plain.wanted_number f x.Figure_plain.q.Engine_spec.wanted_ in number g.kind <> 2Z || (match Figure_plain.figure_asked x i f with
      | One { f = Some d; _ } -> is_direction x.Figure_plain.crit_ (known_numbers (Figure_plain.row_in (Figure_plain.own_of_it x i).rows (Figure_plain.column_number 1Z g.columns))) d.up && d.down = 1Z
      | One { f = None; _ } -> true | Any _ | Absent _ -> false)} =
  Close_laws.one_figure l a x i f; let g = Figure_plain.wanted_number f x.Figure_plain.q.Engine_spec.wanted_ in Figure_plain.given_of_def x; if number g.kind = 2Z then trend_goes (Figure_plain.given_of x) (Figure_plain.own_of_it x i) g else ()
(* There is one entry for each watershed, and no other. *)
let rec (as_many @ total) (q : given) (lists : Layers_spec.lists) (f : wanted list) (w : t) (last : t) (c : Engine_spec.column list) (n : Names_spec.name list list) :
    {u : unit | long (Engine_spec.watersheds_from q lists f w last c n) = (if last < w then 0Z else last - w + 1Z)} =
  let r = Engine_spec.watersheds_from q lists f w last c n in Engine_spec.watersheds_from_def q lists f w last c n; long_def r; if last < w then () else as_many q lists f (w + 1Z) last (Engine_spec.later_rows c) (Engine_spec.later_names n)
[@@decreases if last < w then 0Z else last - w + 1Z]
let (no_other_watershed @ total) (w : {w : t | 0Z <= w}) (unrated : t) (crit : t) (q : Engine_spec.engine) : {u : unit | long (Engine_spec.engine_figures w unrated crit q) = w} =
  Engine_spec.engine_figures_def w unrated crit q; as_many { unrated; crit; values = q.Engine_spec.values_ } q.Engine_spec.lists_ q.Engine_spec.wanted_ 1Z w q.Engine_spec.columns_ q.Engine_spec.names_
