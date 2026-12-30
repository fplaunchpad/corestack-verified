(* The mean of the scores of the cells is right by the second statement. *)
open Bigint
open Asked_spec
open Gamma_spec
open Area_spec
open Plain
open Plain_range
open Plain_cells
open Plain_gamma
open Plain_area
open Range_laws
open Cells_laws
open Limits_laws

(* {1 One cell}  Its days have the numbers of all days, and its rains are among those of all cells. *)

let rec (rain_at_in @ total) (i : t) (l : {l : t option list | not (bad_value l 0Z 10_000_000Z)}) : {u : unit | not (off_known 0Z (rain_at i l) 10_000_000Z)} =
  rain_at_def i l; bad_value_def l 0Z 10_000_000Z; off_known_def 0Z None 10_000_000Z; match l with [] -> () | _ :: r -> if i <= 0Z then () else rain_at_in (i - 1Z) r
let rec (cell_in @ total) (i : t) (l : {l : day_rain list | not (bad_rain l)}) : {u : unit | not (bad_rain (only_cell i l))} =
  only_cell_def i l; bad_rain_def l; bad_rain_def (only_cell i l);
  match l with [] -> () | d :: r -> cell_in i r; rain_at_in i d.rain; let v = rain_at i d.rain in bad_value_def [ v ] 0Z 10_000_000Z; bad_value_def [] 0Z 10_000_000Z
let rec (others_in @ total) (l : {l : day_rain list | not (bad_rain l)}) : {u : unit | not (bad_rain (rest_cells l))} =
  rest_cells_def l; bad_rain_def l; bad_rain_def (rest_cells l); match l with [] -> () | d :: r -> others_in r; bad_value_def d.rain 0Z 10_000_000Z
let (cell_measured @ total) (q : {q : cells_asked | is_measured q.each && 1Z <= q.fine && q.fine <= 1_000Z}) (days : {d : day_rain list | days_in d === days_in q.each.days && not (bad_rain d)}) (i : t) : {u : unit | is_measured (cell_asked q days i)} =
  let r = cell_asked q days i in is_measured_def q.each; is_measured_def r; cell_sound q days i; cell_asked_def q days i; cell_in i days; amount_of_def [ 1Z ]; amount_of_def ([] : t list); bad_weight_def [ 1Z ]; bad_weight_def []; off_def 1Z 1Z 1_000_000_000Z;
  bad_scale_def r.rain_scale; off_def 1Z q.fine 1_000_000_000Z

(* {1 All cells} *)

let rec (later_told @ total) (q : cells_asked) (days : day_rain list) (cells : t list) (i : {i : t | 0Z <= i}) (l : t option list) : {u : unit | cells_told q (rest_cells days) cells i l === cells_told q days cells (i + 1Z) l} =
  let d = rest_cells days in cells_told_def q d cells i l; cells_told_def q days cells (i + 1Z) l; one_later i days; cell_asked_def q d i; cell_asked_def q days (i + 1Z);
  match cells, l with _ :: c, _ :: Some _ :: r -> later_told q days c (i + 1Z) r | _ -> ()
let rec (cells_right_told @ total) (q : {q : cells_asked | is_measured q.each && 1Z <= q.fine && q.fine <= 1_000Z}) (cells : t list) (days : {d : day_rain list | days_in d === days_in q.each.days && not (bad_rain d)}) :
    {u : unit | let m = marks_of q cells days in let l = pairs_of m in
      cells_told q days cells 0Z l && points cells m = weighed_scores cells l && behind cells m = weight_told cells l && has_open m === undecided_in l && some_without m === lacking_in l} =
  let m = marks_of q cells days in let l = pairs_of m in marks_of_def q cells days; pairs_of_def m; cells_told_def q days cells 0Z l; points_def cells m; behind_def cells m; weighed_scores_def cells l; weight_told_def cells l; has_open_def m; some_without_def m; undecided_in_def l; lacking_in_def l;
  match cells with
  | [] -> ()
  | w :: c ->
    parted_is [] [] days; let f = only_cell 0Z days in let d = rest_cells days in onto_def [] f; onto_def [] d; Cells_spec.alone_with_def q f; cell_asked_def q days 0Z; let r = cell_asked q days 0Z in
    cell_measured q days 0Z; Gamma_laws.marked_right r; rest_days days; others_in days; cells_right_told q c d; later_told q days c 0Z (pairs_of (marks_of q c d))
let rec (weight_up @ total) (cells : {c : t list | not (bad_weight c)}) (l : t option list) : {u : unit | 0Z <= weight_told cells l} =
  bad_weight_def cells; weight_told_def cells l; match cells, l with w :: c, _ :: _ :: r -> off_def 1Z w 1_000_000_000Z; weight_up c r | _ -> ()
let (area_right @ total) (q : {q : cells_asked | is_measured q.each && 1Z <= q.fine && q.fine <= 1_000Z}) : {u : unit | says_area q (Some 0Z :: area_figures q)} =
  is_measured_def q.each; is_sound_rain_def q.each; let cells = q.each.cells in let days = q.each.days in let m = marks_of q cells days in let l = pairs_of m in let a = Some 0Z :: area_figures q in
  area_figures_def q; says_area_def q a; let k = behind cells m in area_reason_def q m k; cells_right_told q cells days; weight_up cells l;
  if area_reason q m k <> 0Z then ()
  else begin let s = q.each.rain_scale in Score_laws.product_up q.fine k; Score_laws.product_up (q.fine * k) s.b; same_under k q.fine; nearest_right (points cells m * s.a) (q.fine * k * s.b) end
