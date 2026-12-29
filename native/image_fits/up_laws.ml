(* Each fraction that the questions work with has a lower number above 0. *)
open Bigint
open Frac_spec
open Asked_spec
open Series_spec
open Cells_spec
open Order_laws

let rec (own_up @ total) (w : Window_spec.window) (zeroed : bool) (l : shot list) : {u : unit | all_up (own_in w zeroed l)} =
  own_in_def w zeroed l; all_up_def []; match l with [] -> () | s :: r -> own_up w zeroed r; shot_value_def zeroed s; whole_def 0Z; (match shot_value zeroed s with Some x -> is_up_def x; all_up_def (x :: own_in w zeroed r) | None -> ())
let rec (greens_up @ total) (w : Window_spec.window) (l : seen list) : {u : unit | all_up (greens_in w l)} =
  greens_in_def w l; all_up_def []; match l with [] -> () | s :: r -> greens_up w r; (match s.green with Some v -> whole_def v; is_up_def (whole v); all_up_def (whole v :: greens_in w r) | None -> ())
let rec (qualities_up @ total) (w : Window_spec.window) (l : seen list) : {u : unit | all_up (qualities_in w l)} =
  qualities_in_def w l; all_up_def []; match l with [] -> () | s :: r -> qualities_up w r; (match s.quality with Some v -> whole_def v; is_up_def (whole v); all_up_def (whole v :: qualities_in w r) | None -> ())
let rec (cells_up @ total) (l : cell list) : {u : unit | all_up (errors l) && all_up (all_x l) && all_up (all_y l) && many (errors l) = many_cells l && many (all_x l) = many_cells l && many (all_y l) = many_cells l} =
  errors_def l; all_x_def l; all_y_def l; all_up_def (errors l); all_up_def (all_x l); all_up_def (all_y l); many_def (errors l); many_def (all_x l); many_def (all_y l); many_cells_def l;
  match l with [] -> () | c :: r -> cells_up r; let e = c.actual - c.predicted in let e = if e < 0Z then 0Z - e else e in whole_def e; whole_def c.actual; whole_def c.predicted; is_up_def (whole e); is_up_def (whole c.actual); is_up_def (whole c.predicted)
let rec (with_up @ total) (c : cell) (r : cell list) (l : {l : frac list | all_up l}) : {u : unit | all_up (slopes_with c r l)} =
  slopes_with_def c r l; match r with [] -> () | d :: r -> slope_of_def c d; (match slope_of c d with Some v -> is_up_def v; all_up_def (v :: l); with_up c r (v :: l) | None -> with_up c r l)
let rec (slopes_up @ total) (r : cell list) (l : {l : frac list | all_up l}) : {u : unit | all_up (slopes_in r l)} = slopes_in_def r l; match r with [] -> () | c :: r -> with_up c r l; slopes_up r (slopes_with c r l)
(* The median of such a list is such a fraction. *)
let (middle_up @ total) (l : {l : frac list | all_up l && (match l with [] -> false | _ :: _ -> true)}) : {u : unit | is_up (middle l)} =
  let k = many l in let h = k / 2Z in let s = in_order l in middle_def l; middle_in_def s k; many_up l; let i = if k mod 2Z = 1Z then h + 1Z else h in
  place_is_rank l i; place_is_rank l (h + (if k = 1Z then 1Z else if h + 1Z <= k then 1Z else 0Z)); let x = number s h in let y = number s (h + 1Z) in mean_of_def x y; is_up_def x; is_up_def y; is_up_def (mean_of x y);
  if k mod 2Z = 1Z then () else (let _ : {u : unit | 0Z < x.low * y.low} = () in ())
