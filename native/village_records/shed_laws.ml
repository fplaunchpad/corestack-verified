(* Section 7: the answer of the definition is right by plain.ml. *)
open Bigint
open Cell_spec
open Rule_spec
open Question_spec
open Plain
open Place_laws
open Cell_laws

let rec (own_is @ total) (l : word list) (areas : {x : layer | layer_stands l 5Z 2Z x}) (terrain : layer) (w : t) (last : t) : {u : unit | some_own (sheds areas terrain w last) === own_known l w last} =
  sheds_def areas terrain w last; some_own_def (sheds areas terrain w last); own_known_def l w last;
  if w <= last then begin let v = { l; p = 5Z; f = 2Z; key = w } in kept_even v areas; cell_told v 2Z areas 0Z; is_cell_def v 0Z (cell areas w 0Z); own_is l areas terrain (w + 1Z) last end else ()
[@@decreases if w <= last then last - w + 1Z else 0Z]
let rec (sheds_told @ total) (l : word list) (areas : {x : layer | layer_stands l 5Z 2Z x}) (terrain : {x : layer | layer_stands l (second l) 1Z x}) (w : t)
    (column : {b : bool | b === own_known l 1Z (number_at l 1Z) && 0Z <= number_at l 2Z && number_at l 2Z <= 3Z}) (a : t list)
    (o : {o : t | is_tail a o (labelled (number_at l 2Z) (number_at l 3Z) column (sheds areas terrain w (number_at l 1Z)))}) : {u : unit | sheds_say l w a o} =
  let last = number_at l 1Z in let from = number_at l 2Z in let least = number_at l 3Z in
  sheds_def areas terrain w last; labelled_def from least column (sheds areas terrain w last); sheds_say_def l w a o;
  if last < w then is_tail_def a o []
  else begin
    let v = { l; p = 5Z; f = 2Z; key = w } in let u = { l; p = second l; f = 1Z; key = w } in
    kept_even v areas; kept_even u terrain; cell_told v 2Z areas 0Z; cell_told v 2Z areas 1Z; cell_told u 1Z terrain 0Z;
    is_cell_def v 0Z (cell areas w 0Z); is_cell_def v 1Z (cell areas w 1Z); is_cell_def u 0Z (cell terrain w 0Z);
    let s = { own = cell areas w 0Z; shape = cell areas w 1Z; label = cell terrain w 0Z } in let more = labelled from least column (sheds areas terrain (w + 1Z) last) in
    let c = area from column s in area_def from column s; which_area_def l w; shed_says_def l w a o; let j = which_area l w in
    let k = s.label.v in let plain = k = 0Z || k = 1Z || k = 3Z in let slope = k = 0Z || k = 3Z in
    let f = flag least c s.label plain in let g = flag least c s.label slope in flag_def least c s.label plain; flag_def least c s.label slope;
    missing_def c.why; missing_def s.label.why; known_def 0Z; known_def (one_if plain); known_def (one_if slope); one_if_def plain; one_if_def slope;
    figure_told a o c (put f (put g more)) (why v j) (seen v j);
    let small = seen v j <= least in let reason = if why v j <> 0Z then why v j else if small then 0Z else why u 0Z in let label = seen u 0Z in let other = outside 0Z label 3Z in
    figure_told a (o + 2Z) f (put g more) reason (if small || label = 2Z || other then 0Z else 1Z); figure_told a (o + 4Z) g more reason (if small || label = 1Z || label = 2Z || other then 0Z else 1Z);
    sheds_told l areas terrain (w + 1Z) column a (o + 6Z)
  end
[@@decreases if w <= number_at l 1Z then number_at l 1Z - w + 1Z else 0Z]
