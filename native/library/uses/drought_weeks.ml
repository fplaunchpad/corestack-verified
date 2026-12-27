(* Entry 291, drought-label-counts: how many weeks of a year have each class of drought. The
   label of a year is a text with one digit for each week, here its character codes. *)

(* The code of the digit 0 is 48. *)
let (weeks @ total) (label : int iarray) (kind : int) : {n : int | n = Mode.votes label (48 + kind) (Iarray.length label)} =
  Mode.votes_of label (48 + kind)
