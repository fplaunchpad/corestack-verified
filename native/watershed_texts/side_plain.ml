(* Section 5 a second time: on which side of a centre a place lies. Places: 1 axis, 2 and 4 the longitude and the latitude of the centre, 6 and 8 those of the
   place. *)
open Bigint
open Word_spec
open Plain

let[@def] side_question (l : word list) : bool = amount l = 10Z
let[@def] side_argument (l : word list) : bool = bad_argument l 1Z 0Z 1Z
let[@def] side_range (l : word list) : bool =
  bad_cell l 2Z (-180_000_000_000Z) 180_000_000_000Z || bad_cell l 6Z (-180_000_000_000Z) 180_000_000_000Z || bad_cell l 4Z (-90_000_000_000Z) 90_000_000_000Z || bad_cell l 8Z (-90_000_000_000Z) 90_000_000_000Z

(* The number is one of these three. *)
let[@def] among (v : t) (i : t) (j : t) (k : t) : bool = v = i || v = j || v = k
(* Both hold, or none. *)
let[@def] alike (b : bool) (c : bool) : bool = if b then c else not c
(* The numbers that have north in their name are 8, 1 and 2, those with south 4, 5 and 6, those with east 2, 3 and 4, and those with west 6, 7 and 8. *)
let[@def] is_side (l : word list) (v : t) : bool =
  0Z <= v && v <= 8Z && alike (among v 8Z 1Z 2Z) (number_at l 4Z < number_at l 8Z) && alike (among v 4Z 5Z 6Z) (number_at l 8Z < number_at l 4Z)
  && alike (among v 2Z 3Z 4Z) (number_at l 2Z < number_at l 6Z) && alike (among v 6Z 7Z 8Z) (number_at l 6Z < number_at l 2Z)
let[@def] side_says (l : word list) (a : t option list) : bool =
  size a = 3Z && is_figure_that a 1Z (first_why l 2Z 10Z)
    (if number_at l 1Z = 0Z && (number_at l 2Z = number_at l 6Z || number_at l 4Z = number_at l 8Z) then value a 1Z = 0Z else is_side l (value a 1Z))
