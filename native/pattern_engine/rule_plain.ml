(* The rule as a whole, said a second time: what is right for a line. A number of watersheds that is a number or the mark and out of its range is Argument before
   anything else is looked at. *)
open Bigint
open Word_spec
open Plain

let[@def] is_engine (l : word list) : bool = is_number l 0Z && number_at l 0Z = 5Z && is_number l 1Z && number_at l 1Z = 315Z
let[@def] engine_right (l : word list) (a : t option list) : bool =
  if is_number l 2Z || is_mark l 2Z then
    if bad_argument l 2Z 0Z 100_000Z then alone a 11Z
    else settled (Lines_plain.can_be_read l) (Lines_plain.engine_argument l) (Lines_plain.engine_size l) (Lines_plain.engine_range l) (Patterns_plain.engine_says l a) a
  else alone a 2Z
let[@def] right (l : word list) (a : t option list) : bool = if is_engine l then engine_right l a else alone a 2Z
