(* The rule as a whole, said a second time: what is right for a line. Each section has its own file with the same four questions: is it a question, is an
   argument wrong, is a size wrong, is a cell wrong; and with what the figures have to be. *)
open Bigint
open Word_spec
open Plain
open Grid_plain

let[@def] right_in (section : t) (entry : t) (l : word list) (a : t option list) : bool =
  if section = 2Z && entry = 299Z then settled (grid_question l 7Z 15Z 0Z) (Slopes_plain.slopes_argument l) (once_size l) (Slopes_plain.slopes_range l) (Slopes_plain.slopes_says l a) a
  else if section = 3Z && entry = 317Z then settled (grid_question l 12Z 1Z 3Z) (Spells_plain.spells_argument l) (yearly_size l) (Spells_plain.spells_range l) (Spells_plain.spells_says l a) a
  else if section = 4Z && entry = 320Z then settled (grid_question l 10Z 1Z 3Z) (Fish_plain.fish_argument l) (yearly_size l) (Fish_plain.fish_range l) (Fish_plain.fish_says l a) a
  else alone a 2Z
let[@def] right (l : word list) (a : t option list) : bool = if is_number l 0Z && is_number l 1Z then right_in (number_at l 0Z) (number_at l 1Z) l a else alone a 2Z
