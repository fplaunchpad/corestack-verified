(* The answer to a line: the first word says which question it is. Definition. README.md has the formats as tables. *)
open Bigint
open Word_spec

let[@def] reply (l : word list) : t option list =
  match l with
  | Word (Some k) :: _ ->
    if k = 1Z then Window_spec.windows_reply l
    else if k = 2Z then Window_spec.images_reply l
    else if k = 3Z then Figure_spec.figure_reply l
    else if k = 4Z then Class_spec.class_reply l
    else if k = 5Z then Month_spec.month_reply l
    else if k = 6Z then Value_spec.difference_reply l
    else if k = 7Z then Value_spec.speed_reply l
    else if k = 8Z then Value_spec.valid_reply l
    else if k = 9Z then Gap_spec.gap_reply l
    else if k = 10Z then Figures_spec.drawn_reply l
    else if k = 11Z then Months_spec.cell_reply l
    else Cell_spec.refuse 2Z
  | _ -> Cell_spec.refuse 2Z
