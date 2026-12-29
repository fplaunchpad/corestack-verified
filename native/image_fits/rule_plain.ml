(* What is right for a line: 2 alone when no question is written like this, and else what is right for its question. *)
open Bigint
open Word_spec
open Asked_spec
open Common_plain

let[@def] checks_of (n : question) : check list = match n with Series q -> Plain_series.series_checks q | Rings q -> Plain_rings.rings_checks q | Cells q -> Plain_cells.cells_checks q
let[@def] says (n : question) (a : t option list) : bool = match n with Series q -> Plain_series.says_series q a | Rings q -> Plain_rings.says_rings q a | Cells q -> Plain_cells.says_cells q a
let[@def] right_for (n : question) (a : t option list) : bool = ends_right true (checks_of n) (says n a) a
let[@def] right (l : word list) (a : t option list) : bool = match reading l with None -> Plain.alone a 2Z | Some n -> right_for n a
