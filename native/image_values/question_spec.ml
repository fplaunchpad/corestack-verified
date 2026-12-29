(* The answer to a line: that of its question, or 2 alone when it says none. Definition. *)
open Bigint
open Word_spec
open Asked_spec

let[@def] reply (l : word list) : t option list = match reading l with Some n -> Pixel_spec.answer n | None -> Cell_spec.refuse 2Z
