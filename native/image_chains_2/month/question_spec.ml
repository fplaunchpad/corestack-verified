(* The answer to a line: that of its question, or 2 alone when it says none. Definition. The windows and their refusals are the answer of native/images to a line
   that is put together here, with the zone 0. *)
open Bigint
open Word_spec
open Chain_spec

let[@def] window_line (c : chain) : word list = [ Word (Some 1Z); Word (Some c.way); Word (Some c.w2); Word (Some c.w3); Word (Some c.w4); Word (Some c.w5); Word (Some c.how); Word (Some 0Z) ]
let[@def] answer (c : chain) : t option list =
  match Window_spec.windows_reply (window_line c) with
  | _ :: _ :: days ->
    let trees = Sheet_spec.trees_of c.stored in let why = Means_spec.refusal c trees in
    if why <> 0Z then Cell_spec.refuse why else Some 0Z :: Means_spec.figures c (Asked_spec.many trees) (Means_spec.all_valued c trees c.scenes) days
  | alone -> alone
let[@def] reply (l : word list) : t option list = match chain_in l with Some c -> answer c | None -> Cell_spec.refuse 2Z
