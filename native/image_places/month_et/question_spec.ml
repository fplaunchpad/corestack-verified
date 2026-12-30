(* The answer to a line: that of its question, or 2 alone when it says none. Definition. The windows and their refusals are the answer of native/images to a line that is put
   together here, with the zone 0, and the figures are those of native/image_chains_2/month for the question that is handed over. *)
open Bigint
open Word_spec
open Et_asked

let[@def] window_line (c : et) : word list = [ Word (Some 1Z); Word (Some c.way); Word (Some c.w2); Word (Some c.w3); Word (Some c.w4); Word (Some c.w5); Word (Some c.how); Word (Some 0Z) ]
let[@def] figures (c : et) (days : t option list) : t option list =
  let m = Et_spec.chain_of c in let trees = Sheet_spec.trees_of c.stored in Means_spec.figures m (Asked_spec.many trees) (Means_spec.all_valued m trees c.scenes) days
let[@def] answer (c : et) : t option list =
  match Window_spec.windows_reply (window_line c) with
  | _ :: _ :: days -> let why = Et_spec.refusal c (Sheet_spec.trees_of c.stored) in if why <> 0Z then Cell_spec.refuse why else Some 0Z :: figures c days
  | alone -> alone
let[@def] reply (l : word list) : t option list = match et_in l with Some c -> answer c | None -> Cell_spec.refuse 2Z
