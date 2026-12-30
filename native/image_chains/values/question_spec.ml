(* The answer to a line: that of its question, or 2 alone when it says none. Definition. The windows and their refusals are the answer of native/images to a line
   that is put together here. *)
open Bigint
open Word_spec
open Chain_spec

let[@def] window_line (c : chain) : word list =
  [ Word (Some 1Z); Word (Some c.way); Word (Some c.w2); Word (Some c.w3); Word (Some c.w4); Word (Some c.w5); Word (Some c.how); Word (Some c.zone) ]
let[@def] answer (c : chain) : t option list =
  if not (Image_spec.is_even c c.shots) then Cell_spec.refuse 2Z
  else match Window_spec.windows_reply (window_line c) with
    | _ :: _ :: days -> let why = Image_spec.refusal c in if why <> 0Z then Cell_spec.refuse why else Some 0Z :: Means_spec.figures c (Image_spec.all_seen c c.shots) days
    | alone -> alone
let[@def] reply (l : word list) : t option list = match chain_in l with Some c -> answer c | None -> Cell_spec.refuse 2Z
