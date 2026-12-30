(* native/watershed_texts asks this name for the answer to a line. The definition is run as it is, but for the figures: those of quick.ml are the same. *)
open Bigint
open Word_spec
open Crop_form

let (quick_answer @ total) (q : crop) : {r : t option list | r === Question_spec.answer q} =
  ghost_ (Question_spec.answer_def q);
  if not (Crop_spec.is_even q) then Cell_spec.refuse 2Z else let why = Crop_spec.refusal q in if why <> 0Z then Cell_spec.refuse why else Some 0Z :: Quick.quick_figures q
let (quick_reply @ total) (l : word list) : {r : t option list | r === Question_spec.reply l} =
  ghost_ (Question_spec.reply_def l); match crop_in l with Some q -> quick_answer q | None -> Cell_spec.refuse 2Z
