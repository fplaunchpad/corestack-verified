(* The answer to a line. All sections run their definition. *)
open Bigint
open Word_spec

let (quick_reply @ total) (l : word list) : {r : t option list | r === Question_spec.reply l} = Question_spec.reply l
