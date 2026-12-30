(* native/watershed_texts asks this name for the answer to a line. The definition is run as it is. *)
open Bigint
open Word_spec

let (quick_reply @ total) (l : word list) : {r : t option list | r === Question_spec.reply l} = Question_spec.reply l
