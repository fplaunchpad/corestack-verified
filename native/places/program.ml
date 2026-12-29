(* What run.ml asks for: the lines of the answer to a file, and the characters of each line. *)
open Answer_spec
module View = Vox_string_view

let (lines @ total) (s : string) : {l : Shape_spec.cell list list | l === answer (View.contents s)} = Answer_code.answer_of s
let (line @ total) (l : Shape_spec.cell list) : {o : int list | o === line_text l []} = Answer_code.line_of l []
