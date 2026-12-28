(* What is seen from each row, kept in one list for each row. For the code of around.ml. *)
open File_spec
open Answer_spec

type glass = { file : bytes; form : Window_spec.shape }
let[@def] rec same (l : int list) (m : int list) = match l, m with [], [] -> true | a :: l, b :: m -> a = b && same l m | _ -> false
let[@def] is_view (k : glass) (r : int) (l : int list) = same l (Window.view (lens_at k.file k.form r))
let[@def] views (k : glass) (a : int list iarray) = Iarray.length a = rows k.file && Fill.every (is_view k) a 0 (rows k.file)
