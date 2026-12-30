(* What is right for a line: 2 alone when no question is written like this, and else what is right for its question. *)
open Bigint
open Word_spec
open Plain
open Common_plain
open Crop_form

let[@def] right_for (q : crop) (a : t option list) : bool = ends_right (not (Plain_crop.no_question q)) (Plain_crop.checks q) (Plain_crop.says q a) a
let[@def] right (l : word list) (a : t option list) : bool = match crop_in l with None -> alone a 2Z | Some q -> right_for q a
