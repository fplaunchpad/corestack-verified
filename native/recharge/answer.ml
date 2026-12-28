(* The reply to the numbers of a line. The figures of sections 2 and 3 come from the code of stream.ml and raster.ml, the others from the
   definition itself. *)
open Bigint
open Question_spec

let (of_question @ total) (q : question) : {a : t list | a === (let why = refusal q in if why <> 0Z then why :: detail q why else 0Z :: answer q)} =
  let why = refusal q in
  ghost_ (answer_def q; refusal_def q);
  if why <> 0Z then why :: detail q why
  else match q with
    | Lengths (g, r, s) -> let f = Stream.figures g r s in 0Z :: f
    | Map m -> let f = Raster.figures m in 0Z :: f
    | _ -> let f = answer q in 0Z :: f
let (reply_of @ total) (l : t list option) : {a : t list | a === reply l} =
  ghost_ (reply_def l);
  match l with
  | None -> [ 1Z ]
  | Some l -> (match read l with None -> [ 2Z ] | Some q -> of_question q)
