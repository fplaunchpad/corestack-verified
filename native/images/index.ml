(* The answer to a line, with the values for a percentile sorted by merging. All other questions run their definition. *)
open Bigint
open Word_spec

let (quick_sorted @ total) (q : Figure_spec.asked) (l : t list) : {r : t list | r === Figure_spec.sorted_for q l} = ghost_ (Figure_spec.sorted_for_def q l); if q.what = 4Z then Sorting.quick_order l else []
let (quick_figure @ total) (l : word list) : {r : t option list | r === Figure_spec.figure_reply l} =
  ghost_ (Figure_spec.figure_reply_def l);
  match Figure_spec.figure_read l with
  | None -> Cell_spec.refuse 2Z
  | Some { asked = q; given } ->
    let known = Figure_spec.known_values given in let images = Figure_spec.all_of given in let why = Figure_spec.figure_refusal q images known in
    if why <> 0Z then Cell_spec.refuse why
    else let kept = Figure_spec.kept_values q.above known in Some 0Z :: Figure_spec.figure_put q images (Figure_spec.long_ known) kept (quick_sorted q kept)
let (quick_reply @ total) (l : word list) : {r : t option list | r === Question_spec.reply l} =
  ghost_ (Question_spec.reply_def l);
  match l with Word (Some k) :: _ when k = 3Z -> quick_figure l | _ -> Question_spec.reply l
