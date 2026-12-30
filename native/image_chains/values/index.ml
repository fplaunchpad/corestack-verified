(* native/watershed_texts asks this name for the answer to a line. A median is found by the quick sorting of native/image_fits, and all else of the definition is
   run as it is. *)
open Bigint
open Word_spec
open Chain_spec

(* The quick sorting is for lower numbers above 0. The laws say that a question which is not refused has no others, and here that is looked at. *)
let (median_of @ total) (d : Frac_spec.frac list) : {v : Frac_spec.frac | v === Frac_spec.middle d} = if Order_laws.all_up d then Sorting.quick_middle d else Frac_spec.middle d
let (two_of @ total) (d : Frac_spec.frac list) : {v : Means_spec.two | v === Means_spec.two_middle d} =
  ghost_ (Means_spec.two_middle_def d); let l = Means_spec.sizes d in let k = Frac_spec.many l in Means_spec.two_in (if Order_laws.all_up l then Sorting.sorted_part l k else Frac_spec.in_order l) k
let rec (quick_figures @ total) (c : chain) (l : Image_spec.seen list) (days : t option list) : {r : t option list | r === Means_spec.figures c l days} =
  ghost_ (Means_spec.figures_def c l days);
  match days with
  | Some from :: Some behind :: r ->
    let s = Means_spec.within c.zone { Window_spec.from; behind } l in let rest = quick_figures c l r in
    (match c.what with
      | Of_means -> Means_spec.of_means c s rest
      | Average -> Means_spec.of_indices c s rest
      | Squared ->
        ghost_ (Means_spec.of_indices_def c s rest); let d = Means_spec.all_index s in let k = Frac_spec.many d in let n = Means_spec.many_seen s in let counts = Some n :: Some k :: rest in
        if n = 0Z then Means_spec.none 1Z counts else if k = 0Z then Means_spec.none 2Z counts else Means_spec.of_two (two_of d) c.scale counts
      | Middle ->
        ghost_ (Means_spec.of_indices_def c s rest); let d = Means_spec.all_index s in let k = Frac_spec.many d in let n = Means_spec.many_seen s in let counts = Some n :: Some k :: rest in
        if n = 0Z then Means_spec.none 1Z counts else if k = 0Z then Means_spec.none 2Z counts else Means_spec.given (median_of d) c.scale counts)
  | _ -> []
let (quick_reply @ total) (l : word list) : {r : t option list | r === Question_spec.reply l} =
  ghost_ (Question_spec.reply_def l);
  match chain_in l with
  | None -> Cell_spec.refuse 2Z
  | Some c ->
    ghost_ (Question_spec.answer_def c);
    if not (Image_spec.is_even c c.shots) then Cell_spec.refuse 2Z
    else match Window_spec.windows_reply (Question_spec.window_line c) with
      | _ :: _ :: days -> let why = Image_spec.refusal c in if why <> 0Z then Cell_spec.refuse why else Some 0Z :: quick_figures c (Image_spec.all_seen c c.shots) days
      | alone -> alone
