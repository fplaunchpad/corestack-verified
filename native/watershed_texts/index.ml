(* The answer to a line, with the features of section 6 sorted by merging. All other sections run their definition. *)
open Bigint
open Word_spec

let (quick_largest @ total) (l : word list) : {r : t option list | r === Largest_spec.largest_reply l} =
  ghost_ (Largest_spec.largest_reply_def l);
  match l with
  | _ :: least :: top :: Word (Some there) :: Word (Some n) :: rest ->
    if not (((there = 1Z && 0Z <= n) || (there = 0Z && n = 0Z)) && Cell_spec.words rest = 2Z * n) then Cell_spec.refuse 2Z
    else if not (Cell_spec.is_from_to 0Z least 100_000_000_000_000Z && Cell_spec.is_from_to 0Z top 1_000_000Z) then Cell_spec.refuse 11Z
    else if 1_000_000Z < n then Cell_spec.refuse 12Z
    else
      let areas = Cell_spec.cells_of rest in
      if not (Cell_spec.are_cells 0Z 100_000_000_000_000Z areas) then Cell_spec.refuse 13Z
      else Some 0Z :: (if there = 0Z then Largest_spec.no_features () else Largest_spec.chosen (Cell_spec.number top) areas (Sorting.quick (Largest_spec.large (Cell_spec.number least) 1Z areas)))
  | _ -> Cell_spec.refuse 2Z
let (quick_reply @ total) (l : word list) : {r : t option list | r === Question_spec.reply l} =
  let q = Pattern_spec.with_published l in
  ghost_ (Question_spec.reply_def l; Question_spec.ask_def q);
  match q with Word (Some k) :: _ when k = 6Z -> quick_largest q | _ -> Question_spec.ask q
