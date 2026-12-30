(* Section 7 of the rule, entry 326: structures and households of a settlement. Definition.

   A question is [7 326 gaps 0 0 0] and two tables with a line for each record: in the first two bags, the names of the settlement and of the type, and in the
   second the cell of the households. The first table stands where section 10 of native/village_texts has it. *)
open Bigint
open Cell_spec
open Question_spec
open Ask_spec

(* The cells of the records with the key [g], in their order. *)
let[@def] rec members (g : t list) (keys : t list list) (cells : figure list) : figure list =
  match keys, cells with k :: keys, c :: cells -> if Words_spec.order k g = 0Z then c :: members g keys cells else members g keys cells | _ -> []
(* First record, how many records, their households, and how many of these are known. *)
let[@def] group_answer (gaps : t) (first : t) (l : figure list) (rest : t list) : t list = first :: count l :: put (total gaps l) (knowns l :: rest)
let[@def] rec all_answers (gaps : t) (keys : t list list) (cells : figure list) (groups : t list list) : t list =
  match groups with [] -> [] | g :: rest -> group_answer gaps (Rule_spec.place_in g 1Z keys) (members g keys cells) (all_answers gaps keys cells rest)
let[@def] settlements_of (gaps : t) (keys : t list list) (cells : figure list) : t list = all_answers gaps keys cells (Rule_spec.sorted keys)

let[@def] rec households (ys : line list) : figure list = match ys with [] -> [] | y :: rest -> { v = field y.nums 0Z; why = field y.nums 1Z } :: households rest
let[@def] homes_arguments (l : word list) : bool = not (is_odd_arg l 2Z) && is_choice (arg l 2Z)
let[@def] homes_sizes (xs : line list) : bool = how_many xs <= 1_000_000Z && all_short 1_000Z xs
let[@def] homes_ranges (ys : line list) : bool = none_odd ys && cells_right 0Z 10_000_000Z (households ys)
(* The places without a meaning have a 0. *)
let[@def] homes_formed (l : word list) (xs : line list) (ys : line list) : bool = not (odd_args l 3Z 6Z) && arg l 3Z = 0Z && arg l 4Z = 0Z && arg l 5Z = 0Z && are_texts xs && how_many xs = how_many ys
let[@def] homes_reply (l : word list) : t list =
  match tables_behind 6Z [ { g = 0Z; h = 2Z }; { g = 2Z; h = 0Z } ] l with
  | Tables [ Lines xs; Lines ys ] when homes_formed l xs ys ->
    let why = reason (homes_arguments l) (homes_sizes xs) (homes_ranges ys) in if why <> 0Z then [ why ] else 0Z :: settlements_of (arg l 2Z) (Rule_spec.record_keys xs) (households ys)
  | _ -> [ 2Z ]
