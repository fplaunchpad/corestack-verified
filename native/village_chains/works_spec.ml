(* Section 5 of the rule, entry 324: irrigation and works of a village. Definition.

   A question is [5 324 gaps absent low high top low high top F] and a table with a line for each village. The first low, high and top are for irrigation. A line
   has the cells of the index of irrigation, of organic farming and of the F numbers of works, and one bag, the name. *)
open Bigint
open Cell_spec
open Question_spec
open Ask_spec

(* The name comes first. Without one the number counts, and when this is missing too the reason is that of the number. *)
let[@def] irrigation (low : t) (high : t) (top : t) (name : bag) (index : figure) : figure =
  let c = Rule_spec.class_of 2Z low high top name index.v in if c.why = 4Z then missing index.why else c
let[@def] works_class (low : t) (high : t) (top : t) (works : figure) : figure = if works.why <> 0Z then missing works.why else Rule_spec.class_of 1Z low high top Blank works.v
(* The mean of two values: the index of organic farming, and 10,000 times the score of the works. *)
let[@def] village_score (organic : figure) (works : figure) : figure = over (first_missing [ organic; works ]) (nearest (organic.v + 10_000Z * Rule_spec.score works) 2Z)

let[@def] village (l : word list) (x : line) (rest : t list) : t list =
  match cells_of x.nums with
  | index :: more ->
    (match more with
     | organic :: numbers ->
       let numbers = all_filled (arg l 3Z) numbers in let works = total (arg l 2Z) numbers in let c = works_class (arg l 7Z) (arg l 8Z) (arg l 9Z) works in
       put (village_score organic c) (Rule_spec.put_class (irrigation (arg l 4Z) (arg l 5Z) (arg l 6Z) x.one index) (Rule_spec.put_class c (put works (knowns numbers :: rest))))
     | [] -> rest)
  | [] -> rest
let[@def] rec villages (l : word list) (xs : line list) : t list = match xs with [] -> [] | x :: rest -> village l x (villages l rest)

let[@def] limits_right (low : t) (high : t) (top : t) : bool = from_to 0Z low 1_000_000_000Z && from_to 0Z high 1_000_000_000Z && low <= high && is_choice top
let[@def] works_arguments (l : word list) : bool =
  not (odd_args l 2Z 10Z) && is_choice (arg l 2Z) && is_choice (arg l 3Z) && limits_right (arg l 4Z) (arg l 5Z) (arg l 6Z) && limits_right (arg l 7Z) (arg l 8Z) (arg l 9Z)
let[@def] works_sizes (l : word list) (xs : line list) : bool = from_to 1Z (how_many xs) 100_000Z && from_to 1Z (arg l 10Z) 1_000Z && all_short 1_000Z xs
let[@def] rec villages_right (xs : line list) : bool = match xs with [] -> true | x :: rest -> cells_right 0Z 1_000_000Z (cells_of x.nums) && villages_right rest
let[@def] works_ranges (xs : line list) : bool = none_odd xs && villages_right xs
let[@def] works_reply (l : word list) : t list =
  let f = arg l 10Z in
  if is_odd_arg l 10Z || f < 0Z then [ 2Z ]
  else
    match tables_behind 11Z [ { g = 4Z + 2Z * f; h = 1Z } ] l with
    | Tables [ Lines xs ] when are_texts xs -> let why = reason (works_arguments l) (works_sizes l xs) (works_ranges xs) in if why <> 0Z then [ why ] else 0Z :: villages l xs
    | _ -> [ 2Z ]
