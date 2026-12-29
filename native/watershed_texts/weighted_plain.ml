(* Section 17, entry 312, a second time: weighted weeks. Places: 4 weeks, 5 edge, and from 6 on for each watershed and year three numbers of weeks. *)
open Bigint
open Word_spec
open Plain
open Grid_plain

(* Severe weeks count three times and moderate ones twice, and 1 + 2 + 3 is 6. *)
let[@def] weighted_item (l : word list) (p : t) : item =
  Figure (or_else (why l p) (or_else (why l (p + 2Z)) (why l (p + 4Z))), 10_000Z * (number_at l p + 2Z * number_at l (p + 2Z) + 3Z * number_at l (p + 4Z)), 6Z)
let[@def] drought_item (l : word list) (p : t) : item =
  let bad = number_at l (p + 2Z) + number_at l (p + 4Z) in
  Figure (or_else (why l (p + 2Z)) (why l (p + 4Z)), flag (number_at l 4Z < bad || (number_at l 4Z = bad && number_at l 5Z = 0Z)), 1Z)
let[@def] rec weighted_items (l : word list) (p : t) (n : t) : item list = if n <= 0Z then [] else weighted_item l p :: drought_item l p :: weighted_items l (p + 6Z) (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]

let[@def] weighted_argument (l : word list) : bool = bad_argument l 4Z 0Z 100Z || bad_argument l 5Z 0Z 1Z
let[@def] weighted_range (l : word list) : bool = some_bad l 6Z (amount l) 0Z 100Z
let[@def] weighted_says (l : word list) (a : t option list) : bool = shows a 1Z (weighted_items l 6Z (number_at l 2Z * number_at l 3Z))
