(* Section 17, entry 298, a second time: does the landform differ. Places: 4 w, 5 on, 6 limit, 7 gaps, and from 8 on for each watershed six cells, 12 places: its area
   and its five shares. In the answer the means of all watersheds stand from place 15 on. *)
open Bigint
open Word_spec
open Plain
open Rows_plain
open Grid_plain

(* Share [k] of all watersheds, from 1 plains to 5 hill slopes, beside their areas. *)
let[@def] tehsil_row (l : word list) (k : t) : row = { x = 8Z + 2Z * k; x_step = 12Z; y = 8Z; y_step = 12Z; n = number_at l 2Z }
let[@def] tehsil_mean (l : word list) (a : t option list) (k : t) : bool =
  let r = tehsil_row l k in let all = weights l r 1Z in is_quotient a (13Z + 2Z * k) (or_else (row_why l r (number_at l 7Z)) (no_answer_if (all <= 0Z))) (products l r 1Z) all

(* The question of section 7 with the shares of the watershed, as they stand in the line, and the means that the answer gives. *)
let[@def] rec words_from (l : word list) (p : t) (n : t) (rest : word list) : word list = if n <= 0Z then rest else word_at l p :: words_from l (p + 1Z) (n - 1Z) rest
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec values_from (a : t option list) (o : t) (n : t) : word list = if n <= 0Z then [] else Word (out a o) :: values_from a (o + 1Z) (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]
let[@def] mix_line (l : word list) (a : t option list) : word list =
  Word (Some 7Z) :: word_at l 5Z :: word_at l 6Z :: Word (Some 5Z) :: Word (Some 5Z) :: words_from l (12Z * number_at l 4Z - 2Z) 10Z (values_from a 15Z 10Z)
let[@def] rec first_values (n : t) (a : t option list) : t option list = if n <= 0Z then [] else match a with [] -> [] | v :: rest -> v :: first_values (n - 1Z) rest

let[@def] apart_argument (l : word list) : bool = bad_argument l 4Z 1Z (number_at l 2Z) || bad_argument l 5Z 0Z 1Z || bad_argument l 6Z 0Z 1_000Z || bad_argument l 7Z 0Z 1Z
let[@def] bad_form (l : word list) (p : t) : bool = bad_in_watersheds l p 2Z 1Z 12Z (number_at l 2Z) 0Z 1_000_000Z
let[@def] apart_range (l : word list) : bool = bad_areas l 8Z 2Z 1Z 12Z || bad_form l 10Z || bad_form l 12Z || bad_form l 14Z || bad_form l 16Z || bad_form l 18Z
(* The first values are an answer to that question, and the means are right. *)
let[@def] apart_says (l : word list) (a : t option list) : bool =
  size a = 25Z && Mix_plain.mix_says (mix_line l a) (first_values 15Z a) && tehsil_mean l a 1Z && tehsil_mean l a 2Z && tehsil_mean l a 3Z && tehsil_mean l a 4Z && tehsil_mean l a 5Z
