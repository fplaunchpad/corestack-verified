(* Section 9 a second time: drought years beside other years. Places: 1 weeks, 2 edge, 3 gaps, 4 limit, 5 ratio, 6 on, 7 n, and the years from 8 on, each with the
   cells of the weeks of moderate and of severe drought, a and b, at places p, p + 2, p + 4 and p + 6. *)
open Bigint
open Word_spec
open Plain

let[@def] drought_question (l : word list) : bool = 8Z <= amount l && is_number l 7Z && 0Z <= number_at l 7Z && amount l = 8Z + 8Z * number_at l 7Z
let[@def] drought_argument (l : word list) : bool =
  bad_argument l 1Z 0Z 100Z || bad_argument l 2Z 0Z 1Z || bad_argument l 3Z 0Z 1Z || bad_argument l 4Z 0Z 100_000_000_000_000Z || bad_argument l 5Z 0Z 1Z || bad_argument l 6Z 0Z 1Z
let[@def] drought_size (l : word list) : bool = 201Z <= number_at l 7Z
let[@def] bad_year (l : word list) (p : t) : bool =
  bad_cell l p 0Z 100Z || bad_cell l (p + 2Z) 0Z 100Z || bad_cell l (p + 4Z) (-100_000_000_000_000Z) 100_000_000_000_000Z || bad_cell l (p + 6Z) (-100_000_000_000_000Z) 100_000_000_000_000Z
let[@def] rec drought_range (l : word list) (p : t) (stop : t) : bool = p < stop && (bad_year l p || drought_range l (p + 8Z) stop)
[@@decreases if p < stop then stop - p else 0Z]

(* {1 The years}  Group 0 are the drought years, 1 the other years and 2 those in no group. *)

let[@def] is_drought (l : word list) (p : t) : bool = satisfies (if number_at l 2Z = 0Z then 5Z else 3Z) (number_at l p + number_at l (p + 2Z)) (number_at l 1Z)
let[@def] group_at (l : word list) (p : t) : t = if why l p = 0Z && why l (p + 2Z) = 0Z then (if is_drought l p then 0Z else 1Z) else 2Z
let[@def] rec year_count (l : word list) (g : t) (p : t) (stop : t) : t = if stop <= p then 0Z else year_count l g (p + 8Z) stop + (if group_at l p = g then 1Z else 0Z)
[@@decreases if p < stop then stop - p else 0Z]
(* The first missing number of weeks. *)
let[@def] rec first_week (l : word list) (p : t) (stop : t) : t = if stop <= p then 0Z else or_else (why l p) (or_else (why l (p + 2Z)) (first_week l (p + 8Z) stop))
[@@decreases if p < stop then stop - p else 0Z]

(* {1 What a figure uses}  [set] is 1 for a figure of a, 2 for one of b and 3 for one of both. *)

(* Why a figure cannot use a year, 0 when it can. *)
let[@def] lack (l : word list) (set : t) (p : t) : t = if set = 1Z then why l (p + 4Z) else if set = 2Z then why l (p + 6Z) else or_else (why l (p + 4Z)) (why l (p + 6Z))
let[@def] uses (l : word list) (g : t) (set : t) (p : t) : bool = group_at l p = g && lack l set p = 0Z
let[@def] rec used_count (l : word list) (g : t) (set : t) (p : t) (stop : t) : t = if stop <= p then 0Z else used_count l g set (p + 8Z) stop + (if uses l g set p then 1Z else 0Z)
[@@decreases if p < stop then stop - p else 0Z]
let[@def] rec first_lack (l : word list) (g : t) (set : t) (p : t) (stop : t) : t =
  if stop <= p then 0Z else or_else (if group_at l p = g then lack l set p else 0Z) (first_lack l g set (p + 8Z) stop)
[@@decreases if p < stop then stop - p else 0Z]
(* What the used years add up to, in the column that is [column] places behind the first of a year: 4 for a and 6 for b. *)
let[@def] rec total (l : word list) (g : t) (set : t) (column : t) (p : t) (stop : t) : t =
  if stop <= p then 0Z else total l g set column (p + 8Z) stop + (if uses l g set p then number_at l (p + column) else 0Z)
[@@decreases if p < stop then stop - p else 0Z]

(* The years with both amounts and an a above 0, for the mean of b / a. All the a of them multiplied are a divisor that they share, and b / a is
   b (shared / a) over it. *)
let[@def] has_part (l : word list) (g : t) (p : t) : bool = uses l g 3Z p && 1Z <= number_at l (p + 4Z)
let[@def] rec part_count (l : word list) (g : t) (p : t) (stop : t) : t = if stop <= p then 0Z else part_count l g (p + 8Z) stop + (if has_part l g p then 1Z else 0Z)
[@@decreases if p < stop then stop - p else 0Z]
let[@def] rec shared_divisor (l : word list) (g : t) (p : t) (stop : t) : t = if stop <= p then 1Z else (if has_part l g p then number_at l (p + 4Z) else 1Z) * shared_divisor l g (p + 8Z) stop
[@@decreases if p < stop then stop - p else 0Z]
let[@def] rec part_total (l : word list) (g : t) (shared : t) (p : t) (stop : t) : t =
  if stop <= p then 0Z else part_total l g shared (p + 8Z) stop + (if has_part l g p then number_at l (p + 6Z) * (shared / number_at l (p + 4Z)) else 0Z)
[@@decreases if p < stop then stop - p else 0Z]

(* {1 The figures of a group}  They stand from place [o] on, each with the number of years that it uses. *)

let[@def] reason_of (l : word list) (g : t) (set : t) : t =
  let stop = amount l in let week = first_week l 8Z stop in
  if number_at l 3Z = 0Z && week <> 0Z then week else if year_count l g 8Z stop = 0Z then 5Z else if number_at l 3Z = 1Z && 1Z <= used_count l g set 8Z stop then 0Z else first_lack l g set 8Z stop
let[@def] sign_of (v : t) : t = if v = 0Z then 0Z else if v < 0Z then -1Z else 1Z
let[@def] part_says (l : word list) (a : t option list) (g : t) (o : t) : bool =
  let stop = amount l in let water = total l g 3Z 4Z 8Z stop in let shared = shared_divisor l g 8Z stop in let n = part_count l g 8Z stop in
  if number_at l 5Z = 0Z then is_quotient a o (or_else (reason_of l g 3Z) (no_answer_if (water <= 0Z))) (total l g 3Z 6Z 8Z stop * 1_000_000Z) water
  else is_quotient a o (or_else (reason_of l g 3Z) (no_answer_if (n = 0Z))) (part_total l g shared 8Z stop * 1_000_000Z) (n * shared)
(* The amount that is lost from a to b, over the used years. *)
let[@def] fall (l : word list) (g : t) : t = total l g 3Z 4Z 8Z (amount l) - total l g 3Z 6Z 8Z (amount l)
let[@def] drop_reason (l : word list) (g : t) : t = or_else (reason_of l g 3Z) (no_answer_if (total l g 3Z 4Z 8Z (amount l) <= 0Z))
let[@def] group_figures_say (l : word list) (a : t option list) (g : t) (o : t) : bool =
  let stop = amount l in let ka = used_count l g 1Z 8Z stop in let kb = used_count l g 2Z 8Z stop in let kab = used_count l g 3Z 8Z stop in let all = total l g 1Z 4Z 8Z stop in
  gives a o (year_count l g 8Z stop) && is_quotient a (o + 1Z) (reason_of l g 1Z) all ka && gives a (o + 3Z) ka && is_figure a (o + 4Z) (reason_of l g 1Z) (sign_of all) && gives a (o + 6Z) ka
  && is_quotient a (o + 7Z) (reason_of l g 2Z) (total l g 2Z 6Z 8Z stop) kb && gives a (o + 9Z) kb && part_says l a g (o + 10Z) && gives a (o + 12Z) kab
  && is_quotient a (o + 13Z) (drop_reason l g) (fall l g * 1_000_000Z) (total l g 3Z 4Z 8Z stop) && gives a (o + 15Z) kab

(* {1 The groups beside each other}  The mean of the other years less that of the drought years is [ahead_by] over the product of the numbers of years. *)

let[@def] ahead_by (l : word list) : t =
  let stop = amount l in total l 1Z 1Z 4Z 8Z stop * used_count l 0Z 1Z 8Z stop - total l 0Z 1Z 4Z 8Z stop * used_count l 1Z 1Z 8Z stop
let[@def] beside_say (l : word list) (a : t option list) (o : t) : bool =
  let stop = amount l in let nd = used_count l 0Z 1Z 8Z stop in let no = used_count l 1Z 1Z 8Z stop in let all = total l 1Z 1Z 4Z 8Z stop in let r = or_else (reason_of l 0Z 1Z) (reason_of l 1Z 1Z) in
  is_quotient a o r (ahead_by l) (nd * no) && is_figure a (o + 2Z) r (flag (number_at l 4Z * (nd * no) < ahead_by l))
  && is_quotient a (o + 4Z) (or_else r (no_answer_if (all <= 0Z))) (ahead_by l * 1_000_000Z) (all * nd)
  && (if number_at l 6Z = 0Z then is_figure a (o + 6Z) (or_else (drop_reason l 0Z) (drop_reason l 1Z)) (sign_of (fall l 0Z * total l 1Z 3Z 4Z 8Z stop - fall l 1Z * total l 0Z 3Z 4Z 8Z stop))
      else is_figure a (o + 6Z) (or_else (reason_of l 0Z 3Z) (reason_of l 1Z 3Z)) (sign_of (fall l 0Z * used_count l 1Z 3Z 8Z stop - fall l 1Z * used_count l 0Z 3Z 8Z stop)))
let[@def] drought_says (l : word list) (a : t option list) : bool =
  size a = 42Z && gives a 1Z (year_count l 2Z 8Z (amount l)) && group_figures_say l a 0Z 2Z && group_figures_say l a 1Z 18Z && beside_say l a 34Z
