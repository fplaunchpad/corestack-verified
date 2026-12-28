(* Sections 3 to 6 of the rule a second time, about the numbers of a line and the numbers of its answer. Nothing of the definition is used
   here, not its types either: which number is what is said by its place alone. Number 0 is the first of a line. The laws join the two.

   [l] are the numbers of a line of the input, [a] those of the line that is given out for it, with the 0 in front. *)
open Bigint

(* {1 The numbers of a list} *)

let[@def] rec amount (l : t list) : t = match l with [] -> 0Z | _ :: rest -> amount rest + 1Z
(* 0 behind the end. *)
let[@def] rec number_at (l : t list) (i : t) : t = match l with [] -> 0Z | v :: rest -> if i <= 0Z then v else number_at rest (i - 1Z)
let[@def transparent] agree (a : bool) (b : bool) = if a then b else not b
let[@def transparent] within (low : t) (v : t) (high : t) = low <= v && v <= high
(* -10^18 is a number that is missing. *)
let[@def transparent] gone (v : t) = v + 1_000_000_000_000_000_000Z = 0Z
let[@def] odd (low : t) (high : t) (v : t) : bool = not (gone v) && (v < low || high < v)
(* Some number at the places [i], [i] + [step] and so on before [stop] is there and not from [low] to [high]. *)
let[@def] rec some_odd (l : t list) (i : t) (stop : t) (step : t) (low : t) (high : t) : bool =
  i < stop && 1Z <= step && (odd low high (number_at l i) || some_odd l (i + step) stop step low high)
[@@decreases if i < stop then stop - i else 0Z]
(* Of two numbers that stand together, the first at a place [i], [i] + 2 and so on before [stop], one is missing and the other is not. *)
let[@def] rec some_single (l : t list) (i : t) (stop : t) : bool =
  i < stop && ((gone (number_at l i) && not (gone (number_at l (i + 1Z)))) || (not (gone (number_at l i)) && gone (number_at l (i + 1Z))) || some_single l (i + 2Z) stop)
[@@decreases if i < stop then stop - i else 0Z]

(* {1 Which lines are a question} *)

let[@def] is_question (l : t list) : bool =
  let n = amount l in let section = number_at l 0Z in
  (section = 3Z && 4Z <= n && within 0Z (number_at l 1Z) 2Z)
  || (section = 4Z && 8Z <= n && within 0Z (number_at l 1Z) 2Z && within 0Z (number_at l 2Z) 1Z && within 0Z (number_at l 3Z) 1Z && not (number_at l 7Z <= 0Z))
  || (section = 5Z && 4Z <= n)
  || (section = 6Z && 4Z <= n && within 0Z (number_at l 2Z) 1Z)

(* {1 Why a question is refused}  Each reason alone. *)

let[@def] wrong (l : t list) (why : t) : bool =
  let v (i : t) = number_at l i in let n = amount l in
  if why = 31Z then v 2Z <= 1_899Z || 2_099Z <= v 2Z
  else if why = 32Z then n < 16Z || 16Z < n
  else if why = 33Z then some_odd l 4Z n 1Z 0Z 1_000_000Z
  else if why = 34Z then odd 0Z 30_000Z (v 3Z)
  else if why = 41Z then n < 44Z || 44Z < n
  else if why = 42Z then some_odd l 8Z n 3Z 0Z 1_000_000Z || some_odd l 9Z n 3Z 0Z 1_000_000Z
  else if why = 43Z then some_odd l 10Z n 3Z 0Z 50_000_000_000_000_000Z
  else if why = 44Z then
    odd 0Z 1_000_000_000Z (v 4Z) || odd 0Z 1_000_000_000Z (v 5Z)
    || (v 6Z + 1_000_000_000_000_000_000Z * v 7Z <> 0Z && (v 6Z <= -1Z || 20_000_000_000_000_000_000Z * v 7Z < v 6Z))
  else if why = 51Z || why = 61Z then v 1Z <= 0Z || 5Z <= v 1Z
  else if why = 52Z then v 2Z <= 0Z || 5Z <= v 2Z
  else if why = 53Z || why = 62Z then 1_001Z <= v 3Z
  else if why = 54Z || why = 63Z then n - 4Z < 8Z * v 3Z || 8Z * v 3Z < n - 4Z
  else if why = 55Z || why = 64Z then some_odd l 4Z n 2Z 0Z 10_000Z || some_odd l 5Z n 2Z 0Z 2Z
  else if why = 56Z || why = 65Z then some_single l 4Z n
  else false

(* The reasons of a section are numbered from ten times its number and 1 on, in the order of the rule. *)
let[@def] last_reason (section : t) : t = if section = 3Z then 34Z else if section = 4Z then 44Z else if section = 5Z then 56Z else 65Z
(* None of the reasons [from] to [last] holds. *)
let[@def] rec none_holds (l : t list) (from : t) (last : t) : bool = last < from || (not (wrong l from) && none_holds l (from + 1Z) last)
[@@decreases if from <= last then last + 1Z - from else 0Z]
let[@def] is_refused (l : t list) (why : t) : bool =
  let s = number_at l 0Z in within (10Z * s + 1Z) why (last_reason s) && wrong l why && none_holds l (10Z * s + 1Z) (why - 1Z)
let[@def] is_accepted (l : t list) : bool = let s = number_at l 0Z in none_holds l (10Z * s + 1Z) (last_reason s)

(* {1 Rounding}  [m] is the nearest whole number to [a] / [b], a half up: a / b - 1/2 < m <= a / b + 1/2. *)

let[@def] rounds (a : t) (b : t) (m : t) : bool = 2Z * a - b < 2Z * (m * b) && 2Z * (m * b) <= 2Z * a + b

(* {1 Section 3}  [3 gaps y x] and 12 AET. The month at place i of the crop year stands at place 3 + i. The answer has the rounded month at
   place i, the year at 13, the number of months at 14, the exact month at 14 + i, and the exact year at 27 over 28. *)

(* {2 The numbers of the correction, from the formula}  Twice the sine of 30 degrees times [m], as [plain] + [root] times the root of 3. *)

type surd = { plain : t; root : t }
let[@def] sine (m : t) : surd =
  if m = 1Z || m = 5Z then { plain = 1Z; root = 0Z } else if m = 2Z || m = 4Z then { plain = 0Z; root = 1Z } else if m = 3Z then { plain = 2Z; root = 0Z }
  else if m = 7Z || m = 11Z then { plain = -1Z; root = 0Z } else if m = 8Z || m = 10Z then { plain = 0Z; root = -1Z } else if m = 9Z then { plain = -2Z; root = 0Z }
  else { plain = 0Z; root = 0Z }
(* A cosine is the sine of 90 degrees more. *)
let[@def] cosine (m : t) : surd = sine (if m <= 9Z then m + 3Z else m - 9Z)
(* 0.65 - 0.0819421836584 sine - 0.47 cosine to the nearest 10^-10, when the root of 3 is [root3] / 10^16. *)
let[@def] formula (root3 : t) (m : t) : t =
  let tens = 10_000_000_000_000_000Z in
  let part (factor : t) (s : surd) = factor * (s.plain * tens + s.root * root3) in
  (13_000_000_000_000Z * tens - part 819_421_836_584Z (sine m) - part 4_700_000_000_000Z (cosine m) + 1_000Z * tens) / (2_000Z * tens)
(* That of the month at place [i]. *)
let[@def] factor (i : t) : t = formula 17_320_508_075_688_772Z (if i < 7Z then i + 6Z else i - 6Z)

(* {2 Days}  The crop years that are taken end in 1901 to 2099, and there every fourth year is a leap year. *)

let[@def] leap_day (y : t) : t = if (y + 1Z) mod 4Z = 0Z then 1Z else 0Z
let[@def] month_length (y : t) (i : t) : t = if i = 8Z then 28Z + leap_day y else if i = 3Z || i = 5Z || i = 10Z || i = 12Z then 30Z else 31Z

let[@def] exact_at (a : t list) (i : t) : t = number_at a (14Z + i)
let[@def] month_says (l : t list) (a : t list) (i : t) : bool =
  let aet = number_at l (3Z + i) in let x = number_at l 3Z in
  if gone aet || gone x then gone (exact_at a i) && gone (number_at a i)
  else exact_at a i = 10_000_000_000Z * aet + factor i * x && rounds (exact_at a i) 10_000_000_000Z (number_at a i)
let[@def] rec months_say (l : t list) (a : t list) (i : t) : bool = 12Z < i || (month_says l a i && months_say l a (i + 1Z))
[@@decreases if i <= 12Z then 13Z - i else 0Z]
(* From month [i] on: how many are there, their days, and their water. *)
let[@def] rec known (a : t list) (i : t) : t = if 12Z < i then 0Z else known a (i + 1Z) + (if gone (exact_at a i) then 0Z else 1Z)
[@@decreases if i <= 12Z then 13Z - i else 0Z]
let[@def] rec known_days (y : t) (a : t list) (i : t) : t = if 12Z < i then 0Z else known_days y a (i + 1Z) + (if gone (exact_at a i) then 0Z else month_length y i)
[@@decreases if i <= 12Z then 13Z - i else 0Z]
let[@def] rec known_water (y : t) (a : t list) (i : t) : t = if 12Z < i then 0Z else known_water y a (i + 1Z) + (if gone (exact_at a i) then 0Z else month_length y i * exact_at a i)
[@@decreases if i <= 12Z then 13Z - i else 0Z]

let[@def] correct_answer (l : t list) (a : t list) : bool =
  let gaps = number_at l 1Z in let y = number_at l 2Z in
  let n = known a 1Z in let over = number_at a 27Z in let under = number_at a 28Z in let year = number_at a 13Z in
  amount a = 29Z && months_say l a 1Z && number_at a 14Z = n
  && (if n = 0Z || (gaps = 1Z && n < 12Z) then gone year && gone over && under = 1Z
      else
        (if gaps = 2Z then over = (365Z + leap_day y) * known_water y a 1Z && under = known_days y a 1Z else over = known_water y a 1Z && under = 1Z)
        && rounds over (under * 10_000_000_000Z) year)

(* {1 Section 4}  [4 water decide annual aetyear petyear over under], and then AET, PET and corrected AET of each month. The AET of the month
   at place i stands at 5 + 3 i. The answer has its index at 2 i - 1 and its class at 2 i, the season at 25, the year at 26, and how many months were
   cut at 27. *)

(* In 10^-14 mm. *)
let[@def] in_fine (v : t) : t = if gone v then v else 10_000_000_000Z * v
let[@def] supply (l : t list) (i : t) : t =
  let choice = number_at l 1Z in let aet = in_fine (number_at l (5Z + 3Z * i)) in let w = number_at l (7Z + 3Z * i) in
  if choice = 1Z || (choice = 2Z && not (gone w)) then w else aet
let[@def] need_of (l : t list) (i : t) : t = in_fine (number_at l (6Z + 3Z * i))
let[@def] no_index (water : t) (demand : t) : bool = gone water || gone demand || demand = 0Z
let[@def] index_says (water : t) (demand : t) (m : t) : bool =
  if no_index water demand then gone m else if water < demand then rounds (10_000Z * water) demand m else m = 10_000Z
let[@def] class_says (decide : t) (water : t) (demand : t) (m : t) (c : t) : bool =
  if no_index water demand then gone c
  else
    within 0Z c 2Z
    && (if decide = 0Z then agree (2Z <= c) (4Z * water <= demand) && agree (1Z <= c) (2Z * water <= demand) else agree (2Z <= c) (m < 2_501Z) && agree (1Z <= c) (m < 5_001Z))
let[@def] rec indices_say (l : t list) (a : t list) (i : t) : bool =
  12Z < i
  || (index_says (supply l i) (need_of l i) (number_at a (2Z * i - 1Z)) && class_says (number_at l 2Z) (supply l i) (need_of l i) (number_at a (2Z * i - 1Z)) (number_at a (2Z * i))
    && indices_say l a (i + 1Z))
[@@decreases if i <= 12Z then 13Z - i else 0Z]
let[@def] rec above_one (l : t list) (i : t) : t = if 12Z < i then 0Z else above_one l (i + 1Z) + (if not (no_index (supply l i) (need_of l i)) && need_of l i < supply l i then 1Z else 0Z)
[@@decreases if i <= 12Z then 13Z - i else 0Z]

(* The season is made of the numbers that are given out for the months 1 to 4: how many of them are there from [i] on, and their sum. *)
let[@def] rec season_known (a : t list) (i : t) : t = if 4Z < i then 0Z else season_known a (i + 1Z) + (if gone (number_at a (2Z * i - 1Z)) then 0Z else 1Z)
[@@decreases if i <= 4Z then 5Z - i else 0Z]
let[@def] rec season_added (a : t list) (i : t) : t = if 4Z < i then 0Z else season_added a (i + 1Z) + (if gone (number_at a (2Z * i - 1Z)) then 0Z else number_at a (2Z * i - 1Z))
[@@decreases if i <= 4Z then 5Z - i else 0Z]
let[@def] season_says (a : t list) (m : t) : bool = if season_known a 1Z = 0Z then gone m else rounds (season_added a 1Z) (season_known a 1Z) m

let[@def] year_says (l : t list) (m : t) : bool =
  let v (i : t) = number_at l i in
  if number_at l 3Z = 0Z then index_says (v 4Z) (v 5Z) m
  else if gone (v 5Z) || v 6Z + 1_000_000_000_000_000_000Z * v 7Z = 0Z then gone m
  else index_says (v 6Z) (v 7Z * v 5Z * 10_000_000_000Z) m
let[@def] adequacy_answer (l : t list) (a : t list) : bool =
  amount a = 28Z && indices_say l a 1Z && season_says a (number_at a 25Z) && year_says l (number_at a 26Z) && number_at a 27Z = above_one l 1Z

(* {1 Sections 5 and 6}  [5 need dry n] or [6 need kind n], and then for each year index and class of its four months. For month h, 0 to 3, of year
   j, from 0 on, they stand at 4 + 8 j + 2 h and at the next place. *)

let[@def] mai_at (l : t list) (j : t) (h : t) : t = number_at l (4Z + 8Z * j + 2Z * h)
let[@def] class_at (l : t list) (j : t) (h : t) : t = number_at l (5Z + 8Z * j + 2Z * h)
let[@def] one_there (l : t list) (j : t) (h : t) : t = if gone (mai_at l j h) then 0Z else 1Z
let[@def] here (l : t list) (j : t) : t = one_there l j 0Z + one_there l j 1Z + one_there l j 2Z + one_there l j 3Z
let[@def] one_with (l : t list) (j : t) (k : t) (h : t) : t = if not (gone (mai_at l j h)) && class_at l j h = k then 1Z else 0Z
let[@def] votes (l : t list) (j : t) (k : t) : t = one_with l j k 0Z + one_with l j k 1Z + one_with l j k 2Z + one_with l j k 3Z
let[@def] mai_there (l : t list) (j : t) (h : t) : t = if gone (mai_at l j h) then 0Z else mai_at l j h
let[@def] added (l : t list) (j : t) : t = mai_there l j 0Z + mai_there l j 1Z + mai_there l j 2Z + mai_there l j 3Z

let[@def] is_counted (l : t list) (j : t) : bool = not (here l j < number_at l 1Z)
(* Class [k] has more months than class [o], or as many and is the more severe. *)
let[@def] beats (l : t list) (j : t) (k : t) (o : t) : bool = o = k || votes l j o < votes l j k || (votes l j o = votes l j k && o < k)
(* [k] is 0 for the years of section 5, and 1 or 2 for the type of a year in section 6. *)
let[@def] is_asked (l : t list) (k : t) (j : t) : bool =
  if k = 0Z then number_at l 2Z <= votes l j 1Z + votes l j 2Z
  else 1Z <= votes l j k && (if number_at l 2Z = 0Z then beats l j k 0Z && beats l j k 1Z && beats l j k 2Z else k = 2Z || votes l j 2Z = 0Z)

(* The years from [j] on: how many count; how many of them are asked for; and the sum of the indices of those asked for that have [c] months. *)
let[@def] rec years_from (l : t list) (j : t) : t = if number_at l 3Z <= j then 0Z else years_from l (j + 1Z) + (if is_counted l j then 1Z else 0Z)
[@@decreases if j < number_at l 3Z then number_at l 3Z - j else 0Z]
let[@def] rec asked_from (l : t list) (k : t) (j : t) : t = if number_at l 3Z <= j then 0Z else asked_from l k (j + 1Z) + (if is_counted l j && is_asked l k j then 1Z else 0Z)
[@@decreases if j < number_at l 3Z then number_at l 3Z - j else 0Z]
let[@def] rec added_from (l : t list) (k : t) (c : t) (j : t) : t =
  if number_at l 3Z <= j then 0Z else added_from l k c (j + 1Z) + (if is_counted l j && is_asked l k j && here l j = c then added l j else 0Z)
[@@decreases if j < number_at l 3Z then number_at l 3Z - j else 0Z]

(* Word, years, drought years, return period and intensity from place [p] on. The mean of a year with [c] months is a c-th of its sum, so twelve
   times the sum of the means has the sums of the years with 1, 2, 3 and 4 months 12, 6, 4 and 3 times. *)
let[@def] drought_says (l : t list) (a : t list) (k : t) (p : t) : bool =
  let n = years_from l 0Z in let d = asked_from l k 0Z in
  let word = number_at a p in let period = number_at a (p + 3Z) in let intensity = number_at a (p + 4Z) in
  number_at a (p + 1Z) = n && number_at a (p + 2Z) = d
  && (if d = 0Z then word = (if n = 0Z then 0Z else 1Z) && gone period && gone intensity
      else word = 2Z && rounds (100Z * n) d period && rounds (12Z * added_from l k 1Z 0Z + 6Z * added_from l k 2Z 0Z + 4Z * added_from l k 3Z 0Z + 3Z * added_from l k 4Z 0Z) (12Z * d) intensity)

(* {1 The answer} *)

let[@def] answer_says (l : t list) (a : t list) : bool =
  let section = number_at l 0Z in
  number_at a 0Z = 0Z
  && (if section = 3Z then correct_answer l a else if section = 4Z then adequacy_answer l a else if section = 5Z then amount a = 6Z && drought_says l a 0Z 1Z
      else section = 6Z && amount a = 11Z && drought_says l a 1Z 1Z && drought_says l a 2Z 6Z)
