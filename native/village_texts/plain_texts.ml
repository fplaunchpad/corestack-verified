(* The texts a second time: section 3, the names of section 8 and the order of section 10, about the numbers of a line. Nothing of the definition is used here.
   The characters of a text stand from place [i] up to and without [stop]. No text is cleaned: its characters are read one by one. *)
open Bigint
open Plain

(* {1 Names} *)

(* A sign that cleaning turns into a space, or a space. *)
let[@def] is_gap (c : t) : bool = c = 32Z || c = 45Z || c = 95Z || c = 13Z || (9Z <= c && c <= 10Z)
(* The sign, or for a capital its small letter. *)
let[@def] small_of (c : t) : t = if outside 65Z c 90Z then c else 97Z + (c - 65Z)
(* The first place from [i] on that has no gap. *)
let[@def] rec past_gaps (l : t option list) (i : t) (stop : t) : {r : t | i <= r} = if i < stop && is_gap (number_at l i) then past_gaps l (i + 1Z) stop else i
[@@decreases if i < stop then stop - i else 0Z]
(* The text is [name], which has small letters and single spaces. [state]: 0 before the first sign, 1 behind a sign, 2 in a gap behind a sign. A gap stands for
   one space of the name, and at the ends for nothing. *)
let[@def] rec reads (l : t option list) (i : t) (stop : t) (name : t list) (state : t) : bool =
  if stop <= i then (match name with [] -> true | _ -> false)
  else
    let c = number_at l i in
    if is_gap c then reads l (i + 1Z) stop name (if state = 0Z then 0Z else 2Z)
    else
      match name with
      | [] -> false
      | d :: rest -> if state = 2Z then (d = 32Z && (match rest with [] -> false | e :: rest -> small_of c = e && reads l (i + 1Z) stop rest 1Z)) else small_of c = d && reads l (i + 1Z) stop rest 1Z
[@@decreases if i < stop then stop - i else 0Z]
(* A letter is 96 and its place in the alphabet. *)
let[@def] no_data_ (u : unit) : t list = [ 96Z + 14Z; 96Z + 15Z; 32Z; 96Z + 4Z; 96Z + 1Z; 96Z + 20Z; 96Z + 1Z ] (* no data *)

(* {1 Section 3, the year of a stamp} *)

(* The first place from [i] on without a space, and the end of the text without the spaces at its end. *)
let[@def] rec past_spaces (l : t option list) (i : t) (stop : t) : t = if i < stop && number_at l i = 32Z then past_spaces l (i + 1Z) stop else i
[@@decreases if i < stop then stop - i else 0Z]
let[@def] rec without_spaces (l : t option list) (i : t) (stop : t) : t = if i < stop && number_at l (stop - 1Z) = 32Z then without_spaces l i (stop - 1Z) else stop
[@@decreases if i < stop then stop - i else 0Z]
(* How many digits stand in a row from place [i] on, and what the first [n] are worth. *)
let[@def] rec run (l : t option list) (i : t) (stop : t) : t = if i < stop && not (outside 48Z (number_at l i) 57Z) then 1Z + run l (i + 1Z) stop else 0Z
[@@decreases if i < stop then stop - i else 0Z]
let[@def] rec worth_of (l : t option list) (i : t) (n : t) : t = if n <= 0Z then 0Z else 10Z * worth_of l i (n - 1Z) + number_at l (i + n - 1Z) - 48Z
[@@decreases if n < 0Z then 0Z else n]
let[@def] sign_at (l : t option list) (i : t) (stop : t) (c : t) : bool = i < stop && number_at l i = c
(* Three letters, small or large, by their places in the alphabet. *)
let[@def] is_letter (c : t) (n : t) : bool = c = 64Z + n || c = 96Z + n
let[@def] three_letters (l : t option list) (i : t) (a : t) (b : t) (c : t) : bool = is_letter (number_at l i) a && is_letter (number_at l (i + 1Z)) b && is_letter (number_at l (i + 2Z)) c
(* The month that is named by the three letters from place [i] on, 0 for none. *)
let[@def] month_named (l : t option list) (i : t) : t =
  if three_letters l i 10Z 1Z 14Z then 1Z (* jan *)
  else if three_letters l i 6Z 5Z 2Z then 2Z (* feb *)
  else if three_letters l i 13Z 1Z 18Z then 3Z (* mar *)
  else if three_letters l i 1Z 16Z 18Z then 4Z (* apr *)
  else if three_letters l i 13Z 1Z 25Z then 5Z (* may *)
  else if three_letters l i 10Z 21Z 14Z then 6Z (* jun *)
  else if three_letters l i 10Z 21Z 12Z then 7Z (* jul *)
  else if three_letters l i 1Z 21Z 7Z then 8Z (* aug *)
  else if three_letters l i 19Z 5Z 16Z then 9Z (* sep *)
  else if three_letters l i 15Z 3Z 20Z then 10Z (* oct *)
  else if three_letters l i 14Z 15Z 22Z then 11Z (* nov *)
  else if three_letters l i 4Z 5Z 3Z then 12Z (* dec *)
  else 0Z
(* The year, month and day at the front of a text, all 0 when it begins with no form. Year first: four digits, a minus or a slash, one or two digits, the same
   sign, one or two digits, and then the end, a space or a large T. *)
let[@def] nothing (u : unit) : day = { year = 0Z; month = 0Z; date = 0Z }
let[@def] year_first (l : t option list) (i : t) (stop : t) : day =
  let sign = number_at l (i + 4Z) in let m = run l (i + 5Z) stop in let j = i + 6Z + m in let d = run l j stop in let e = j + d in
  if run l i stop = 4Z && (sign = 45Z || sign = 47Z) && sign_at l (i + 4Z) stop sign && not (outside 1Z m 2Z) && sign_at l (j - 1Z) stop sign && not (outside 1Z d 2Z)
     && (stop <= e || number_at l e = 32Z || number_at l e = 84Z)
  then { year = worth_of l i 4Z; month = worth_of l (i + 5Z) m; date = worth_of l j d } else nothing ()
(* Day first: one or two digits, a minus, the month in one or two digits or by its name, a minus, two or four digits, and then the end or a space. *)
let[@def] day_first (l : t option list) (i : t) (stop : t) : day =
  let d = run l i stop in let j = i + d + 1Z in let r = run l j stop in let named = r = 0Z in let m = if named then 3Z else r in
  let k = j + m + 1Z in let y = run l k stop in let e = k + y in
  if not (outside 1Z d 2Z) && sign_at l (j - 1Z) stop 45Z && (if named then month_named l j <> 0Z else r <= 2Z) && sign_at l (k - 1Z) stop 45Z && (y = 2Z || y = 4Z) && (stop <= e || number_at l e = 32Z)
  then { year = (if y = 2Z then 2_000Z else 0Z) + worth_of l k y; month = (if named then month_named l j else worth_of l j m); date = worth_of l i d } else nothing ()
(* The reason and the year for the stamp in the bag at place [p]: 4 blank, 6 no date from 1900 to 2200, 0 the year. *)
let[@def] stamp_day (l : t option list) (p : t) : day =
  let stop = behind_bag l p in let i = past_spaces l (p + 1Z) stop in let e = without_spaces l i stop in if run l i e = 4Z then year_first l i e else day_first l i e
let[@def] why_year (l : t option list) (p : t) : t =
  let stop = behind_bag l p in
  if stop <= past_spaces l (p + 1Z) stop then 4Z else let x = stamp_day l p in if outside 1_900Z x.year 2_200Z || not (is_day x) then 6Z else 0Z

(* {1 Section 3, the kind of a work} *)

let[@def] work_name (k : t) : t list =
  if k = 1Z then [ 96Z + 19Z; 96Z + 23Z; 96Z + 3Z; 32Z; 96Z + 12Z; 96Z + 1Z; 96Z + 14Z; 96Z + 4Z; 96Z + 19Z; 96Z + 3Z; 96Z + 1Z; 96Z + 16Z; 96Z + 5Z; 32Z; 96Z + 12Z; 96Z + 5Z; 96Z + 22Z; 96Z + 5Z; 96Z + 12Z; 32Z; 96Z + 9Z; 96Z + 13Z; 96Z + 16Z; 96Z + 1Z; 96Z + 3Z; 96Z + 20Z ] (* swc landscape level impact *)
  else if k = 2Z then [ 96Z + 1Z; 96Z + 7Z; 96Z + 18Z; 96Z + 9Z; 32Z; 96Z + 9Z; 96Z + 13Z; 96Z + 16Z; 96Z + 1Z; 96Z + 3Z; 96Z + 20Z; 32Z; 96Z + 8Z; 96Z + 8Z; 44Z; 32Z; 96Z + 3Z; 96Z + 15Z; 96Z + 13Z; 96Z + 13Z; 96Z + 21Z; 96Z + 14Z; 96Z + 9Z; 96Z + 20Z; 96Z + 25Z ] (* agri impact hh, community *)
  else if k = 3Z then [ 96Z + 16Z; 96Z + 12Z; 96Z + 1Z; 96Z + 14Z; 96Z + 20Z; 96Z + 1Z; 96Z + 20Z; 96Z + 9Z; 96Z + 15Z; 96Z + 14Z ] (* plantation *)
  else if k = 4Z then [ 96Z + 9Z; 96Z + 18Z; 96Z + 18Z; 96Z + 9Z; 96Z + 7Z; 96Z + 1Z; 96Z + 20Z; 96Z + 9Z; 96Z + 15Z; 96Z + 14Z; 32Z; 96Z + 19Z; 96Z + 9Z; 96Z + 20Z; 96Z + 5Z; 32Z; 96Z + 12Z; 96Z + 5Z; 96Z + 22Z; 96Z + 5Z; 96Z + 12Z; 32Z; 96Z + 9Z; 96Z + 13Z; 96Z + 16Z; 96Z + 1Z; 96Z + 3Z; 96Z + 20Z ] (* irrigation site level impact *)
  else if k = 5Z then [ 96Z + 9Z; 96Z + 18Z; 96Z + 18Z; 96Z + 9Z; 96Z + 7Z; 96Z + 1Z; 96Z + 20Z; 96Z + 9Z; 96Z + 15Z; 96Z + 14Z; 32Z; 96Z + 19Z; 96Z + 9Z; 96Z + 20Z; 96Z + 5Z; 32Z; 96Z + 12Z; 96Z + 5Z; 96Z + 22Z; 96Z + 5Z; 96Z + 12Z; 32Z; 96Z + 14Z; 96Z + 15Z; 96Z + 14Z; 32Z; 96Z + 18Z; 96Z + 23Z; 96Z + 8Z ] (* irrigation site level non rwh *)
  else if k = 6Z then [ 96Z + 8Z; 96Z + 15Z; 96Z + 21Z; 96Z + 19Z; 96Z + 5Z; 96Z + 8Z; 96Z + 15Z; 96Z + 12Z; 96Z + 4Z; 32Z; 96Z + 12Z; 96Z + 9Z; 96Z + 22Z; 96Z + 5Z; 96Z + 12Z; 96Z + 9Z; 96Z + 8Z; 96Z + 15Z; 96Z + 15Z; 96Z + 4Z ] (* household livelihood *)
  else [ 96Z + 15Z; 96Z + 20Z; 96Z + 8Z; 96Z + 5Z; 96Z + 18Z; 96Z + 19Z; 32Z; 96Z + 8Z; 96Z + 8Z; 44Z; 32Z; 96Z + 3Z; 96Z + 15Z; 96Z + 13Z; 96Z + 13Z; 96Z + 21Z; 96Z + 14Z; 96Z + 9Z; 96Z + 20Z; 96Z + 25Z ] (* others hh, community *)
(* The kind from [k] to 7 with the name in the bag at place [p], 0 for none. A bag that is M has no signs, and is no name. *)
let[@def] rec work_kind (l : t option list) (p : t) (k : t) : t = if 7Z < k then 0Z else if reads l (p + 1Z) (behind_bag l p) (work_name k) 0Z then k else work_kind l p (k + 1Z)
[@@decreases if 7Z < k then 0Z else 8Z - k]

(* {1 Section 8, classes by name} *)

(* The bag at place [p] says high 1, medium 2 or low 3; 0 it says nothing or no data; or -1, something else. *)
let[@def] says (l : t option list) (p : t) (name : t list) : bool = reads l (p + 1Z) (behind_bag l p) name 0Z
let[@def] named_class (l : t option list) (p : t) : t =
  if says l p [ 96Z + 8Z; 96Z + 9Z; 96Z + 7Z; 96Z + 8Z ] then 1Z else if says l p [ 96Z + 13Z; 96Z + 5Z; 96Z + 4Z; 96Z + 9Z; 96Z + 21Z; 96Z + 13Z ] then 2Z else if says l p [ 96Z + 12Z; 96Z + 15Z; 96Z + 23Z ] then 3Z
  else if says l p [] || says l p (no_data_ ()) then 0Z else -1Z

(* {1 Section 10, the order of names} *)

(* -1 when the first text is before the second, 0 when they are the same, 1 when it is behind, as they are when cleaned. [inside]: a sign stands in front, so a gap
   counts as a space when another sign follows it. *)
let[@def] rec compared (l : t option list) (i : t) (stop : t) (k : t) (last : t) (inside : bool) : t =
  let x = past_gaps l i stop in let y = past_gaps l k last in
  if stop <= x then (if last <= y then 0Z else -1Z)
  else if last <= y then 1Z
  else
    let wide = inside && i < x in let broad = inside && k < y in
    let c = if wide && not broad then 32Z else small_of (number_at l x) in let d = if broad && not wide then 32Z else small_of (number_at l y) in
    if c < d then -1Z else if d < c then 1Z else compared l (x + 1Z) stop (y + 1Z) last true
[@@decreases if i < stop then stop - i else 0Z]
(* The bag at place [p] has no name: M, nothing, na, n/a or no data. *)
let[@def] is_unnamed (l : t option list) (p : t) : bool = says l p [] || says l p [ 96Z + 14Z; 96Z + 1Z ] || says l p [ 96Z + 14Z; 47Z; 96Z + 1Z ] || says l p (no_data_ ())
(* The same for the names of two bags. No name is behind every name. *)
let[@def] names_compared (l : t option list) (p : t) (q : t) : t =
  if is_unnamed l p then (if is_unnamed l q then 0Z else 1Z) else if is_unnamed l q then -1Z else compared l (p + 1Z) (behind_bag l p) (q + 1Z) (behind_bag l q) false
(* The same for two records: by the settlement, and when that is the same by the type. *)
let[@def] records_compared (l : t option list) (p : t) (q : t) : t =
  let c = names_compared l p q in if c <> 0Z then c else names_compared l (behind_bag l p) (behind_bag l q)
