(* Part C of the rule: the corrected history of one pixel, version 4. Definition only.

   Years are numbered from 1. The definition follows sections 1 to 3 of the rule and says what each
   year is, not how it is found. *)
open Values

(* {1 Classes and kinds} *)

let[@def] is_class (c : int) = 0 <= c && c <= 13 && c <> 5
let[@def] is_water (c : int) = 2 <= c && c <= 4
let[@def] is_crop (c : int) = 8 <= c && c <= 11
let[@def] kind (c : int) = if is_water c then 2 else if is_crop c then 8 else c

(* {1 Lists of years} *)

(* The number of year [t], and 0 where there is no such year. *)
let[@def] rec year (l : int list) (t : int) =
  match l with [] -> 0 | v :: later -> if t = 1 then v else year later (t - 1)

(* How many years there are. 41 stands for more than 40. *)
let[@def] rec size (l : int list) =
  match l with [] -> 0 | _ :: later -> let n : int = size later in if 40 <= n then 41 else n + 1

(* {1 The table}  Which kind may be corrected to which. *)

(* The line of a kind in the table, and its column. *)
let[@def] rank (k : int) =
  if k = 1 then 0 else if k = 2 then 1 else if k = 6 then 2 else if k = 7 then 3 else if k = 8 then 4 else if k = 12 then 5 else if k = 13 then 6 else -1

(* [b] may be corrected to [a]: line [a], column [b]. *)
let[@def] may (table : int iarray) (a : int) (b : int) =
  a <> b && 0 <= rank a && 0 <= rank b && item table (7 * rank a + rank b) = 1

(* {1 Input} *)

type rule = { table : int iarray; later : int; same : int; again : int }
type history = { y : int list; crop : int list }

(* {1 Step 2}  The kinds of six years. *)

type six = { k1 : int; k2 : int; k3 : int; k4 : int; k5 : int; k6 : int }

let[@def transparent] at (s : six) (t : int) =
  if t = 1 then s.k1 else if t = 2 then s.k2 else if t = 3 then s.k3 else if t = 4 then s.k4 else if t = 5 then s.k5 else if t = 6 then s.k6 else 0

(* The years from [a] to [b] become [k]. *)
let[@def transparent] fill (s : six) (a : int) (b : int) (k : int) =
  { k1 = (if a <= 1 && 1 <= b then k else s.k1); k2 = (if a <= 2 && 2 <= b then k else s.k2); k3 = (if a <= 3 && 3 <= b then k else s.k3);
    k4 = (if a <= 4 && 4 <= b then k else s.k4); k5 = (if a <= 5 && 5 <= b then k else s.k5); k6 = (if a <= 6 && 6 <= b then k else s.k6) }

(* Year [t] stands alone between two years of one kind to which it may be corrected. *)
let[@def transparent] single (table : int iarray) (s : six) (t : int) =
  2 <= t && t <= 5 && at s (t - 1) = at s (t + 1) && may table (at s (t - 1)) (at s t)

(* The single years from [a] to [b] are a run: all of these are single, and neither neighbour is. *)
let[@def transparent] all_single (table : int iarray) (s : six) (a : int) (b : int) =
  (single table s 2 || 2 < a || b < 2) && (single table s 3 || 3 < a || b < 3) && (single table s 4 || 4 < a || b < 4) && (single table s 5 || 5 < a || b < 5)
let[@def transparent] run (table : int iarray) (s : six) (a : int) (b : int) =
  all_single table s a b && not (single table s (a - 1)) && not (single table s (b + 1))

(* Point 1. *)
let[@def transparent] none_single (table : int iarray) (s : six) =
  not (single table s 2) && not (single table s 3) && not (single table s 4) && not (single table s 5)

let[@def transparent] pair (r : rule) (s : six) (t : int) =
  let a = at s (t - 1) in
  at s (t + 2) = a && may r.table a (at s t) && may r.table a (at s (t + 1))
  && (at s t <> at s (t + 1) || r.same = 1)
  && ((1 <= t - 2 && at s (t - 2) = a) || (t + 3 <= 6 && at s (t + 3) = a))

let[@def] with_pair (r : rule) (s : six) =
  if pair r s 2 then fill s 2 3 (at s 1)
  else if pair r s 3 then fill s 3 4 (at s 2)
  else if pair r s 4 then fill s 4 5 (at s 3)
  else s

(* Point 2: the first year of a run of three or four, and its last. *)
let[@def] with_long_run (s : six) (a : int) (b : int) = fill s (a - 1) (b + 1) (at s (a - 1))

(* Point 3. *)
let[@def] each_single (table : int iarray) (s : six) =
  { k1 = s.k1; k2 = (if single table s 2 then s.k1 else s.k2); k3 = (if single table s 3 then s.k2 else s.k3);
    k4 = (if single table s 4 then s.k3 else s.k4); k5 = (if single table s 5 then s.k4 else s.k5); k6 = s.k6 }

(* Point 4. How many of the six years have the kind [k]. *)
let[@def] count (s : six) (k : int) =
  (if s.k1 = k then 1 else 0) + (if s.k2 = k then 1 else 0) + (if s.k3 = k then 1 else 0)
  + (if s.k4 = k then 1 else 0) + (if s.k5 = k then 1 else 0) + (if s.k6 = k then 1 else 0)

let[@def transparent] other (k : int) (loser : int) (winner : int) = if k = loser then winner else k
let[@def] every_other (s : six) (loser : int) (winner : int) =
  { k1 = other s.k1 loser winner; k2 = other s.k2 loser winner; k3 = other s.k3 loser winner;
    k4 = other s.k4 loser winner; k5 = other s.k5 loser winner; k6 = other s.k6 loser winner }

(* The run of two begins in year [t]. *)
let[@def] majority (r : rule) (s : six) (t : int) =
  let a = at s (t - 1) in let b = at s t in
  let earlier : int = count s a in let later : int = count s b in
  if later < earlier || (later = earlier && r.later <> 1) then every_other s b a else every_other s a b

(* The years [t] and [t + 1] are single, and no other. *)
let[@def transparent] only_two (table : int iarray) (s : six) (t : int) =
  single table s t && single table s (t + 1)
  && (single table s 2 = (t = 2)) && (single table s 3 = (t = 2 || t = 3)) && (single table s 4 = (t = 3 || t = 4)) && (single table s 5 = (t = 4))

let[@def] if_two (r : rule) (s : six) =
  if only_two r.table s 2 then majority r s 2 else if only_two r.table s 3 then majority r s 3 else if only_two r.table s 4 then majority r s 4 else s

(* Step 2, once. The points in the order 1, 2, 4, 5, 3. For 5 the single year apart is 5 or 2. *)
let[@def] round (r : rule) (s : six) =
  let t = r.table in
  if none_single t s then with_pair r s
  else if run t s 2 5 then with_long_run s 2 5
  else if run t s 2 4 then with_long_run s 2 4
  else if run t s 3 5 then with_long_run s 3 5
  else if only_two t s 2 || only_two t s 3 || only_two t s 4 then if_two r s
  else if run t s 2 3 && run t s 5 5 then if_two r (fill s 5 5 (at s 4))
  else if run t s 4 5 && run t s 2 2 then if_two r (fill s 2 2 (at s 1))
  else each_single t s
