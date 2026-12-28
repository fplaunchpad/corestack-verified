(* Part C of the rule from step 3 on, what is accepted, and the answer. Definition only. *)
open Values
open Years_spec

(* {1 Step 1 and step 2} *)

let[@def] raw_kind : int list @ immutable total -> (int -> int) @ total = fun y t -> kind (year y t)

let[@def] six_of (y : int list) =
  { k1 = kind (year y 1); k2 = kind (year y 2); k3 = kind (year y 3); k4 = kind (year y 4); k5 = kind (year y 5); k6 = kind (year y 6) }

let[@def] first_six (r : rule) (y : int list) = if r.again = 1 then Rounds.rounds r (six_of y) else round r (six_of y)

(* {1 Step 3}  The kind of year [t] of [n] years. [raw] gives the raw kinds, and [first] the result of step 2. *)

let[@def] rec later_kind (table : int iarray) (raw : (int -> int) @ total) (first : six) (n : int) (t : int) =
  if t <= 5 || n <= 6 then at first t
  else if n <= t then raw t
  else
    let a : int = later_kind table raw first n (t - 1) in
    if raw (t + 1) = a && raw t <> a && may table a (raw t) then a else raw t
[@@decreases let t : int = t in if 5 < t then t else 0]

let[@def] corrected (r : rule) (y : int list @ total) (t : int) = later_kind r.table (raw_kind y) (first_six r y) (size y) t

(* {1 Step 4} *)

let[@def] rec class_at (r : rule) (h : history) (t : int) =
  let k : int = corrected r h.y t in
  let own : int = year h.y t in
  if k = 8 then (if is_crop own then own else if year h.crop t <> 0 then year h.crop t else 8)
  else if k = 2 then
    if is_water own then own
    else begin
      let before : int =
        if t <= 1 then 0
        else if t <= 5 || size h.y <= 6 then year h.y (t - 1)
        else class_at r h (t - 1) in
      if is_water before then before else 2
    end
  else k
[@@decreases let t : int = t in if 5 < t then t else 0]

(* {1 Step 5}  1 is final and 0 provisional. *)

let[@def] status_at (n : int) (t : int) = if t = n then 0 else 1

(* {1 Input and answer} *)

(* The places of the table where a kind meets itself. *)
let[@def] on_diagonal (i : int) = i = 0 || i = 8 || i = 16 || i = 24 || i = 32 || i = 40 || i = 48

(* From place [i] on, the table says yes (1) or no (0), and no for a kind and itself. *)
let[@def] rec table_good (table : int iarray) (i : int) =
  if 0 <= i && i < 49 then (item table i = 0 || (item table i = 1 && not (on_diagonal i))) && table_good table (i + 1) else true
[@@decreases let i : int = i in if 0 <= i && i < 49 then 49 - i else 0]

let[@def] yes_or_no (v : int) = v = 0 || v = 1
let[@def] rule_good (r : rule) =
  Iarray.length r.table = 49 && table_good r.table 0 && yes_or_no r.later && yes_or_no r.same && yes_or_no r.again

let[@def] rec classes_good (l : int list) = match l with [] -> true | c :: later -> is_class c && classes_good later
let[@def] rec crops_good (l : int list) = match l with [] -> true | c :: later -> (c = 0 || is_crop c) && crops_good later

let[@def] history_good (h : history) =
  6 <= size h.y && size h.y <= 40 && size h.crop = size h.y && classes_good h.y && crops_good h.crop

let[@def] rec classes_from (r : rule) (h : history) (n : int) (t : int) : int list =
  if 0 < t && t <= n then class_at r h t :: classes_from r h n (t + 1) else []
[@@decreases let t : int = t in let n : int = n in if 0 < t && t <= n then n - t + 1 else 0]

let[@def] rec status_from (n : int) (t : int) : int list =
  if 0 < t && t <= n then status_at n t :: status_from n (t + 1) else []
[@@decreases let t : int = t in let n : int = n in if 0 < t && t <= n then n - t + 1 else 0]

type result = { classes : int list; status : int list }

(* The answer for an accepted history. *)
let[@def] result_of (r : rule) (h : history) = { classes = classes_from r h (size h.y) 1; status = status_from (size h.y) 1 }

let[@def] answer (r : rule) (h : history) = if rule_good r && history_good h then Some (result_of r h) else None
