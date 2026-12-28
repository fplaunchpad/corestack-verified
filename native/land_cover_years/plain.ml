(* Part C said a second time, on the values of the input and of the result. Definition only. Nothing here
   uses a definition of [years_spec.ml], [rounds.ml] or [corrected.ml], only their types. *)
open Years_spec

(* {1 Lists, classes, table} *)

(* The value that has [k] others before it. *)
let[@def] rec nth (l : int list) (k : int) = match l with [] -> 0 | v :: later -> if k <= 0 then v else nth later (k - 1)

let[@def] rec has_length (l : int list) (n : int) = match l with [] -> n = 0 | _ :: later -> 0 < n && has_length later (n - 1)

let[@def] group (c : int) = match c with
  | 0 -> 0 | 1 -> 1 | 2 | 3 | 4 -> 2 | 6 -> 6 | 7 -> 7 | 8 | 9 | 10 | 11 -> 8 | 12 -> 12 | 13 -> 13 | _ -> -1

(* The table as seven lines of seven numbers, for the kinds 1, 2, 6, 7, 8, 12, 13 that stay, and the same
   as columns for the kinds that change. *)
let[@def] line (k : int) = match k with 1 -> 0 | 2 -> 7 | 6 -> 14 | 7 -> 21 | 8 -> 28 | 12 -> 35 | 13 -> 42 | _ -> -100
let[@def] column (k : int) = match k with 1 -> 0 | 2 -> 1 | 6 -> 2 | 7 -> 3 | 8 -> 4 | 12 -> 5 | 13 -> 6 | _ -> -100
let[@def] turns (table : int iarray) (from : int) (into : int) =
  from <> into && (let i = line into + column from in 0 <= i && i < Iarray.length table && Values.item table i = 1)

(* {1 Six years}  As words of six letters. The years stand as a b c d e f. In the comments X and Y are two
   kinds that may each be corrected to the other, and a dot is any kind. *)

let[@def transparent] all_of (k : int) = { k1 = k; k2 = k; k3 = k; k4 = k; k5 = k; k6 = k }

let[@def transparent] votes (k : int) (a : int) (b : int) =
  2 + (if a = k then 1 else 0) + (if b = k then 1 else 0)

(* X Y X Y and the two other years [p] and [q]. *)
let[@def transparent] x_wins (later : int) (x : int) (y : int) (p : int) (q : int) =
  votes y p q < votes x p q || (votes x p q = votes y p q && later = 0)

let[@def transparent] now (loser : int) (winner : int) (k : int) = if k = loser then winner else k

let[@def transparent] both (table : int iarray) (x : int) (y : int) = turns table y x && turns table x y
let[@def transparent] free (table : int iarray) (same : int) (x : int) (y : int) (z : int) = turns table y x && turns table z x && (y <> z || same = 1)

let[@def] told (table : int iarray) (later : int) (same : int) (s : six) : six =
  let { k1 = a; k2 = b; k3 = c; k4 = d; k5 = e; k6 = f } = s in
  if a = c && c = e && b = d && both table a b then { k1 = a; k2 = a; k3 = a; k4 = a; k5 = a; k6 = (if f = b then a else f) }   (* X Y X Y X . *)
  else if b = d && d = f && c = e && both table b c then { k1 = a; k2 = b; k3 = b; k4 = b; k5 = b; k6 = b }                       (* . X Y X Y X *)
  else if a = c && b = d && both table a b then begin                                                                             (* X Y X Y . . *)
    let e = if f = d && turns table e d then d else e in
    let win = if x_wins later a b e f then a else b in let lose = if x_wins later a b e f then b else a in
    { k1 = win; k2 = win; k3 = win; k4 = win; k5 = now lose win e; k6 = now lose win f }
  end
  else if c = e && d = f && both table c d then begin                                                                             (* . . X Y X Y *)
    let b = if a = c && turns table b a then a else b in
    let win = if x_wins later c d a b then c else d in let lose = if x_wins later c d a b then d else c in
    { k1 = now lose win a; k2 = now lose win b; k3 = win; k4 = win; k5 = win; k6 = win }
  end
  else if b = d && c = e && both table b c then begin                                                                             (* . X Y X Y . *)
    let win = if x_wins later b c a f then b else c in let lose = if x_wins later b c a f then c else b in
    { k1 = now lose win a; k2 = win; k3 = win; k4 = win; k5 = win; k6 = now lose win f }
  end
  else if (a = c && turns table b a) || (b = d && turns table c b) || (c = e && turns table d c) || (d = f && turns table e d) then
    { k1 = a; k2 = (if a = c && turns table b a then a else b); k3 = (if b = d && turns table c b then b else c);
      k4 = (if c = e && turns table d c then c else d); k5 = (if d = f && turns table e d then d else e); k6 = f }
  else begin
    if a = d && a = e && free table same a b c then { k1 = a; k2 = a; k3 = a; k4 = a; k5 = a; k6 = f }                                 (* X . . X X f *)
    else if b = e && (a = b || f = b) && free table same b c d then { k1 = a; k2 = b; k3 = b; k4 = b; k5 = b; k6 = f }                 (* X X . . X f  or  a X . . X X *)
    else if c = f && b = c && free table same c d e then { k1 = a; k2 = b; k3 = c; k4 = c; k5 = c; k6 = c }                            (* a X X . . X *)
    else s
  end

(* Five times is enough for [again]: a history has at most five changes, and each time takes one away. *)
let[@def] told_all (r : rule) (s : six) =
  if r.again = 0 then told r.table r.later r.same s
  else
    let s1 = told r.table r.later r.same s in let s2 = told r.table r.later r.same s1 in let s3 = told r.table r.later r.same s2 in
    let s4 = told r.table r.later r.same s3 in told r.table r.later r.same s4

(* {1 One year of the result}  [raw] and [made] are the classes before and after, [t] is the year and [n] the last. *)

let[@def] letter (s : six) (t : int) = match t with 1 -> s.k1 | 2 -> s.k2 | 3 -> s.k3 | 4 -> s.k4 | 5 -> s.k5 | _ -> s.k6

let[@def] kind_says (r : rule) (raw : int list) (made : int list) (n : int) (t : int) =
  let found = group (nth made (t - 1)) in
  if t <= 5 || n = 6 then
    found = letter (told_all r { k1 = group (nth raw 0); k2 = group (nth raw 1); k3 = group (nth raw 2); k4 = group (nth raw 3); k5 = group (nth raw 4); k6 = group (nth raw 5) }) t
  else if t = n then found = group (nth raw (t - 1))
  else
    let before = group (nth made (t - 2)) in
    let own = group (nth raw (t - 1)) in
    if group (nth raw t) = before && turns r.table own before then found = before else found = own

(* A year that keeps its kind keeps its class. *)
let[@def] class_says (raw : int list) (crop : int list) (made : int list) (n : int) (t : int) =
  let c = nth made (t - 1) in
  if group c = group (nth raw (t - 1)) then c = nth raw (t - 1)
  else if group c = 8 then (if nth crop (t - 1) = 0 then c = 8 else c = nth crop (t - 1))
  else if group c = 2 then begin
    let before = if t = 1 then 0 else if t <= 5 || n = 6 then nth raw (t - 2) else nth made (t - 2) in
    if before = 2 || before = 3 || before = 4 then c = before else c = 2
  end
  else c = group c && 0 < c

let[@def] status_says (status : int list) (n : int) (t : int) = nth status (t - 1) = (if t < n then 1 else 0)

let[@def] says (r : rule) (h : history) (o : Corrected.result) (n : int) (t : int) =
  has_length h.y n && has_length h.crop n && has_length o.classes n && has_length o.status n && 6 <= n && n <= 40
  && (t < 1 || n < t || (kind_says r h.y o.classes n t && class_says h.y h.crop o.classes n t && status_says o.status n t))

(* {1 What is refused, and why} *)

type reason =
  | Table_length                 (* the table has not 49 numbers *)
  | Table_place of int           (* one of them is not 0 or 1, or a kind may be corrected to itself *)
  | Argument                     (* [later], [same] or [again] is not 0 or 1 *)
  | Few | Many                   (* fewer than 6 years, or more than 40 *)
  | Lengths                      (* the two lists differ *)
  | Class_of of int              (* the raw class of this year *)
  | Crop_of of int               (* the crop class of this year *)

let[@def] rec differ (a : int list) (b : int list) =
  match a, b with [], [] -> false | _ :: a, _ :: b -> differ a b | _ -> true

let[@def] rec longer (l : int list) (n : int) = match l with [] -> false | _ :: later -> n <= 0 || longer later (n - 1)

let[@def transparent] good_class (c : int) = match c with 0 | 1 | 2 | 3 | 4 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 -> true | _ -> false
let[@def transparent] good_crop (c : int) = match c with 0 | 8 | 9 | 10 | 11 -> true | _ -> false

let[@def] good_place (table : int iarray) (i : int) =
  match Values.item table i with 0 -> true | 1 -> (match i with 0 | 8 | 16 | 24 | 32 | 40 | 48 -> false | _ -> true) | _ -> false

let[@def] is_reason (r : rule) (h : history) (why : reason) =
  match why with
  | Table_length -> Iarray.length r.table <> 49
  | Table_place i -> 0 <= i && i <= 48 && not (good_place r.table i)
  | Argument -> (r.later <> 0 && r.later <> 1) || (r.same <> 0 && r.same <> 1) || (r.again <> 0 && r.again <> 1)
  | Few -> not (longer h.y 5)
  | Many -> longer h.y 40
  | Lengths -> differ h.y h.crop
  | Class_of t -> 1 <= t && longer h.y (t - 1) && not (good_class (nth h.y (t - 1)))
  | Crop_of t -> 1 <= t && longer h.crop (t - 1) && not (good_crop (nth h.crop (t - 1)))
