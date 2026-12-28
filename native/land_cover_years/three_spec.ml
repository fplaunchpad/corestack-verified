(* Part B of the rule: version 3, for one pixel. Definition only. [l] holds the classes as they are at a
   moment of the correction, and years are numbered from 1. *)
open Years_spec

type args = { third : int; wet : int; town : int }

(* Year [t] becomes [v]. *)
let[@def] rec put (l : int list) (t : int) (v : int) : int list =
  match l with [] -> [] | x :: later -> if t = 1 then v :: later else x :: put later (t - 1) v

(* {1 Step 1}  Gaps. [filled l n t] is year [t] after the years 2 to [n - 1] are done. *)

let[@def] rec filled (l : int list) (n : int) (t : int) =
  let own : int = year l t in
  if 2 <= t && t <= n - 1 then begin
    let before : int = filled l n (t - 1) in
    if own = 0 && before <> 0 && year l (t + 1) <> 0 then (if t = 2 then year l 3 else before) else own
  end else own
[@@decreases let t : int = t in if 2 <= t then t else 0]

let[@def] no_gap (l : int list) (n : int) (t : int) =
  let v : int = filled l n t in
  if t = 1 && v = 0 then filled l n 2 else if t = n && v = 0 then filled l n (n - 1) else v

let[@def] rec without_gaps (l : int list) (n : int) (t : int) : int list =
  if 0 < t && t <= n then no_gap l n t :: without_gaps l n (t + 1) else []
[@@decreases let t : int = t in let n : int = n in if 0 < t && t <= n then n - t + 1 else 0]

(* {1 Step 2}  Odd years. *)

(* The lines of the table: the kind of both neighbours and the kind between them. *)
let[@def] in_table (g : args) (a : int) (b : int) =
  (a = 12 && (b = 6 || b = 8)) || (a = 6 && (b = 1 || b = 8 || b = 12)) || (a = 7 && (b = 6 || b = 8)) || (a = 8 && (b = 6 || b = 7 || b = 12))
  || (a = 2 && (b = 6 || b = 8) && g.wet <> 1) || (a = 1 && (b = 8 || b = 6))

let[@def] odd (g : args) (l : int list) (n : int) (t : int) =
  2 <= t && t <= n - 1 && kind (year l (t - 1)) = kind (year l (t + 1)) && in_table g (kind (year l (t - 1))) (kind (year l t))

(* Year [t] becomes a crop, the one of the year. Without one it keeps its class. *)
let[@def] to_crop (l : int list) (crop : int list) (t : int) = if year crop t = 0 then l else put l t (year crop t)

(* The classes after the odd year [t] is changed by the table. *)
let[@def] change (g : args) (l : int list) (crop : int list) (n : int) (t : int) =
  let a : int = kind (year l (t - 1)) in let b : int = kind (year l t) in
  if a = 8 then to_crop l crop t
  else if a = 2 then put l t (if g.wet = 2 then year l (t - 1) else 7)
  else if a = 1 && b = 8 then
    (if g.town = 1 then put l t 1 else to_crop (to_crop (to_crop l crop (t - 1)) crop t) crop (t + 1))
  else if a = 1 then
    (if 1 <= t - 2 && t + 2 <= n && year l (t - 2) = 1 && year l (t + 2) = 1 then put l t 1 else l)
  else put l t a

(* {1 Step 3}  Three passes. *)

(* How many of the years from 2 to [t] are odd. *)
let[@def] rec odd_years (g : args) (l : int list) (n : int) (t : int) =
  if 2 <= t then odd_years g l n (t - 1) + (if odd g l n t then 1 else 0) else 0
[@@decreases let t : int = t in if 2 <= t then t else 0]

(* For year 3 only the line 1, 6 applies, unless [all]. *)
let[@def] applies (all : bool) (l : int list) (t : int) = t <> 3 || all || (kind (year l (t - 1)) = 1 && kind (year l t) = 6)

let[@def] rec pass (g : args) (all : bool) (l : int list) (crop : int list) (n : int) (last : int) (t : int) : int list =
  if 0 < t && t <= last then
    pass g all (if odd g l n t && applies all l t then change g l crop n t else l) crop n last (t + 1)
  else l
[@@decreases let t : int = t in let last : int = last in if 0 < t && t <= last then last - t + 1 else 0]

let[@def] three_passes (g : args) (l : int list) (crop : int list) (n : int) : int list =
  let q : int = odd_years g l n (n - 1) in
  let all = g.third = 1 in
  if q = 1 then pass g all l crop n (n - 1) 2
  else if 2 <= q && q <= n - 4 then begin
    let l2 : int list = pass g false l crop n (n - 2) 2 in
    pass g all l2 crop n (n - 1) 2
  end
  else l

(* {1 Step 4}  The first year. *)

let[@def] first_year (l : int list) (crop : int list) =
  if year l 1 <> 1 then l
  else if year l 2 = 6 && year l 3 = 6 then put l 1 6
  else if is_crop (year l 2) && is_crop (year l 3) then to_crop l crop 1
  else l

(* {1 Input and answer} *)

(* 13 is a class of version 4 only. *)
let[@def] rec classes_3_good (l : int list) = match l with [] -> true | c :: later -> is_class c && c <> 13 && classes_3_good later

let[@def] args_good (g : args) = Corrected.yes_or_no g.third && 0 <= g.wet && g.wet <= 2 && Corrected.yes_or_no g.town

let[@def] history_3_good (h : history) =
  3 <= size h.y && size h.y <= 40 && size h.crop = size h.y && classes_3_good h.y && Corrected.crops_good h.crop

let[@def] version_3 (g : args) (h : history) : int list =
  let n : int = size h.y in
  first_year (three_passes g (without_gaps h.y n 1) h.crop n) h.crop

let[@def] answer_3 (g : args) (h : history) = if args_good g && history_3_good h then Some (version_3 g h) else None
