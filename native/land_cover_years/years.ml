(* Part C as it runs, proved to give the answer of [corrected.ml]. *)
open Years_spec
open Corrected
open Lists

(* {1 Kinds and the table} *)

let[@inline] (kind_of @ total) (c : int) : {k : int | k = kind c} =
  ghost_ (kind_def c; is_water_def c; is_crop_def c);
  if c < 2 then c else if c <= 4 then 2 else if c < 8 then c else if c <= 11 then 8 else c

let[@inline] (rank_of @ total) (k : int) : {i : int | i = rank k && -1 <= i && i <= 6} =
  ghost_ (rank_def k);
  match k with 1 -> 0 | 2 -> 1 | 6 -> 2 | 7 -> 3 | 8 -> 4 | 12 -> 5 | 13 -> 6 | _ -> -1

let (may_of @ total) (table : int iarray) (a : int) (b : int) : {u : bool | u = may table a b} =
  ghost_ (may_def table a b);
  if a = b then false
  else begin
    let i = rank_of a in let j = rank_of b in
    0 <= i && 0 <= j && Values.get table (7 * i + j) = 1
  end

(* {1 Step 2} *)

let[@inline] (alone @ total) (table : int iarray) (a : int) (b : int) (c : int) : {u : bool | u = (a = c && may table a b)} =
  a = c && may_of table a b

let[@inline] (one @ total) (k : int) (a : int) : {n : int | n = (if k = a then 1 else 0)} = if k = a then 1 else 0

(* The kind [a] against the kind [b], which come one after the other in a run of two. *)
let (decide @ total) (r : rule) (s : six) (a : int) (b : int) :
    {o : six | o === (if count s b < count s a || (count s b = count s a && r.later <> 1) then every_other s b a else every_other s a b)} =
  ghost_ (count_def s a; count_def s b; every_other_def s a b; every_other_def s b a);
  let { k1; k2; k3; k4; k5; k6 } = s in
  let n = one k1 a + one k2 a + one k3 a + one k4 a + one k5 a + one k6 a in
  let m = one k1 b + one k2 b + one k3 b + one k4 b + one k5 b + one k6 b in
  let first = m < n || (m = n && r.later <> 1) in
  let loser = if first then b else a in let winner = if first then a else b in
  let[@inline] (turn @ total) (k : int) : {v : int | v = (if k = loser then winner else k)} = if k = loser then winner else k in
  { k1 = turn k1; k2 = turn k2; k3 = turn k3; k4 = turn k4; k5 = turn k5; k6 = turn k6 }

let (two_of @ total) (r : rule) (s : six) : {o : six | o === if_two r s} =
  ghost_ (if_two_def r s; majority_def r s 2; majority_def r s 3; majority_def r s 4);
  let { k1; k2; k3; k4; k5; k6 } = s in
  let t = r.table in
  let s2 = alone t k1 k2 k3 in let s3 = alone t k2 k3 k4 in let s4 = alone t k3 k4 k5 in let s5 = alone t k4 k5 k6 in
  if s2 && s3 && not s4 && not s5 then decide r s k1 k2
  else if s3 && s4 && not s2 && not s5 then decide r s k2 k3
  else if s4 && s5 && not s2 && not s3 then decide r s k3 k4
  else s

let (pair_of @ total) (r : rule) (s : six) : {o : six | o === with_pair r s} =
  ghost_ (with_pair_def r s);
  let { k1; k2; k3; k4; k5; k6 } = s in
  let[@inline] (both @ total) (a : int) (b : int) (c : int) : {u : bool | u = (may r.table a b && may r.table a c && (b <> c || r.same = 1))} =
    (b <> c || r.same = 1) && may_of r.table a b && may_of r.table a c in
  if k1 = k4 && k5 = k1 && both k1 k2 k3 then { k1; k2 = k1; k3 = k1; k4; k5; k6 }
  else if k2 = k5 && (k1 = k2 || k6 = k2) && both k2 k3 k4 then { k1; k2; k3 = k2; k4 = k2; k5; k6 }
  else if k3 = k6 && k2 = k3 && both k3 k4 k5 then { k1; k2; k3; k4 = k3; k5 = k3; k6 }
  else s

let (round_of @ total) (r : rule) (s : six) : {o : six | o === round r s} =
  ghost_ (round_def r s; with_long_run_def s 2 5; with_long_run_def s 2 4; with_long_run_def s 3 5; each_single_def r.table s; if_two_def r s);
  let { k1; k2; k3; k4; k5; k6 } = s in
  let t = r.table in
  let s2 = alone t k1 k2 k3 in let s3 = alone t k2 k3 k4 in let s4 = alone t k3 k4 k5 in let s5 = alone t k4 k5 k6 in
  if not (s2 || s3 || s4 || s5) then pair_of r s
  else if s3 && s4 && s2 then { k1; k2 = k1; k3 = k1; k4 = k1; k5 = k1; k6 = (if s5 then k1 else k6) }
  else if s3 && s4 && s5 then { k1; k2; k3 = k2; k4 = k2; k5 = k2; k6 = k2 }
  else if (s2 && s3) || (s3 && s4) || (s4 && s5) then
    two_of r { k1; k2 = (if s2 && not s3 then k1 else k2); k3; k4; k5 = (if s5 && not s4 then k4 else k5); k6 }
  else { k1; k2 = (if s2 then k1 else k2); k3 = (if s3 then k2 else k3); k4 = (if s4 then k3 else k4); k5 = (if s5 then k4 else k5); k6 }

let rec (rounds_of @ total) (r : rule) (s : six) : {o : six | o === Rounds.rounds r s} =
  ghost_ (Rounds.rounds_def r s; Rounds.fewer r s; Rounds.changes_def s; Rounds.changes_def (round r s));
  let next = round_of r s in
  if Rounds.equal next s then s else rounds_of r next
[@@decreases Rounds.changes s]

(* {1 The history} *)

(* What a kind [k] is as a class, for a year with the raw class [own] and the crop class [crop], after a
   year with the class [before]. *)
let[@inline] (class_of @ total) (k : int) (own : int) (crop : int) (before : int) :
    {c : int | c = (if k = 8 then (if is_crop own then own else if crop <> 0 then crop else 8)
      else if k = 2 then (if is_water own then own else if is_water before then before else 2) else k)} =
  ghost_ (is_crop_def own; is_water_def own; is_water_def before);
  if k = 8 then (if 8 <= own && own <= 11 then own else if crop <> 0 then crop else 8)
  else if k = 2 then (if 2 <= own && own <= 4 then own else if 2 <= before && before <= 4 then before else 2)
  else k

(* The years from year [t] on, after a year with the corrected kind [a] and the class [before]. *)
let rec (walk @ total) (r : rule) (h : {h : history | size h.crop = size h.y && size h.y <= 40} @ ghost)
    (t : {t : int | 6 <= t && t <= size h.y + 1 && 6 < size h.y} @ ghost)
    (y : {l : int list | l === from h.y t}) (crop : {l : int list | l === from h.crop t})
    (a : {a : int | a = corrected r h.y (t - 1)}) (before : {c : int | c = class_at r h (t - 1)}) :
    {o : int list | o === classes_from r h (size h.y) t} =
  ghost_ (classes_from_def r h (size h.y) t; from_is h.y t; from_is h.crop t);
  match y, crop with
  | own :: later, extra :: crops ->
    ghost_ (
      from_is h.y (t + 1); from_is h.crop (t + 1); from_def h.y t;
      corrected_def r h.y t; corrected_def r h.y (t - 1); raw_kind_def h.y t; raw_kind_def h.y (t + 1);
      later_kind_def r.table (raw_kind h.y) (first_six r h.y) (size h.y) t; class_at_def r h t);
    let b = kind_of own in
    let k = (match later with
      | [] -> b
      | next :: _ -> if a <> b && kind_of next = a && may_of r.table a b then a else b) in
    let c = class_of k own extra before in
    c :: walk r h (ghost_ (t + 1)) later crops k c
  | _ -> []
[@@decreases let t : int = t in let n : int = size h.y in if t <= n then n - t + 1 else 0]

let[@inline] (first_of @ total) (r : rule) (y : int list @ ghost) (s : {s : six | s === six_of y}) : {o : six | o === first_six r y} =
  ghost_ (first_six_def r y);
  if r.again = 1 then rounds_of r s else round_of r s

(* The classes of years 1 to 5, which step 2 makes, and of year 6 when there is no other. *)
let (early @ total) (r : rule) (h : history) (n : {n : int | n = size h.y && 6 <= n}) (first : {s : six | s === first_six r h.y}) (t : {t : int | 1 <= t && (t <= 5 || (t = 6 && n = 6))}) :
    {u : unit | corrected r h.y t = at first t
      && class_at r h t = (let k = at first t in let own = year h.y t in let extra = year h.crop t in let before = (if t = 1 then 0 else year h.y (t - 1)) in
        if k = 8 then (if is_crop own then own else if extra <> 0 then extra else 8)
        else if k = 2 then (if is_water own then own else if is_water before then before else 2) else k)
      && classes_from r h n t === class_at r h t :: classes_from r h n (t + 1)} =
  corrected_def r h.y t; later_kind_def r.table (raw_kind h.y) (first_six r h.y) (size h.y) t; class_at_def r h t; is_water_def 0; classes_from_def r h n t

let (classes_of @ total) (r : rule) (h : {h : history | 6 <= size h.y && size h.y <= 40 && size h.crop = size h.y}) :
    {o : int list | o === classes_from r h (size h.y) 1} =
  ghost_ (six_years h.y; six_years h.crop);
  match h.y, h.crop with
  | y1 :: y2 :: y3 :: y4 :: y5 :: y6 :: later, c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: crops ->
    ghost_ (six_of_def h.y;
      from_start h.y; from_is h.y 1; from_is h.y 2; from_is h.y 3; from_is h.y 4; from_is h.y 5; from_is h.y 6;
      from_start h.crop; from_is h.crop 1; from_is h.crop 2; from_is h.crop 3; from_is h.crop 4; from_is h.crop 5; from_is h.crop 6);
    let first = first_of r (ghost_ h.y) { k1 = kind_of y1; k2 = kind_of y2; k3 = kind_of y3; k4 = kind_of y4; k5 = kind_of y5; k6 = kind_of y6 } in
    ghost_ (let n = size h.y in early r h n first 1; early r h n first 2; early r h n first 3; early r h n first 4; early r h n first 5; if n = 6 then early r h n first 6 else ();
      is_water_def 0; from_is h.y 7; classes_from_def r h n 7);
    let o1 = class_of first.k1 y1 c1 0 in let o2 = class_of first.k2 y2 c2 y1 in let o3 = class_of first.k3 y3 c3 y2 in
    let o4 = class_of first.k4 y4 c4 y3 in let o5 = class_of first.k5 y5 c5 y4 in
    let rest = (match later with
      | [] -> [class_of first.k6 y6 c6 y5]
      | _ -> walk r h (ghost_ 6) (y6 :: later) (c6 :: crops) first.k5 o5) in
    o1 :: o2 :: o3 :: o4 :: o5 :: rest
  | _ -> []

let rec (status_of @ total) (y : int list) (n : {n : int | n = size y && n <= 40} @ ghost) (t : {t : int | 1 <= t && t <= n + 1} @ ghost) (rest : {l : int list | l === from y t}) :
    {o : int list | o === status_from n t} =
  ghost_ (status_from_def n t; status_at_def n t; from_is y t; if t <= n then from_is y (t + 1) else ());
  match rest with
  | [] -> []
  | _ :: later -> (match later with [] -> 0 | _ -> 1) :: status_of y n (ghost_ (t + 1)) later
[@@decreases let t : int = t in let n : int = n in if t <= n then n - t + 1 else 0]

(* {1 What is accepted} *)

let rec (table_check @ total) (table : int iarray) (i : {i : int | 0 <= i && i <= 49}) : {u : bool | u = table_good table i} =
  ghost_ (table_good_def table i; on_diagonal_def i);
  if i = 49 then true
  else
    let v = Values.get table i in
    (v = 0 || (v = 1 && not (Int.Refined.rem i 8 = 0))) && table_check table (i + 1)
[@@decreases let i : int = i in 49 - i]

let (rule_check @ total) (r : rule) : {u : bool | u = rule_good r} =
  ghost_ (rule_good_def r; yes_or_no_def r.later; yes_or_no_def r.same; yes_or_no_def r.again);
  Iarray.length r.table = 49 && table_check r.table 0 && (r.later = 0 || r.later = 1) && (r.same = 0 || r.same = 1) && (r.again = 0 || r.again = 1)

let rec (size_of @ total) (l : int list) : {n : int | n = size l} =
  ghost_ (size_def l);
  match l with [] -> 0 | _ :: later -> let n = size_of later in if 40 <= n then 41 else n + 1

let rec (classes_check @ total) (l : int list) : {u : bool | u = classes_good l} =
  ghost_ (classes_good_def l);
  match l with [] -> true | c :: later -> ghost_ (is_class_def c); 0 <= c && c <= 13 && c <> 5 && classes_check later

let rec (crops_check @ total) (l : int list) : {u : bool | u = crops_good l} =
  ghost_ (crops_good_def l);
  match l with [] -> true | c :: later -> ghost_ (is_crop_def c); (c = 0 || (8 <= c && c <= 11)) && crops_check later

let (history_check @ total) (h : history) : {u : bool | u = history_good h} =
  ghost_ (history_good_def h);
  let n = size_of h.y in
  6 <= n && n <= 40 && size_of h.crop = n && classes_check h.y && crops_check h.crop

(* {1 The answer} *)

let (result @ total) (r : rule) (h : {h : history | history_good h}) : {o : Corrected.result | o === result_of r h} =
  ghost_ (history_good_def h; result_of_def r h; from_start h.y);
  { classes = classes_of r h; status = status_of h.y (ghost_ (size h.y)) (ghost_ 1) h.y }

let (correct @ total) (r : rule) (h : history) : {o : Corrected.result option | o === answer r h} =
  ghost_ (answer_def r h);
  if rule_check r && history_check h then Some (result r h) else None
