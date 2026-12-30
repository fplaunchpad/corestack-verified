(* The corners of the rings of one part: no ring passes one twice, and in the order that is given each ring has at most one corner in common with all those before
   it together. All corners are sorted with the place of their ring in the order, so equal ones stand together. *)
open Bigint
open In_shapes
open Edge_spec

(* A corner of the ring that has the place [turn] in the order. *)
type entry = { spot : point; turn : t }

(* {1 Order} *)
let[@def transparent] frac_le (a : Area_spec.fraction) (b : Area_spec.fraction) : bool = a.Area_spec.n * b.Area_spec.d <= b.Area_spec.n * a.Area_spec.d
let[@def transparent] frac_eq (a : Area_spec.fraction) (b : Area_spec.fraction) : bool = a.Area_spec.n * b.Area_spec.d = b.Area_spec.n * a.Area_spec.d
let[@def] right_spot (p : point) : bool = 0Z < p.px.Area_spec.d && 0Z < p.py.Area_spec.d
let[@def] one_spot (p : point) (q : point) : bool = frac_eq p.px q.px && frac_eq p.py q.py
let[@def] spot_first (p : point) (q : point) : bool = if frac_eq p.py q.py then frac_le p.px q.px && not (frac_eq p.px q.px) else frac_le p.py q.py
let[@def] goes_before (by_turn : bool) (a : entry) (b : entry) : bool =
  if by_turn then a.turn < b.turn else if one_spot a.spot b.spot then a.turn < b.turn else spot_first a.spot b.spot
let[@def] right_entry (a : entry) : bool = right_spot a.spot
let (le_over @ total) (a : {a : Area_spec.fraction | 0Z < a.Area_spec.d}) (b : {b : Area_spec.fraction | 0Z < b.Area_spec.d}) (c : {c : Area_spec.fraction | 0Z < c.Area_spec.d}) :
    {u : unit | not (frac_le a b && frac_le b c) || (frac_le a c && frac_eq a c === (frac_eq a b && frac_eq b c))} =
  Point_laws.scaled b.Area_spec.d (a.Area_spec.n * c.Area_spec.d) (c.Area_spec.n * a.Area_spec.d); Point_laws.scaled c.Area_spec.d (a.Area_spec.n * b.Area_spec.d) (b.Area_spec.n * a.Area_spec.d); Point_laws.scaled a.Area_spec.d (b.Area_spec.n * c.Area_spec.d) (c.Area_spec.n * b.Area_spec.d);
  let _ : {u : unit | b.Area_spec.d * (a.Area_spec.n * c.Area_spec.d) = c.Area_spec.d * (a.Area_spec.n * b.Area_spec.d) && c.Area_spec.d * (b.Area_spec.n * a.Area_spec.d) = a.Area_spec.d * (b.Area_spec.n * c.Area_spec.d) && a.Area_spec.d * (c.Area_spec.n * b.Area_spec.d) = b.Area_spec.d * (c.Area_spec.n * a.Area_spec.d)} = () in ()
let (eq_over @ total) (b : {b : Area_spec.fraction | 0Z < b.Area_spec.d}) (a : {a : Area_spec.fraction | 0Z < a.Area_spec.d}) (c : {c : Area_spec.fraction | 0Z < c.Area_spec.d && frac_eq a b && frac_eq a c}) : {u : unit | frac_eq b c} =
  le_over b a c; le_over c a b
let (before_over @ total) (t_ : bool) (a : {a : entry | right_entry a}) (b : {b : entry | right_entry b}) (c : {c : entry | right_entry c && goes_before t_ a b && goes_before t_ b c}) :
    {u : unit | goes_before t_ a c && (t_ || not (one_spot a.spot c.spot) || one_spot a.spot b.spot)} =
  goes_before_def t_ a b; goes_before_def t_ b c; goes_before_def t_ a c; right_entry_def a; right_entry_def b; right_entry_def c; let p = a.spot in let q = b.spot in let r = c.spot in
  right_spot_def p; right_spot_def q; right_spot_def r; one_spot_def p q; one_spot_def q r; one_spot_def p r; spot_first_def p q; spot_first_def q r; spot_first_def p r; le_over p.py q.py r.py; le_over p.px q.px r.px;
  le_over q.py p.py r.py; le_over p.py r.py q.py

(* {1 Lists of entries} *)
let[@def] same_frac (a : Area_spec.fraction) (b : Area_spec.fraction) : bool = a.Area_spec.n = b.Area_spec.n && a.Area_spec.d = b.Area_spec.d
let[@def] same_spot (p : point) (q : point) : bool = same_frac p.px q.px && same_frac p.py q.py
let (spot_same @ total) (p : point) (q : point) : {u : unit | same_spot p q === (p === q)} = same_spot_def p q; same_frac_def p.px q.px; same_frac_def p.py q.py
let[@def] same_entry (a : entry) (b : entry) : bool = same_frac a.spot.px b.spot.px && same_frac a.spot.py b.spot.py && a.turn = b.turn
let (entry_same @ total) (a : entry) (b : entry) : {u : unit | same_entry a b === (a === b)} = same_entry_def a b; same_frac_def a.spot.px b.spot.px; same_frac_def a.spot.py b.spot.py
let[@def] rec times_in (x : entry) (l : entry list) : t = match l with [] -> 0Z | a :: rest -> times_in x rest + (if same_entry a x then 1Z else 0Z)
let rec (times_up @ total) (x : entry) (l : entry list) : {u : unit | 0Z <= times_in x l} = times_in_def x l; match l with [] -> () | _ :: rest -> times_up x rest
let[@def] rec all_right (l : entry list) : bool = match l with [] -> true | a :: rest -> right_entry a && all_right rest
(* Each entry is strictly before the next one. *)
let[@def] rec strictly (t_ : bool) (l : entry list) : bool = match l with [] -> true | a :: rest -> (match rest with [] -> true | b :: _ -> goes_before t_ a b) && strictly t_ rest
let rec (after_first @ total) (t_ : bool) (a : entry) (l : {l : entry list | strictly t_ (a :: l) && all_right (a :: l)}) (x : {x : entry | 0Z < times_in x l}) : {u : unit | goes_before t_ a x && right_entry x} =
  strictly_def t_ (a :: l); all_right_def (a :: l); all_right_def l; times_in_def x l;
  match l with [] -> () | b :: rest -> entry_same b x; strictly_def t_ l; if same_entry b x then () else (times_up x rest; after_first t_ b rest x; before_over t_ a b x)
let (not_itself @ total) (t_ : bool) (a : entry) : {u : unit | not (goes_before t_ a a)} = goes_before_def t_ a a; one_spot_def a.spot a.spot
let rec (each_once @ total) (t_ : bool) (l : {l : entry list | strictly t_ l && all_right l}) (x : entry) : {u : unit | times_in x l <= 1Z} =
  strictly_def t_ l; all_right_def l; times_in_def x l;
  match l with [] -> () | a :: rest -> times_up x rest; entry_same a x; each_once t_ rest x; if same_entry a x && 0Z < times_in x rest then (after_first t_ a rest x; not_itself t_ a) else ()
(* Of two different entries one is before the other. *)
let rec (one_first @ total) (t_ : bool) (l : {l : entry list | strictly t_ l && all_right l}) (x : {x : entry | 0Z < times_in x l}) (y : {y : entry | 0Z < times_in y l && not (same_entry x y)}) : {u : unit | goes_before t_ x y || goes_before t_ y x} =
  strictly_def t_ l; all_right_def l; times_in_def x l; times_in_def y l; entry_same x y;
  match l with [] -> () | a :: rest -> entry_same a x; entry_same a y; if same_entry a x then after_first t_ a rest y else if same_entry a y then after_first t_ a rest x else one_first t_ rest x y

(* {1 Corners that an earlier ring has too} *)
let[@def] rec met_again (l : entry list) : entry list =
  match l with [] -> [] | a :: rest -> let more = met_again rest in (match rest with [] -> more | b :: _ -> if one_spot a.spot b.spot then b :: more else more)
let rec (again_right @ total) (l : {l : entry list | all_right l}) : {u : unit | all_right (met_again l)} =
  all_right_def l; met_again_def l; all_right_def (met_again l); match l with [] -> () | _ :: rest -> all_right_def rest; again_right rest
let rec (again_after @ total) (a : entry) (l : {l : entry list | strictly false (a :: l) && all_right (a :: l)}) (x : {x : entry | 0Z < times_in x l && one_spot a.spot x.spot}) : {u : unit | 0Z < times_in x (met_again (a :: l))} =
  strictly_def false (a :: l); all_right_def (a :: l); all_right_def l; times_in_def x l; met_again_def (a :: l); 
  match l with
  | [] -> ()
  | b :: rest ->
    let more = met_again l in times_in_def x (b :: more); times_up x more; entry_same b x;
    if same_entry b x then () else (times_up x rest; strictly_def false l; after_first false b rest x; before_over false a b x; one_spot_def a.spot b.spot; one_spot_def a.spot x.spot; one_spot_def b.spot x.spot;
      let p = a.spot in let q = b.spot in let r = x.spot in right_entry_def a; right_entry_def b; right_entry_def x; right_spot_def p; right_spot_def q; right_spot_def r; eq_over q.py p.py r.py; eq_over q.px p.px r.px; again_after b rest x)
let rec (again_found @ total) (l : {l : entry list | strictly false l && all_right l}) (x : {x : entry | 0Z < times_in x l}) (y : {y : entry | 0Z < times_in y l && x.turn < y.turn && one_spot x.spot y.spot}) : {u : unit | 0Z < times_in y (met_again l)} =
  strictly_def false l; all_right_def l; times_in_def x l; times_in_def y l; met_again_def l;
  match l with
  | [] -> ()
  | a :: rest ->
    entry_same a x; entry_same a y;
    if same_entry a x then again_after a rest y
    else if same_entry a y then (after_first false a rest x; goes_before_def false a x; one_spot_def x.spot y.spot; one_spot_def y.spot x.spot)
    else (again_found rest x y; match rest with [] -> () | b :: _ -> times_in_def y (b :: met_again rest))

(* {1 Sorting} *)
let[@def] rec entries (l : entry list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + entries rest
let rec (entries_up @ total) (l : entry list) : {u : unit | 0Z <= entries l} = entries_def l; match l with [] -> () | _ :: rest -> entries_up rest
let[@def] rec zipped (t_ : bool) (k : entry list) (l : entry list) : entry list =
  match k with
  | [] -> l
  | a :: k_later -> (match l with [] -> k | b :: l_later -> ghost_ (entries_def k; entries_def l; entries_up k_later; entries_up l_later); if goes_before t_ b a then b :: zipped t_ (a :: k_later) l_later else a :: zipped t_ k_later (b :: l_later))
[@@decreases entries k + entries l]
let[@def] rec zipped_by_two (t_ : bool) (l : entry list list) : entry list list = match l with [] -> [] | k :: later -> (match later with [] -> [ k ] | m :: rest -> zipped t_ k m :: zipped_by_two t_ rest)
let[@def] rec all_zipped (t_ : bool) (l : entry list list) : entry list = match l with [] -> [] | k :: later -> zipped t_ k (all_zipped t_ later)
let[@def] rec zipped_in (t_ : bool) (rounds : t) (l : entry list list) : entry list = if 0Z < rounds then zipped_in t_ (rounds - 1Z) (zipped_by_two t_ l) else all_zipped t_ l
[@@decreases if 0Z < rounds then rounds else 0Z]
let[@def] rec singles (l : entry list) : entry list list = match l with [] -> [] | a :: later -> [ a ] :: singles later
let[@def] put_in_order (t_ : bool) (l : entry list) : entry list = zipped_in t_ 32Z (singles l)
let[@def] rec times_in_all (x : entry) (l : entry list list) : t = match l with [] -> 0Z | k :: later -> times_in x k + times_in_all x later
(* {1 The check}  Of all corners, each with the place of its ring. *)
let[@def] few_touch (l : entry list) : bool =
  let k = put_in_order false l in all_right k && strictly false k && (let m = put_in_order true (met_again k) in all_right m && strictly true m)
