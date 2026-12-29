(* A question is refused for the reasons of [is_refused] of plain.ml, and for no other. *)
open Bigint
open Cell_spec
open Question_spec
open Plain
open Place_laws

(* {1 What stands where} *)

(* The lines of table 1, 2 or 3 of the line [l] of the input, from the place of the first one on. *)
let (stands_is @ total) (l : word list) (q : {q : question | stands l q}) :
    {u : unit | let k = number_at l 0Z in
      is_kind k && q.kind = k && q.a = number_at l 1Z && q.b = number_at l 2Z && q.c = number_at l 3Z && q.d = number_at l 4Z && q.e = number_at l 5Z
      && q.odd_ === (odd_at l 1Z || odd_at l 2Z || odd_at l 3Z || odd_at l 4Z || odd_at l 5Z) && is_formed q
      && is_shape (numbers_in k 1Z) (bags_in k 1Z) && is_shape (numbers_in k 2Z) (bags_in k 2Z) && is_shape (numbers_in k 3Z) (bags_in k 3Z)
      && layer_stands l 6Z (numbers_in k 1Z) (bags_in k 1Z) q.table1 && layer_stands l (second l) (numbers_in k 2Z) (bags_in k 2Z) q.table2 && layer_stands l (third l) (numbers_in k 3Z) (bags_in k 3Z) q.table3
      && line_count l 6Z = how_many (lines_in q.table1) && line_count l (second l) = how_many (lines_in q.table2) && line_count l (third l) = how_many (lines_in q.table3)
      && lines_stand l 8Z (numbers_in k 1Z) (bags_in k 1Z) (lines_in q.table1) && lines_stand l (second l + 2Z) (numbers_in k 2Z) (bags_in k 2Z) (lines_in q.table2)
      && lines_stand l (third l + 2Z) (numbers_in k 3Z) (bags_in k 3Z) (lines_in q.table3) && (not (is_there q.table1) || number_at l 7Z = how_many (lines_in q.table1))} =
  let k = number_at l 0Z in let e = second l in let z = third l in
  stands_def l q; shapes k 1Z; shapes k 2Z; shapes k 3Z; line_count_def l 6Z; line_count_def l e; line_count_def l z; lines_in_def q.table1; lines_in_def q.table2; lines_in_def q.table3; how_many_def []; is_there_def q.table1;
  layer_stands_def l 6Z (numbers_in k 1Z) (bags_in k 1Z) q.table1; layer_stands_def l e (numbers_in k 2Z) (bags_in k 2Z) q.table2; layer_stands_def l z (numbers_in k 3Z) (bags_in k 3Z) q.table3;
  lines_stand_def l 8Z (numbers_in k 1Z) (bags_in k 1Z) []; lines_stand_def l (e + 2Z) (numbers_in k 2Z) (bags_in k 2Z) []; lines_stand_def l (z + 2Z) (numbers_in k 3Z) (bags_in k 3Z) []

(* The first line and the others; [n] is how many there are. *)
let (first_line @ total) (l : word list) (p : t) (g : t) (h : t) (xs : {xs : line list | lines_stand l p g h xs}) :
    {u : unit | match xs with [] -> how_many xs = 0Z
      | x :: r -> let next = behind_line l p g h in how_many xs = 1Z + how_many r && 0Z <= how_many r && 0Z <= p && p < next && line_stands l p g h x && nums_at l p x.nums && length x.nums = g && lines_stand l next g h r} =
  lines_stand_def l p g h xs; how_many_def xs; match xs with [] -> () | x :: r -> many_up r; line_stands_def l p g h x

(* {1 Argument} *)

let (argument_is @ total) (l : word list) (q : {q : question | stands l q}) : {u : unit | bad_argument l === not (arguments_right q)} =
  stands_is l q; bad_argument_def l; arguments_right_def q; let k = number_at l 0Z in is_kind_def k; let a = number_at l 1Z in let b = number_at l 2Z in let c = number_at l 3Z in let d = number_at l 4Z in let e = number_at l 5Z in
  from_to_def 1_900Z a 2_200Z; from_to_def 1_900Z b 2_200Z; from_to_def 0Z c 1Z; from_to_def 0Z d 1Z; from_to_def 0Z e 1Z; from_to_def 0Z a 10_000Z; from_to_def 0Z b 10_000Z; from_to_def 1Z a 100_000Z; from_to_def 0Z b 1Z; from_to_def 0Z a 1_000_000Z;
  from_to_def 0Z a 2Z; from_to_def 0Z b 1_000_000_000Z; from_to_def 0Z c 1_000_000_000Z; from_to_def 0Z a 20_015_114Z; from_to_def 0Z b 20_015_114Z

(* {1 Size} *)

let (short_is @ total) (l : word list) (p : t) (b : {b : bag | bag_stands l p b}) (most : {m : t | 0Z <= m}) : {u : unit | (most < number_at l p) === not (is_short most b)} =
  bag_stands_def l p b; is_short_def most b; match b with Blank -> () | Full _ -> ()
let rec (long_is @ total) (l : word list) (p : t) (g : t) (h : {h : t | is_shape g h}) (xs : {xs : line list | lines_stand l p g h xs}) (most : {m : t | 0Z <= m}) : {u : unit | some_long l p g h (how_many xs) most === not (all_short most xs)} =
  first_line l p g h xs; some_long_def l p g h (how_many xs) most; all_short_def most xs; is_short_def most Blank;
  match xs with [] -> () | x :: r -> line_stands_def l p g h x; (if h = 0Z then () else short_is l (p + g) x.one most); (if h = 2Z then short_is l (behind_bag l (p + g)) x.two most else ()); long_is l (behind_line l p g h) g h r most
let (one_number @ total) (l : word list) (p : t) (x : {x : line | line_stands l p 1Z 0Z x}) : {u : unit | behind_line l p 1Z 0Z = p + 1Z && key x = number_at l p && x.odd === odd_at l p} =
  line_stands_def l p 1Z 0Z x; key_def x; field_at l p x.nums 0Z; some_odd_def l p (p + 1Z); some_odd_def l (p + 1Z) (p + 1Z)
let rec (in_is @ total) (l : word list) (p : t) (xs : {xs : line list | lines_stand l p 1Z 0Z xs}) (v : t) : {u : unit | stands_in l v p (p + how_many xs) === is_in v (asked xs)} =
  first_line l p 1Z 0Z xs; stands_in_def l v p (p + how_many xs); asked_def xs; is_in_def v (asked xs); match xs with [] -> () | x :: r -> one_number l p x; in_is l (p + 1Z) r v
let rec (twice_is @ total) (l : word list) (p : t) (xs : {xs : line list | lines_stand l p 1Z 0Z xs}) : {u : unit | some_twice l p (p + how_many xs) === not (all_different (asked xs))} =
  first_line l p 1Z 0Z xs; some_twice_def l p (p + how_many xs); asked_def xs; all_different_def (asked xs); match xs with [] -> () | x :: r -> one_number l p x; in_is l (p + 1Z) r (key x); twice_is l (p + 1Z) r
let (size_is @ total) (l : word list) (q : {q : question | stands l q}) : {u : unit | bad_size l === not (sizes_right q)} =
  stands_is l q; bad_size_def l; sizes_right_def q; let k = number_at l 0Z in is_kind_def k; let xs = lines_in q.table1 in let ys = lines_in q.table2 in let e = second l in
  most_lines_def k; most_in_bag_def k; let most = most_in_bag k in long_is l 8Z (numbers_in k 1Z) (bags_in k 1Z) xs most; long_is l (e + 2Z) (numbers_in k 2Z) (bags_in k 2Z) ys most;
  if k = 6Z then begin numbers_in_def k 1Z; bags_in_def k 1Z; twice_is l 8Z xs end else ()

(* {1 Range} *)

let (wrong_is @ total) (k : {k : t | is_kind k}) (table : {n : t | n = 1Z || n = 2Z || n = 3Z}) (j : {j : t | 0Z <= j}) (v : t) : {u : unit | is_wrong k table j v === not (fits (range_of k table j) v)} =
  is_kind_def k; is_wrong_def k table j v; range_of_def k table j; let r = range_of k table j in fits_def r v; match r with Always (a, b) | With_gaps (a, b) -> from_to_def a v b | From _ -> ()
let rec (wrongs_are @ total) (l : word list) (i : t) (a : {a : t list | nums_at l i a}) (k : {k : t | is_kind k}) (table : {n : t | n = 1Z || n = 2Z || n = 3Z}) (j : {j : t | 0Z <= j}) :
    {u : unit | some_wrong l i (i + length a) k table j === not (numbers_right k table j a)} =
  nums_at_def l i a; length_def a; length_up a; some_wrong_def l i (i + length a) k table j; numbers_right_def k table j a; match a with [] -> () | v :: r -> length_up r; wrong_is k table j v; wrongs_are l (i + 1Z) r k table (j + 1Z)
let rec (outside_is @ total) (l : word list) (i : t) (low : t) (high : t) (a : {a : t list | nums_at l i a}) : {u : unit | some_outside l i (i + length a) low high === not (all_from_to low high a)} =
  nums_at_def l i a; length_def a; length_up a; some_outside_def l i (i + length a) low high; all_from_to_def low high a; match a with [] -> () | v :: r -> length_up r; from_to_def low v high; outside_is l (i + 1Z) low high r
let rec (lines_bad @ total) (l : word list) (p : t) (k : {k : t | is_kind k}) (table : {n : t | n = 1Z || n = 2Z || n = 3Z}) (xs : {xs : line list | lines_stand l p (numbers_in k table) (bags_in k table) xs && (k <> 12Z || table = 1Z || xs === [])}) :
    {u : unit | bad_lines l p (numbers_in k table) (bags_in k table) (how_many xs) k table === not (lines_right k table (number_at l 1Z) xs)} =
  let g = numbers_in k table in let h = bags_in k table in let last = number_at l 1Z in
  first_line l p g h xs; bad_lines_def l p g h (how_many xs) k table; lines_right_def k table last xs;
  match xs with
  | [] -> ()
  | x :: r ->
    line_stands_def l p g h x; wrongs_are l p x.nums k table 0Z; bag_right_def k last x.one; lines_bad l (behind_line l p g h) k table r;
    if k = 12Z then begin
      numbers_in_def k table; bags_in_def k table; let q = p + g in
      if table = 1Z then begin bag_stands_def l q x.one; match x.one with Blank -> () | Full a -> outside_is l (q + 1Z) 1Z last a end else ()
    end else ()

(* {2 The periods} *)

(* A period with five numbers: its first day, how long it is and its value. *)
let (period_is @ total) (l : word list) (p : t) (x : {x : line | line_stands l p 5Z 0Z x}) :
    {u : unit | let d = day_at l p in behind_line l p 5Z 0Z = p + 5Z && field x.nums 0Z = d.year && field x.nums 1Z = d.month && field x.nums 2Z = d.date && field x.nums 3Z = number_at l (p + 3Z) && field x.nums 4Z = number_at l (p + 4Z)
      && (let s = (Rule_spec.period x).Rule_spec.days in s.Rule_spec.first = Calendar_laws.num d && s.Rule_spec.behind = Calendar_laws.num d + number_at l (p + 3Z))} =
  line_stands_def l p 5Z 0Z x; day_at_def l p; field_at l p x.nums 0Z; field_at l p x.nums 1Z; field_at l p x.nums 2Z; field_at l p x.nums 3Z; field_at l p x.nums 4Z; Rule_spec.period_def x; Calendar_laws.num_def (day_at l p)
let rec (days_are @ total) (l : word list) (p : t) (xs : {xs : line list | lines_stand l p 5Z 0Z xs}) : {u : unit | some_no_day l p (how_many xs) === not (dates_right xs)} =
  first_line l p 5Z 0Z xs; some_no_day_def l p (how_many xs); dates_right_def xs; match xs with [] -> () | x :: r -> period_is l p x; Calendar_laws.day_is (day_at l p); days_are l (p + 5Z) r
(* No length is below 0. *)
let[@def] rec none_short (xs : line list) : bool = match xs with [] -> true | x :: r -> 0Z <= field x.nums 3Z && none_short r
let rec (right_lengths @ total) (last : t) (xs : {xs : line list | lines_right 4Z 1Z last xs}) (l : word list) (p : {p : t | lines_stand l p 5Z 0Z xs}) : {u : unit | none_short xs} =
  first_line l p 5Z 0Z xs; lines_right_def 4Z 1Z last xs; none_short_def xs;
  match xs with
  | [] -> ()
  | x :: r ->
    period_is l p x; right_lengths last r l (p + 5Z); let a = x.nums in length_def a; field_def a 3Z; numbers_right_def 4Z 1Z 0Z a;
    (match a with [] -> () | _ :: a -> length_def a; field_def a 2Z; numbers_right_def 4Z 1Z 1Z a; (match a with [] -> () | _ :: a -> length_def a; field_def a 1Z; numbers_right_def 4Z 1Z 2Z a;
      (match a with [] -> () | _ :: a -> length_def a; field_def a 0Z; numbers_right_def 4Z 1Z 3Z a; (match a with [] -> () | v :: _ -> range_of_def 4Z 1Z 3Z; fits_def (range_of 4Z 1Z 3Z) v; from_to_def 1Z v 31Z))))
let rec (order_is @ total) (l : word list) (p : t) (xs : {xs : line list | lines_stand l p 5Z 0Z xs && dates_right xs && none_short xs}) : {u : unit | some_too_early l p (how_many xs) === not (in_order xs)} =
  first_line l p 5Z 0Z xs; some_too_early_def l p (how_many xs); dates_right_def xs; none_short_def xs; in_order_def xs;
  match xs with
  | [] -> ()
  | x :: r ->
    period_is l p x; let d = day_at l p in Calendar_laws.day_is d; order_is l (p + 5Z) r;
    first_line l (p + 5Z) 5Z 0Z r; how_many_def r; dates_right_def r; in_order_def [];
    (match r with [] -> () | y :: _ -> period_is l (p + 5Z) y; let b = day_at l (p + 5Z) in Calendar_laws.day_is b; let n = number_at l (p + 3Z) in Calendar_laws.later_is d n; Calendar_laws.earlier_is b (days_later d n))

let (range_is @ total) (l : word list) (q : {q : question | stands l q}) : {u : unit | bad_range l === not (ranges_right q)} =
  stands_is l q; bad_range_def l; ranges_right_def q; is_formed_def q; is_there_def q.table2; is_there_def q.table3; lines_in_def q.table2; lines_in_def q.table3; let k = number_at l 0Z in let xs = lines_in q.table1 in
  lines_bad l 8Z k 1Z xs; lines_bad l (second l + 2Z) k 2Z (lines_in q.table2); lines_bad l (third l + 2Z) k 3Z (lines_in q.table3);
  if k = 4Z then begin numbers_in_def k 1Z; bags_in_def k 1Z; days_are l 8Z xs; if lines_right k 1Z q.a xs && dates_right xs then begin right_lengths q.a xs l 8Z; order_is l 8Z xs end else () end else ()

let (refused_told @ total) (l : word list) (q : {q : question | stands l q}) : {u : unit | let why = refusal q in if why = 0Z then is_accepted l else is_refused l why && not (is_accepted l)} =
  refusal_def q; argument_is l q; size_is l q; range_is l q; is_accepted_def l; is_refused_def l (refusal q)
