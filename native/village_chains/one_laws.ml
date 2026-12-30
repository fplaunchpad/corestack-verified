(* The second statement leaves no choice: two lists of numbers that are right for one line are the same. Nothing of the definition is used. *)
open Bigint
open Plain
open Plain_answers
open Ask_plain
open Unique_laws

(* [a] and [b] are the same in front of place [o], and have the same number at it. *)
let (one_more @ total) (a : t list) (b : t list) (o : {o : t | 0Z <= o && same_from a b 0Z o}) (v : {v : t | out a o = v && out b o = v}) : {u : unit | same_from a b 0Z (o + 1Z)} = longer a b 0Z o

(* {1 Section 5} *)

let rec (villages_one @ total) (l : t option list) (p : t) (m : t) (a : t list) (b : t list)
    (o : {o : t | 0Z <= o && same_from a b 0Z o && Works_plain.all_villages_say l p m a o && Works_plain.all_villages_say l p m b o}) : {u : unit | a === b} =
  Works_plain.all_villages_say_def l p m a o; Works_plain.all_villages_say_def l p m b o;
  if m <= 0Z then same_list a b
  else begin
    Works_plain.village_says_def l p a o; Works_plain.village_says_def l p b o;
    one_quotient a b o (or_else (number_at l (p + 3Z)) (Works_plain.why_works l p)) (number_at l (p + 2Z) + 10_000Z * Works_plain.points (Works_plain.level_of_works l p)) 2Z;
    one_class (Works_plain.why_water l p) (Works_plain.water_class l p) a b (o + 2Z); one_class (Works_plain.why_works l p) (Works_plain.level_of_works l p) a b (o + 5Z); one_figure a b (o + 8Z) (Works_plain.why_works l p) (Works_plain.works_sum l p); one_more a b (o + 10Z) (Works_plain.works_known l p);
    villages_one l (behind_line l p (Works_plain.wide_line l) 1Z) (m - 1Z) a b (o + 11Z) end
[@@decreases if m < 0Z then 0Z else m]

(* {1 Section 6} *)

let rec (no_further @ total) (far : bool) (l : t option list) (i : t) (stop : t) (d : {d : t | Reach_plain.some_at l i stop d}) (e : {e : t | not (Reach_plain.some_past far l i stop e)}) : {u : unit | if far then d <= e else e <= d} =
  Reach_plain.some_at_def l i stop d; Reach_plain.some_past_def far l i stop e; if i < stop && not (number_at l (i + 1Z) = 0Z && number_at l i = d) then no_further far l (i + 2Z) stop d e else ()
[@@decreases if i < stop then stop - i else 0Z]
let rec (groups_one @ total) (l : t option list) (p : t) (n : {n : t | 1Z <= n && n <= 11Z}) (a : t list) (b : t list) (o : {o : t | 0Z <= o && same_from a b 0Z o && Reach_plain.groups_say l p n a o && Reach_plain.groups_say l p n b o}) :
    {u : unit | same_from a b 0Z (o + 22Z - 2Z * n)} =
  Reach_plain.groups_say_def l p n a o; Reach_plain.groups_say_def l p n b o;
  if n <= 10Z then begin
    Reach_plain.group_says_def l p n a o; Reach_plain.group_says_def l p n b o; let i = Reach_plain.from_class p n in let stop = Reach_plain.to_class p n in let far = Reach_plain.is_far n in
    (if Reach_plain.why_group l p n = 0Z then begin no_further far l i stop (out a o) (out b o); no_further far l i stop (out b o) (out a o) end else ());
    one_more a b o (out a o); one_more a b (o + 1Z) (Reach_plain.why_group l p n); groups_one l p (n + 1Z) a b (o + 2Z) end
  else ()
[@@decreases 11Z - n]
let rec (numbers_one @ total) (l : t option list) (p : t) (n : {n : t | 1Z <= n && n <= 11Z}) (a : t list) (b : t list) (o : {o : t | 0Z <= o && same_from a b 0Z o && Reach_plain.numbers_known l p n a o && Reach_plain.numbers_known l p n b o}) :
    {u : unit | same_from a b 0Z (o + 11Z - n)} =
  Reach_plain.numbers_known_def l p n a o; Reach_plain.numbers_known_def l p n b o; if n <= 10Z then begin one_more a b o (Reach_plain.known_of l p n); numbers_one l p (n + 1Z) a b (o + 1Z) end else ()
[@@decreases 11Z - n]
let rec (same_at @ total) (a : t list) (b : t list) (i : t) (stop : {s : t | same_from a b i s}) (j : {j : t | i <= j && j < stop}) : {u : unit | out a j = out b j} = same_from_def a b i stop; if i < j then same_at a b (i + 1Z) stop j else ()
[@@decreases if i < j then j - i else 0Z]
let rec (services_one @ total) (l : t option list) (p : t) (m : t) (a : t list) (b : t list)
    (o : {o : t | 0Z <= o && same_from a b 0Z o && Reach_plain.services_say l p m a o && Reach_plain.services_say l p m b o}) : {u : unit | a === b} =
  Reach_plain.services_say_def l p m a o; Reach_plain.services_say_def l p m b o;
  if m <= 0Z then same_list a b
  else begin
    Reach_plain.service_says_def l p a o; Reach_plain.service_says_def l p b o; groups_one l p 1Z a b o; same_at a b 0Z (o + 20Z) o; same_at a b 0Z (o + 20Z) (o + 2Z);
    one_class (or_else (Reach_plain.why_group l p 1Z) (Reach_plain.why_group l p 2Z)) (Reach_plain.near_or_far (out a o - number_at l 4Z) (out a (o + 2Z) - number_at l 5Z)) a b (o + 20Z); numbers_one l p 1Z a b (o + 23Z);
    services_one l (behind_line l p 0Z 1Z) (m - 1Z) a b (o + 33Z) end
[@@decreases if m < 0Z then 0Z else m]

(* {1 Section 7} *)

let rec (homes_one @ total) (l : t option list) (n : t) (last : t) (a : t list) (b : t list) (o : {o : t | 0Z <= o && same_from a b 0Z o && Homes_plain.homes_say l n last a o && Homes_plain.homes_say l n last b o}) : {u : unit | a === b} =
  Homes_plain.homes_say_def l n last a o; Homes_plain.homes_say_def l n last b o;
  if last < n then same_list a b
  else begin
    Homes_plain.home_says_def l n a o; Homes_plain.home_says_def l n b o; let m = number_at l 7Z in let c = Homes_plain.cells_at l in
    one_more a b o (first_of_group l n 8Z m 1Z); one_more a b (o + 1Z) (Homes_plain.brought_in l n 1Z 8Z c m); one_figure a b (o + 2Z) (why_gaps (number_at l 2Z) (Homes_plain.brought_in l n 1Z 8Z c m) (Homes_plain.brought_in l n 2Z 8Z c m) (Homes_plain.first_unknown l n 8Z c m)) (Homes_plain.brought_in l n 3Z 8Z c m); one_more a b (o + 4Z) (Homes_plain.brought_in l n 2Z 8Z c m);
    homes_one l (n + 1Z) last a b (o + 5Z) end
[@@decreases if n <= last then last - n + 1Z else 0Z]

(* {1 Section 8} *)

let rec (marks_one @ total) (l : t option list) (w : t) (a : t list) (b : t list) (o : {o : t | 0Z <= o && same_from a b 0Z o && Marked_plain.marks_given l w a o && Marked_plain.marks_given l w b o}) :
    {u : unit | same_from a b 0Z (if w <= number_at l 8Z then o + 2Z * (number_at l 8Z - w + 1Z) else o)} =
  Marked_plain.marks_given_def l w a o; Marked_plain.marks_given_def l w b o;
  if w <= number_at l 8Z then begin one_figure a b o (Marked_plain.why_marked l w) (yes (Marked_plain.is_marked l w)); marks_one l (w + 1Z) a b (o + 2Z) end else ()
[@@decreases if w <= number_at l 8Z then number_at l 8Z - w + 1Z else 0Z]
let rec (each_one @ total) (l : t option list) (i : t) (stop : t) (a : t list) (b : t list) (o : {o : t | 0Z <= o && same_from a b 0Z o && Marked_plain.each_village l i stop a o && Marked_plain.each_village l i stop b o}) : {u : unit | a === b} =
  Marked_plain.each_village_def l i stop a o; Marked_plain.each_village_def l i stop b o;
  if stop <= i then same_list a b
  else begin
    let x = number_at l i in one_more a b o (Marked_plain.village_mark l x); one_more a b (o + 1Z) (Marked_plain.why_village l x); one_more a b (o + 2Z) (Marked_plain.spoken l x 2Z 1Z); one_more a b (o + 3Z) (Marked_plain.spoken l x 1Z 1Z);
    each_one l (i + 1Z) stop a b (o + 4Z) end
[@@decreases if i < stop then stop - i else 0Z]
let (marked_one @ total) (l : {l : t option list | 1Z <= number_at l 8Z}) (a : t list) (b : {b : t list | same_from a b 0Z 1Z && Marked_plain.marked_says l a && Marked_plain.marked_says l b}) : {u : unit | a === b} =
  Marked_plain.marked_says_def l a; Marked_plain.marked_says_def l b; marks_one l 1Z a b 1Z; let stop = 12Z + number_at l 11Z in let o = 1Z + 2Z * number_at l 8Z in
  one_more a b o (Marked_plain.with_mark l 1Z 12Z stop); one_more a b (o + 1Z) (Marked_plain.with_mark l 0Z 12Z stop); one_more a b (o + 2Z) (Marked_plain.with_mark l (gone ()) 12Z stop); one_more a b (o + 3Z) (Marked_plain.unlisted l 1Z); each_one l 12Z stop a b (o + 4Z)

(* {1 The four cases of a line} *)

let (alone_one @ total) (why : t) (a : {a : t list | alone a why}) (b : {b : t list | alone b why}) : {u : unit | a === b} = alone_def a why; alone_def b why; same_from_def a b 0Z 0Z; one_more a b 0Z why; same_list a b
let (settled_one @ total) (question : bool) (argument : bool) (length : bool) (range : bool) (a : t list) (b : t list) (in_a : bool)
    (in_b : {in_b : bool | settled question argument length range in_a a && settled question argument length range in_b b})
    (numbers : {u : unit | not argument && in_a && in_b && same_from a b 0Z 1Z} -> {u : unit | a === b}) : {u : unit | a === b} =
  settled_def question argument length range in_a a; settled_def question argument length range in_b b;
  if not question then alone_one 2Z a b else if argument then alone_one 11Z a b else if length then alone_one 12Z a b else if range then alone_one 13Z a b
  else begin same_from_def a b 0Z 0Z; one_more a b 0Z 0Z; numbers () end
let (one_right @ total) (l : t option list) (a : {a : t list | Chain_plain.right l a}) (b : {b : t list | Chain_plain.right l b}) : {u : unit | a === b} =
  Chain_plain.right_def l a; Chain_plain.right_def l b;
  if odd_at l 0Z || odd_at l 1Z then alone_one 2Z a b
  else begin
    let i = number_at l 0Z in let k = number_at l 1Z in Chain_plain.right_in_def i k l a; Chain_plain.right_in_def i k l b;
    if i = 5Z && k = 324Z then begin settled_one (Works_plain.works_question l) (Works_plain.works_argument l) (Works_plain.works_size l) (Works_plain.works_range l) a b (Works_plain.works_says l a) (Works_plain.works_says l b) (fun _ -> Works_plain.works_says_def l a; Works_plain.works_says_def l b; villages_one l 13Z (number_at l 12Z) a b 1Z) end
    else if i = 6Z && k = 322Z then begin settled_one (Reach_plain.reach_question l) (Reach_plain.reach_argument l) (Reach_plain.reach_size l) (Reach_plain.reach_range l) a b (Reach_plain.reach_says l a) (Reach_plain.reach_says l b) (fun _ -> Reach_plain.reach_says_def l a; Reach_plain.reach_says_def l b; services_one l 8Z (number_at l 7Z) a b 1Z) end
    else if i = 7Z && k = 326Z then begin settled_one (Homes_plain.homes_question l) (Homes_plain.homes_argument l) (Homes_plain.homes_size l) (Homes_plain.homes_range l) a b (Homes_plain.homes_says l a) (Homes_plain.homes_says l b) (fun _ -> Homes_plain.homes_says_def l a; Homes_plain.homes_says_def l b; homes_one l 1Z (all_groups l 8Z (number_at l 7Z)) a b 1Z) end
    else if i = 8Z && k = 319Z then begin settled_one (Marked_plain.marked_question l) (Marked_plain.marked_argument l) (Marked_plain.marked_size l) (Marked_plain.marked_range l) a b (Marked_plain.marked_says l a) (Marked_plain.marked_says l b) (fun _ -> Marked_plain.marked_argument_def l; marked_one l a b) end
    else alone_one 2Z a b end
