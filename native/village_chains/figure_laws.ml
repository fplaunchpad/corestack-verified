(* What a reader takes for granted of the final figures, proved of every right answer by the places of its numbers. *)
open Bigint
open Plain
open Plain_texts
open Plain_answers
open Ask_plain
open Works_plain
open Reach_plain
open Homes_plain
open Marked_plain
open Chain_plain
open Figure_plain

(* {1 Fractions, and the case of an answer with figures} *)

let (more_of @ total) (q : {q : t | 0Z <= q}) (a : t) (b : {b : t | a <= b}) : {u : unit | a * q <= b * q && q * a <= q * b} = ()
(* A fraction between two whole numbers is given as a number between them. *)
let (nearest_lies @ total) (top : t) (under : {q : t | 0Z < q}) (v : {v : t | is_nearest top under v}) (low : {x : t | x * under <= top}) (high : {x : t | top <= x * under}) : {u : unit | low <= v && v <= high} =
  is_nearest_def top under v; if v < low then more_of under v (low - 1Z) else if high < v then more_of under (high + 1Z) v else ()
let (settled_so @ total) (question : bool) (argument : bool) (length : bool) (range : bool) (says : bool) (a : {a : t list | out a 0Z = 0Z && settled question argument length range says a}) : {u : unit | question && not argument && not length && not range && says} =
  settled_def question argument length range says a; alone_def a 2Z; alone_def a 11Z; alone_def a 12Z; alone_def a 13Z
(* [a] is a right answer with figures to a question of the section. *)
let[@def transparent] is_told (l : t option list) (a : t list) (section : t) : bool = number_at l 0Z = section && right l a && out a 0Z = 0Z
let (told_in @ total) (l : t option list) (section : t) (a : {a : t list | is_told l a section}) : {u : unit | right_in section (number_at l 1Z) l a && not (alone a 2Z)} = right_def l a; alone_def a 2Z

(* {1 Section 5}  [i] counts the villages from 0 on. *)

let (named_lies @ total) (l : t option list) (p : t) : {u : unit | let c = named_class l p in -1Z <= c && c <= 3Z} = named_class_def l p
let (class_lies @ total) (a : t list) (o : t) (r : t) (c : {c : t | class_says r c a o && (r <> 0Z || (1Z <= c && c <= 3Z))}) : {u : unit | lies a o 1Z 3Z} = class_says_def r c a o; is_figure_def a o r c; lies_def a o 1Z 3Z
let rec (known_least @ total) (l : t option list) (i : t) (stop : t) (absent : t) (n : {n : t | 0Z <= n && stop - i <= 2Z * n}) : {u : unit | 0Z <= known_cells l i stop absent && known_cells l i stop absent <= n} =
  known_cells_def l i stop absent; if stop <= i then () else known_least l (i + 2Z) stop absent (n - 1Z)
[@@decreases if i < stop then stop - i else 0Z]
let[@def] village_lies (l : t option list) (a : t list) (o : t) : bool @ ghost = ghost_ (lies a o 165_000Z 1_000_000Z && lies a (o + 2Z) 1Z 3Z && lies a (o + 5Z) 1Z 3Z && is_within a (o + 10Z) 0Z (number_at l 10Z))
let (village_fits @ total) (l : {l : t option list | 1Z <= number_at l 10Z}) (p : {p : t | not (some_wrong_cell l p (p + wide_line l) 0Z 1_000_000Z)}) (a : t list) (o : {o : t | village_says l p a o}) : {u : unit | village_lies l a o} =
  village_says_def l p a o; village_lies_def l a o; wide_line_def l; let high = 1_000_000Z in let stop = p + wide_line l in some_wrong_cell_def l p stop 0Z high; some_wrong_cell_def l (p + 2Z) stop 0Z high; is_wrong_cell_def l (p + 2Z) 0Z high;
  let r = or_else (number_at l (p + 3Z)) (why_works l p) in or_else_def (number_at l (p + 3Z)) (why_works l p); let c = level_of_works l p in level_of_works_def l p; level_def (number_at l 7Z) (number_at l 8Z) (number_at l 9Z) (works_sum l p); points_def c;
  let top = number_at l (p + 2Z) + 10_000Z * points c in is_quotient_def a o r top 2Z; (if r = 0Z then nearest_lies top 2Z (out a o) 165_000Z high else ()); lies_def a o 165_000Z high;
  name_of_def l p; named_lies l stop; why_water_def l p; water_class_def l p; level_def (number_at l 4Z) (number_at l 5Z) (number_at l 6Z) (number_at l p); class_lies a (o + 2Z) (why_water l p) (water_class l p); class_lies a (o + 5Z) (why_works l p) c;
  works_known_def l p; known_least l (p + 4Z) stop (number_at l 3Z) (number_at l 10Z); is_within_def a (o + 10Z) 0Z (number_at l 10Z)
let rec (villages_fit @ total) (l : {l : t option list | 1Z <= number_at l 10Z}) (p : t) (m : {m : t | not (some_wrong_village l p m)}) (a : t list) (o : {o : t | all_villages_say l p m a o}) (i : {i : t | 0Z <= i && i < m}) : {u : unit | village_lies l a (o + 11Z * i)} =
  some_wrong_village_def l p m; all_villages_say_def l p m a o; village_fits l p a o; if i = 0Z then () else villages_fit l (behind_line l p (wide_line l) 1Z) (m - 1Z) a (o + 11Z) (i - 1Z)
[@@decreases i]
let (village_figures @ total) (l : t option list) (a : {a : t list | is_told l a 5Z}) (i : {i : t | 0Z <= i && i < number_at l 12Z}) :
    {u : unit | let o = 1Z + 11Z * i in lies a o 165_000Z 1_000_000Z && lies a (o + 2Z) 1Z 3Z && lies a (o + 5Z) 1Z 3Z && is_within a (o + 10Z) 0Z (number_at l 10Z)} =
  told_in l 5Z a; right_in_def 5Z (number_at l 1Z) l a; settled_so (works_question l) (works_argument l) (works_size l) (works_range l) (works_says l a) a; works_size_def l; works_range_def l; works_says_def l a;
  villages_fit l 13Z (number_at l 12Z) a 1Z i; village_lies_def l a (1Z + 11Z * i)

(* {1 Section 6} *)

let rec (known_fit @ total) (l : t option list) (p : t) (n : {n : t | 1Z <= n}) (a : t list) (o : {o : t | numbers_known l p n a o}) (k : {k : t | n <= k && k <= 10Z}) : {u : unit | is_within a (o + k - n) 0Z (classes k)} =
  numbers_known_def l p n a o;
  if k = n then begin known_of_def l p n; to_class_def p n; classes_def n; known_least l (from_class p n) (to_class p n) 0Z (classes n); is_within_def a o 0Z (classes n) end else known_fit l p (n + 1Z) a (o + 1Z) k
[@@decreases k - n]
let rec (services_fit @ total) (l : t option list) (p : t) (m : t) (a : t list) (o : {o : t | services_say l p m a o}) (i : {i : t | 0Z <= i && i < m}) (k : {k : t | 1Z <= k && k <= 10Z}) : {u : unit | lies a (o + 33Z * i + 20Z) 1Z 3Z && is_within a (o + 33Z * i + 22Z + k) 0Z (classes k)} =
  services_say_def l p m a o; service_says_def l p a o; let e = out a o - number_at l 4Z in let h = out a (o + 2Z) - number_at l 5Z in near_or_far_def e h; class_lies a (o + 20Z) (or_else (why_group l p 1Z) (why_group l p 2Z)) (near_or_far e h); known_fit l p 1Z a (o + 23Z) k;
  if i = 0Z then () else services_fit l (behind_line l p 0Z 1Z) (m - 1Z) a (o + 33Z) (i - 1Z) k
[@@decreases i]
let (service_figures @ total) (l : t option list) (a : {a : t list | is_told l a 6Z}) (i : {i : t | 0Z <= i && i < number_at l 7Z}) (k : {k : t | 1Z <= k && k <= 10Z}) : {u : unit | lies a (21Z + 33Z * i) 1Z 3Z && is_within a (23Z + 33Z * i + k) 0Z (classes k)} =
  told_in l 6Z a; right_in_def 6Z (number_at l 1Z) l a; settled_so (reach_question l) (reach_argument l) (reach_size l) (reach_range l) (reach_says l a) a; reach_says_def l a; services_fit l 8Z (number_at l 7Z) a 1Z i k

(* {1 Section 7} *)

let rec (homes_fit @ total) (l : t option list) (n : t) (q : t) (i : t) (m : {m : t | not (some_wrong_cell l i (i + 2Z * m) 0Z 10_000_000Z)}) :
    {u : unit | let k = brought_in l n 2Z q i m in let sum = brought_in l n 3Z q i m in 0Z <= k && k <= brought_in l n 1Z q i m && 0Z <= sum && sum <= 10_000_000Z * k} =
  brought_in_def l n 1Z q i m; brought_in_def l n 2Z q i m; brought_in_def l n 3Z q i m; brings_in_def l n 1Z q i; brings_in_def l n 2Z q i; brings_in_def l n 3Z q i; worth_def l i; some_wrong_cell_def l i (i + 2Z * m) 0Z 10_000_000Z; is_wrong_cell_def l i 0Z 10_000_000Z;
  if m <= 0Z then () else homes_fit l n (behind_line l q 0Z 2Z) (i + 2Z) (m - 1Z)
[@@decreases if m < 0Z then 0Z else m]
let rec (groups_fit @ total) (l : {l : t option list | not (homes_range l)}) (n : t) (last : t) (a : t list) (o : {o : t | homes_say l n last a o}) (g : {g : t | n <= g && g <= last}) :
    {u : unit | let o = o + 5Z * (g - n) in is_within a (o + 4Z) 0Z (out a (o + 1Z)) && lies a (o + 2Z) 0Z (10_000_000Z * out a (o + 4Z))} =
  homes_say_def l n last a o; homes_range_def l;
  if g = n then begin home_says_def l n a o; let c = cells_at l in let m = number_at l 7Z in homes_fit l n 8Z c m; is_figure_def a (o + 2Z) (why_gaps (number_at l 2Z) (brought_in l n 1Z 8Z c m) (brought_in l n 2Z 8Z c m) (first_unknown l n 8Z c m)) (brought_in l n 3Z 8Z c m);
    is_within_def a (o + 4Z) 0Z (out a (o + 1Z)); lies_def a (o + 2Z) 0Z (10_000_000Z * out a (o + 4Z)) end
  else groups_fit l (n + 1Z) last a (o + 5Z) g
[@@decreases if n <= g then g - n else 0Z]
let (group_figures @ total) (l : t option list) (a : {a : t list | is_told l a 7Z}) (g : {g : t | 1Z <= g && g <= all_groups l 8Z (number_at l 7Z)}) : {u : unit | is_within a (5Z * g) 0Z (out a (5Z * g - 3Z)) && lies a (5Z * g - 2Z) 0Z (10_000_000Z * out a (5Z * g))} =
  told_in l 7Z a; right_in_def 7Z (number_at l 1Z) l a; settled_so (homes_question l) (homes_argument l) (homes_size l) (homes_range l) (homes_says l a) a; homes_says_def l a; groups_fit l 1Z (all_groups l 8Z (number_at l 7Z)) a 1Z g

(* {1 Section 8} *)

let rec (marks_fit @ total) (l : t option list) (w : t) (a : t list) (o : {o : t | marks_given l w a o}) (v : {v : t | w <= v && v <= number_at l 8Z}) : {u : unit | lies a (o + 2Z * (v - w)) 0Z 1Z} =
  marks_given_def l w a o; if v = w then begin is_figure_def a o (why_marked l w) (yes (is_marked l w)); lies_def a o 0Z 1Z end else marks_fit l (w + 1Z) a (o + 2Z) v
[@@decreases v - w]
let rec (all_counted @ total) (l : t option list) (i : t) (stop : t) : {u : unit | with_mark l 1Z i stop + with_mark l 0Z i stop + with_mark l (gone ()) i stop = (if stop <= i then 0Z else stop - i)} =
  with_mark_def l 1Z i stop; with_mark_def l 0Z i stop; with_mark_def l (gone ()) i stop; village_mark_def l (number_at l i); if stop <= i then () else all_counted l (i + 1Z) stop
[@@decreases if i < stop then stop - i else 0Z]
let rec (spoken_less @ total) (l : t option list) (x : t) (w : t) : {u : unit | 0Z <= spoken l x 2Z w && spoken l x 2Z w <= spoken l x 1Z w} =
  spoken_def l x 1Z w; spoken_def l x 2Z w; speaks_def l x 1Z w; speaks_def l x 2Z w; if number_at l 8Z < w then () else spoken_less l x (w + 1Z)
[@@decreases if w <= number_at l 8Z then number_at l 8Z - w + 1Z else 0Z]
let rec (each_fits @ total) (l : t option list) (i : t) (stop : t) (a : t list) (o : {o : t | each_village l i stop a o}) (j : {j : t | i <= j && j < stop}) : {u : unit | let o = o + 4Z * (j - i) in lies a o 0Z 1Z && is_within a (o + 2Z) 0Z (out a (o + 3Z))} =
  each_village_def l i stop a o; let x = number_at l i in village_mark_def l x; spoken_less l x 1Z; lies_def a o 0Z 1Z; is_within_def a (o + 2Z) 0Z (out a (o + 3Z)); if j = i then () else each_fits l (i + 1Z) stop a (o + 4Z) j
[@@decreases j - i]
let (marked_told @ total) (l : t option list) (a : {a : t list | is_told l a 8Z}) : {u : unit | marked_says l a && marked_question l} =
  told_in l 8Z a; right_in_def 8Z (number_at l 1Z) l a; settled_so (marked_question l) (marked_argument l) (marked_size l) (marked_range l) (marked_says l a) a
(* The marks of the watersheds, and the figures of the villages. *)
let (mark_figure @ total) (l : t option list) (a : {a : t list | is_told l a 8Z}) (w : {w : t | 1Z <= w && w <= number_at l 8Z}) : {u : unit | lies a (2Z * w - 1Z) 0Z 1Z} = marked_told l a; marked_says_def l a; marks_fit l 1Z a 1Z w
let (asked_figure @ total) (l : t option list) (a : {a : t list | is_told l a 8Z}) (i : {i : t | 0Z <= i && i < number_at l 11Z}) : {u : unit | let o = 5Z + 2Z * number_at l 8Z + 4Z * i in lies a o 0Z 1Z && is_within a (o + 2Z) 0Z (out a (o + 3Z))} =
  marked_told l a; marked_says_def l a; each_fits l 12Z (12Z + number_at l 11Z) a (5Z + 2Z * number_at l 8Z) (12Z + i)
(* Each village that is asked for is counted once: with 1, with 0, or as missing. *)
let (some_asked @ total) (l : {l : t option list | marked_question l}) : {u : unit | 0Z <= number_at l 11Z} =
  marked_question_def l; let b = behind_table l 10Z 1Z 0Z in behind_table_def l 10Z 1Z 0Z; behind_table_def l b 1Z 1Z; let g = 1Z + 2Z * number_at l 9Z in behind_table_def l (behind_table l b 1Z 1Z) g 0Z; Place_laws.amount_up l
let (counts_together @ total) (l : t option list) (a : {a : t list | is_told l a 8Z}) : {u : unit | let o = 1Z + 2Z * number_at l 8Z in out a o + out a (o + 1Z) + out a (o + 2Z) = number_at l 11Z} =
  marked_told l a; marked_says_def l a; some_asked l; all_counted l 12Z (12Z + number_at l 11Z)

(* {1 Which figures are there} *)

let rec (all_known @ total) (l : t option list) (i : t) (absent : t) (n : {n : t | 0Z <= n}) : {u : unit | let stop = i + 2Z * n in let k = known_cells l i stop absent in 0Z <= k && k <= n && (first_lack l i stop absent <> 0Z || k = n)} =
  let stop = i + 2Z * n in known_cells_def l i stop absent; first_lack_def l i stop absent; if n = 0Z then () else all_known l (i + 2Z) absent (n - 1Z)
[@@decreases n]
let rec (village_there @ total) (l : {l : t option list | 1Z <= number_at l 10Z}) (p : t) (m : t) (a : t list) (o : {o : t | all_villages_say l p m a o}) (i : {i : t | 0Z <= i && i < m}) :
    {u : unit | let o = o + 11Z * i in there_by a (o + 8Z) (number_at l 2Z) (number_at l 10Z) (out a (o + 10Z)) && out a (o + 6Z) = out a (o + 9Z) && (out a (o + 1Z) <> 0Z || out a (o + 9Z) = 0Z)} =
  all_villages_say_def l p m a o;
  if i = 0Z then begin
    village_says_def l p a o; wide_line_def l; works_known_def l p; why_works_def l p; let n = number_at l 10Z in all_known l (p + 4Z) (number_at l 3Z) n; let r = why_works l p in there_by_def a (o + 8Z) (number_at l 2Z) n (out a (o + 10Z));
    is_figure_def a (o + 8Z) r (works_sum l p); class_says_def r (level_of_works l p) a (o + 5Z); is_figure_def a (o + 5Z) r (level_of_works l p); is_quotient_def a o (or_else (number_at l (p + 3Z)) r) (number_at l (p + 2Z) + 10_000Z * points (level_of_works l p)) 2Z; or_else_def (number_at l (p + 3Z)) r end
  else village_there l (behind_line l p (wide_line l) 1Z) (m - 1Z) a (o + 11Z) (i - 1Z)
[@@decreases i]
let (works_there_by @ total) (l : t option list) (a : {a : t list | is_told l a 5Z}) (i : {i : t | 0Z <= i && i < number_at l 12Z}) :
    {u : unit | let o = 1Z + 11Z * i in there_by a (o + 8Z) (number_at l 2Z) (number_at l 10Z) (out a (o + 10Z)) && out a (o + 6Z) = out a (o + 9Z) && (out a (o + 1Z) <> 0Z || out a (o + 9Z) = 0Z)} =
  told_in l 5Z a; right_in_def 5Z (number_at l 1Z) l a; settled_so (works_question l) (works_argument l) (works_size l) (works_range l) (works_says l a) a; works_size_def l; works_says_def l a; village_there l 13Z (number_at l 12Z) a 1Z i

let rec (known_at @ total) (l : t option list) (p : t) (n : {n : t | 1Z <= n}) (a : t list) (o : {o : t | numbers_known l p n a o}) (k : {k : t | n <= k && k <= 10Z}) : {u : unit | out a (o + k - n) = known_of l p k} =
  numbers_known_def l p n a o; if k = n then () else known_at l p (n + 1Z) a (o + 1Z) k
[@@decreases k - n]
let rec (group_at @ total) (l : t option list) (p : t) (n : {n : t | 1Z <= n}) (a : t list) (o : {o : t | groups_say l p n a o}) (k : {k : t | n <= k && k <= 10Z}) : {u : unit | out a (o + 2Z * (k - n) + 1Z) = why_group l p k} =
  groups_say_def l p n a o; if k = n then group_says_def l p n a o else group_at l p (n + 1Z) a (o + 2Z) k
[@@decreases k - n]
let rec (service_there @ total) (l : t option list) (p : t) (m : t) (a : t list) (o : {o : t | services_say l p m a o}) (i : {i : t | 0Z <= i && i < m}) (k : {k : t | 1Z <= k && k <= 10Z}) :
    {u : unit | let o = o + 33Z * i in there_by a (o + 2Z * k - 2Z) (number_at l (if is_far k then 2Z else 3Z)) (classes k) (out a (o + 22Z + k)) && out a (o + 21Z) = (if out a (o + 1Z) <> 0Z then out a (o + 1Z) else out a (o + 3Z))} =
  services_say_def l p m a o;
  if i = 0Z then begin
    service_says_def l p a o; group_at l p 1Z a o k; group_at l p 1Z a o 1Z; group_at l p 1Z a o 2Z; known_at l p 1Z a (o + 23Z) k; known_of_def l p k; why_group_def l p k; to_class_def p k; classes_def k; all_known l (from_class p k) 0Z (classes k);
    there_by_def a (o + 2Z * k - 2Z) (number_at l (if is_far k then 2Z else 3Z)) (classes k) (out a (o + 22Z + k)); let r = or_else (why_group l p 1Z) (why_group l p 2Z) in or_else_def (why_group l p 1Z) (why_group l p 2Z);
    let c = near_or_far (out a o - number_at l 4Z) (out a (o + 2Z) - number_at l 5Z) in class_says_def r c a (o + 20Z); is_figure_def a (o + 20Z) r c end
  else service_there l (behind_line l p 0Z 1Z) (m - 1Z) a (o + 33Z) (i - 1Z) k
[@@decreases i]
let (distance_there_by @ total) (l : t option list) (a : {a : t list | is_told l a 6Z}) (i : {i : t | 0Z <= i && i < number_at l 7Z}) (k : {k : t | 1Z <= k && k <= 10Z}) :
    {u : unit | let o = 1Z + 33Z * i in there_by a (o + 2Z * k - 2Z) (number_at l (if is_far k then 2Z else 3Z)) (classes k) (out a (o + 22Z + k)) && out a (o + 21Z) = (if out a (o + 1Z) <> 0Z then out a (o + 1Z) else out a (o + 3Z))} =
  told_in l 6Z a; right_in_def 6Z (number_at l 1Z) l a; settled_so (reach_question l) (reach_argument l) (reach_size l) (reach_range l) (reach_says l a) a; reach_says_def l a; service_there l 8Z (number_at l 7Z) a 1Z i k

let rec (homes_known @ total) (l : t option list) (n : t) (q : t) (i : t) (m : t) :
    {u : unit | let k = brought_in l n 2Z q i m in let all = brought_in l n 1Z q i m in 0Z <= k && k <= all && (first_unknown l n q i m <> 0Z || k = all)} =
  brought_in_def l n 1Z q i m; brought_in_def l n 2Z q i m; brings_in_def l n 1Z q i; brings_in_def l n 2Z q i; first_unknown_def l n q i m; if m <= 0Z then () else homes_known l n (behind_line l q 0Z 2Z) (i + 2Z) (m - 1Z)
[@@decreases if m < 0Z then 0Z else m]
let rec (group_there @ total) (l : t option list) (n : t) (last : t) (a : t list) (o : {o : t | homes_say l n last a o}) (g : {g : t | n <= g && g <= last}) : {u : unit | let o = o + 5Z * (g - n) in there_by a (o + 2Z) (number_at l 2Z) (out a (o + 1Z)) (out a (o + 4Z))} =
  homes_say_def l n last a o;
  if g = n then begin home_says_def l n a o; let c = cells_at l in let m = number_at l 7Z in homes_known l n 8Z c m; is_figure_def a (o + 2Z) (why_gaps (number_at l 2Z) (brought_in l n 1Z 8Z c m) (brought_in l n 2Z 8Z c m) (first_unknown l n 8Z c m)) (brought_in l n 3Z 8Z c m);
    there_by_def a (o + 2Z) (number_at l 2Z) (out a (o + 1Z)) (out a (o + 4Z)) end
  else group_there l (n + 1Z) last a (o + 5Z) g
[@@decreases if n <= g then g - n else 0Z]
let (homes_there_by @ total) (l : t option list) (a : {a : t list | is_told l a 7Z}) (g : {g : t | 1Z <= g && g <= all_groups l 8Z (number_at l 7Z)}) : {u : unit | there_by a (5Z * g - 2Z) (number_at l 2Z) (out a (5Z * g - 3Z)) (out a (5Z * g))} =
  told_in l 7Z a; right_in_def 7Z (number_at l 1Z) l a; settled_so (homes_question l) (homes_argument l) (homes_size l) (homes_range l) (homes_says l a) a; homes_says_def l a; group_there l 1Z (all_groups l 8Z (number_at l 7Z)) a 1Z g

let rec (marks_known @ total) (l : t option list) (x : t) (w : t) : {u : unit | first_open l x w <> 0Z || spoken l x 2Z w = spoken l x 1Z w} =
  spoken_def l x 1Z w; spoken_def l x 2Z w; speaks_def l x 1Z w; speaks_def l x 2Z w; first_open_def l x w; if number_at l 8Z < w then () else marks_known l x (w + 1Z)
[@@decreases if w <= number_at l 8Z then number_at l 8Z - w + 1Z else 0Z]
let rec (asked_there @ total) (l : t option list) (i : t) (stop : t) (a : t list) (o : {o : t | each_village l i stop a o}) (j : {j : t | i <= j && j < stop}) : {u : unit | let o = o + 4Z * (j - i) in there_by a o (number_at l 5Z) (out a (o + 3Z)) (out a (o + 2Z))} =
  each_village_def l i stop a o; let x = number_at l i in if j = i then begin spoken_less l x 1Z; marks_known l x 1Z; why_village_def l x; there_by_def a o (number_at l 5Z) (out a (o + 3Z)) (out a (o + 2Z)) end else asked_there l (i + 1Z) stop a (o + 4Z) j
[@@decreases j - i]
let (asked_there_by @ total) (l : t option list) (a : {a : t list | is_told l a 8Z}) (i : {i : t | 0Z <= i && i < number_at l 11Z}) : {u : unit | let o = 5Z + 2Z * number_at l 8Z + 4Z * i in there_by a o (number_at l 5Z) (out a (o + 3Z)) (out a (o + 2Z))} =
  marked_told l a; marked_says_def l a; asked_there l 12Z (12Z + number_at l 11Z) a (5Z + 2Z * number_at l 8Z) (12Z + i)

(* {1 A mark of a watershed} *)

let rec (mark_at @ total) (l : t option list) (w : t) (a : t list) (o : {o : t | marks_given l w a o}) (v : {v : t | w <= v && v <= number_at l 8Z}) : {u : unit | is_figure a (o + 2Z * (v - w)) (why_marked l v) (yes (is_marked l v))} =
  marks_given_def l w a o; if v = w then () else mark_at l (w + 1Z) a (o + 2Z) v
[@@decreases v - w]
let (mark_told @ total) (l : t option list) (a : {a : t list | is_told l a 8Z}) (w : {w : t | 1Z <= w && w <= number_at l 8Z}) : {u : unit | is_figure a (2Z * w - 1Z) (why_marked l w) (yes (is_marked l w))} =
  marked_told l a; marked_says_def l a; mark_at l 1Z a 1Z w
let rec (works_lacking @ total) (l : t option list) (w : t) (j : t) (n : {n : t | j <= n}) : {u : unit | let k = works_there l w j n in 0Z <= k && k <= n - j && (first_lacking l w j n <> 0Z || k = n - j)} =
  works_there_def l w j n; first_lacking_def l w j n; if n <= j then () else works_lacking l w (j + 1Z) n
[@@decreases n - j]
(* By works the mark is there by how many of the F numbers are known. *)
let (mark_there_by @ total) (l : t option list) (a : {a : t list | is_told l a 8Z && number_at l 2Z = 1Z}) (w : {w : t | 1Z <= w && w <= number_at l 8Z}) : {u : unit | there_by a (2Z * w - 1Z) (number_at l 5Z) (number_at l 9Z) (works_there l w 0Z (number_at l 9Z))} =
  mark_told l a w; let n = number_at l 9Z in marked_told l a; marked_question_def l; works_lacking l w 0Z n; why_marked_def l w; why_by_works_def l w; is_figure_def a (2Z * w - 1Z) (why_marked l w) (yes (is_marked l w)); there_by_def a (2Z * w - 1Z) (number_at l 5Z) n (works_there l w 0Z n)
(* The entry at place [i] of the known list of watershed [w] is a village whose amount is known and passes. *)
let[@def transparent] passes_at (l : t option list) (w : t) (i : t) : bool =
  let v = lists_of l w in let q = home v + v.g in let d = data_of l (number_at l i) in why_list v = 0Z && q < i && i < behind_bag l q && 1Z <= number_at l i && why_datum d 0Z = 0Z && passes l (seen d 1Z)
let rec (found_passing @ total) (l : t option list) (i : t) (stop : t) (j : {j : t | i <= j && j < stop && (let d = data_of l (number_at l j) in 1Z <= number_at l j && why_datum d 0Z = 0Z && passes l (seen d 1Z))}) : {u : unit | some_passes l i stop} =
  some_passes_def l i stop; if i = j then () else found_passing l (i + 1Z) stop j
[@@decreases j - i]
let (one_is_enough @ total) (l : t option list) (a : {a : t list | is_told l a 8Z && number_at l 2Z = 0Z}) (w : {w : t | 1Z <= w && w <= number_at l 8Z}) (i : {i : t | passes_at l w i}) : {u : unit | out a (2Z * w - 1Z) = 1Z && out a (2Z * w) = 0Z} =
  mark_told l a w; let v = lists_of l w in let q = home v + v.g in found_passing l (q + 1Z) (behind_bag l q) i; list_passes_def l w; why_by_villages_def l w; why_marked_def l w; is_marked_def l w; or_else_def (why_list v) 0Z; is_figure_def a (2Z * w - 1Z) (why_marked l w) (yes (is_marked l w))

(* {1 In plain comparisons and sums}  The laws of this part say what a figure is by the words of figure_plain.ml alone. *)

let rec (sum_same @ total) (l : t option list) (i : t) (n : {n : t | 0Z <= n}) : {u : unit | worth_cells l i (i + 2Z * n) = cells_sum l i n} =
  worth_cells_def l i (i + 2Z * n); cells_sum_def l i n; worth_def l i; if n = 0Z then () else sum_same l (i + 2Z) (n - 1Z)
[@@decreases n]
let rec (first_same @ total) (l : t option list) (i : t) (n : {n : t | 0Z <= n}) (absent : t) (j : {j : t | 0Z <= j && j < n && none_open l i j absent && is_open l (i + 2Z * j) absent}) : {u : unit | first_lack l i (i + 2Z * n) absent = number_at l (i + 2Z * j + 1Z)} =
  first_lack_def l i (i + 2Z * n) absent; none_open_def l i j absent; is_open_def l i absent; lack_def l i absent; if j = 0Z then () else first_same l (i + 2Z) (n - 1Z) absent (j - 1Z)
[@@decreases n]
let rec (known_short @ total) (l : t option list) (i : t) (n : {n : t | 0Z <= n}) (absent : t) (j : {j : t | 0Z <= j && j < n && is_open l (i + 2Z * j) absent}) : {u : unit | known_cells l i (i + 2Z * n) absent < n} =
  known_cells_def l i (i + 2Z * n) absent; is_open_def l i absent; lack_def l i absent; known_least l (i + 2Z) (i + 2Z * n) absent (n - 1Z); if j = 0Z then () else known_short l (i + 2Z) (n - 1Z) absent (j - 1Z)
[@@decreases n]
let rec (village_at @ total) (l : t option list) (m : t) (a : t list) (i : {i : t | 0Z <= i && all_villages_say l (line_at l 13Z (wide_line l) 1Z i) (m - i) a (1Z + 11Z * i)}) (j : {j : t | i <= j && j < m}) : {u : unit | village_says l (line_at l 13Z (wide_line l) 1Z j) a (1Z + 11Z * j)} =
  let g = wide_line l in all_villages_say_def l (line_at l 13Z g 1Z i) (m - i) a (1Z + 11Z * i); line_at_def l 13Z g 1Z (i + 1Z); if i = j then () else village_at l m a (i + 1Z) j
[@@decreases j - i]
let (village_here @ total) (l : t option list) (a : {a : t list | is_told l a 5Z}) (i : {i : t | 0Z <= i && i < number_at l 12Z}) : {u : unit | 1Z <= number_at l 10Z && village_says l (line_at l 13Z (4Z + 2Z * number_at l 10Z) 1Z i) a (1Z + 11Z * i)} =
  told_in l 5Z a; right_in_def 5Z (number_at l 1Z) l a; settled_so (works_question l) (works_argument l) (works_size l) (works_range l) (works_says l a) a; works_size_def l; works_says_def l a; wide_line_def l; line_at_def l 13Z (wide_line l) 1Z 0Z; village_at l (number_at l 12Z) a 0Z i
(* The score is there exactly when the index of organic farming and the works are; twice the score is their sum, the points of the works as 10,000 each, or 1 more. *)
let (score_there @ total) (l : t option list) (a : {a : t list | is_told l a 5Z}) (i : {i : t | 0Z <= i && i < number_at l 12Z}) :
    {u : unit | let p = line_at l 13Z (4Z + 2Z * number_at l 10Z) 1Z i in let o = 1Z + 11Z * i in (out a (o + 1Z) = 0Z) === (number_at l (p + 3Z) = 0Z && out a (o + 9Z) = 0Z)
      && (out a (o + 1Z) <> 0Z || (let both = number_at l (p + 2Z) + 10_000Z * out a (o + 7Z) in both <= 2Z * out a o && 2Z * out a o <= both + 1Z))} =
  village_here l a i; let p = line_at l 13Z (4Z + 2Z * number_at l 10Z) 1Z i in let o = 1Z + 11Z * i in village_says_def l p a o; let r = why_works l p in let c = level_of_works l p in or_else_def (number_at l (p + 3Z)) r;
  let top = number_at l (p + 2Z) + 10_000Z * points c in is_quotient_def a o (or_else (number_at l (p + 3Z)) r) top 2Z; is_figure_def a (o + 8Z) r (works_sum l p); class_says_def r c a (o + 5Z); points_def c; is_nearest_def top 2Z (out a o)
(* The works that are there are the sum of the known ones, and which of 1, 2 and 3 is given beside them goes by the two limits. *)
let (works_by_sum @ total) (l : t option list) (a : {a : t list | is_told l a 5Z}) (i : {i : t | 0Z <= i && i < number_at l 12Z}) :
    {u : unit | let p = line_at l 13Z (4Z + 2Z * number_at l 10Z) 1Z i in let o = 1Z + 11Z * i in out a (o + 9Z) <> 0Z || (let v = out a (o + 8Z) in v = cells_sum l (p + 4Z) (number_at l 10Z)
      && out a (o + 5Z) = (if v < number_at l 7Z then 3Z else if v < number_at l 8Z || (v = number_at l 8Z && number_at l 9Z = 1Z) then 2Z else 1Z))} =
  village_here l a i; let f = number_at l 10Z in let p = line_at l 13Z (4Z + 2Z * f) 1Z i in let o = 1Z + 11Z * i in village_says_def l p a o; let r = why_works l p in let c = level_of_works l p in is_figure_def a (o + 8Z) r (works_sum l p); class_says_def r c a (o + 5Z); is_figure_def a (o + 5Z) r c;
  works_sum_def l p; wide_line_def l; sum_same l (p + 4Z) f; level_of_works_def l p; level_def (number_at l 7Z) (number_at l 8Z) (number_at l 9Z) (works_sum l p)
(* With [strict] the works have the reason of the first number that is missing. *)
let (works_first_reason @ total) (l : t option list) (a : {a : t list | is_told l a 5Z && number_at l 2Z = 0Z}) (i : {i : t | 0Z <= i && i < number_at l 12Z})
    (j : {j : t | let q = line_at l 13Z (4Z + 2Z * number_at l 10Z) 1Z i + 4Z in 0Z <= j && j < number_at l 10Z && none_open l q j (number_at l 3Z) && is_open l (q + 2Z * j) (number_at l 3Z)}) :
    {u : unit | out a (10Z + 11Z * i) = number_at l (line_at l 13Z (4Z + 2Z * number_at l 10Z) 1Z i + 2Z * j + 5Z)} =
  village_here l a i; let f = number_at l 10Z in let p = line_at l 13Z (4Z + 2Z * f) 1Z i in let o = 1Z + 11Z * i in village_says_def l p a o; is_figure_def a (o + 8Z) (why_works l p) (works_sum l p); why_works_def l p; works_known_def l p; wide_line_def l;
  let absent = number_at l 3Z in first_same l (p + 4Z) f absent j; known_short l (p + 4Z) f absent j

let rec (service_at @ total) (l : t option list) (m : t) (a : t list) (i : {i : t | 0Z <= i && services_say l (line_at l 8Z 0Z 1Z i) (m - i) a (1Z + 33Z * i)}) (j : {j : t | i <= j && j < m}) : {u : unit | service_says l (line_at l 8Z 0Z 1Z j) a (1Z + 33Z * j)} =
  services_say_def l (line_at l 8Z 0Z 1Z i) (m - i) a (1Z + 33Z * i); line_at_def l 8Z 0Z 1Z (i + 1Z); if i = j then () else service_at l m a (i + 1Z) j
[@@decreases j - i]
let (service_here @ total) (l : t option list) (a : {a : t list | is_told l a 6Z}) (i : {i : t | 0Z <= i && i < number_at l 7Z}) : {u : unit | service_says l (line_at l 8Z 0Z 1Z i) a (1Z + 33Z * i)} =
  told_in l 6Z a; right_in_def 6Z (number_at l 1Z) l a; settled_so (reach_question l) (reach_argument l) (reach_size l) (reach_range l) (reach_says l a) a; reach_says_def l a; line_at_def l 8Z 0Z 1Z 0Z; service_at l (number_at l 7Z) a 0Z i
(* For the schools 1, 2 or 3 is there exactly when the first two distances are, and goes by them and the two limits. *)
let (class_by_two @ total) (l : t option list) (a : {a : t list | is_told l a 6Z}) (i : {i : t | 0Z <= i && i < number_at l 7Z}) :
    {u : unit | let o = 1Z + 33Z * i in let e = out a o in let h = out a (o + 2Z) in (out a (o + 21Z) = 0Z) === (out a (o + 1Z) = 0Z && out a (o + 3Z) = 0Z)
      && (out a (o + 21Z) <> 0Z || out a (o + 20Z) = (if e < number_at l 4Z && h < number_at l 5Z then 1Z else if number_at l 4Z < e && number_at l 5Z < h then 3Z else 2Z))} =
  service_here l a i; let p = line_at l 8Z 0Z 1Z i in let o = 1Z + 33Z * i in service_says_def l p a o; group_at l p 1Z a o 1Z; group_at l p 1Z a o 2Z; let r1 = why_group l p 1Z in let r2 = why_group l p 2Z in or_else_def r1 r2;
  let e = out a o - number_at l 4Z in let h = out a (o + 2Z) - number_at l 5Z in near_or_far_def e h; class_says_def (or_else r1 r2) (near_or_far e h) a (o + 20Z); is_figure_def a (o + 20Z) (or_else r1 r2) (near_or_far e h)
let rec (none_past @ total) (far : bool) (l : t option list) (i : t) (n : t) (d : {d : t | not (some_past far l i (i + 2Z * n) d)}) (j : {j : t | 0Z <= j && j < n && number_at l (i + 2Z * j + 1Z) = 0Z}) : {u : unit | if far then number_at l (i + 2Z * j) <= d else d <= number_at l (i + 2Z * j)} =
  some_past_def far l i (i + 2Z * n) d; if j = 0Z then () else none_past far l (i + 2Z) (n - 1Z) d (j - 1Z)
[@@decreases j]
let rec (group_told @ total) (l : t option list) (p : t) (n : {n : t | 1Z <= n}) (a : t list) (o : {o : t | groups_say l p n a o}) (k : {k : t | n <= k && k <= 10Z}) : {u : unit | group_says l p k a (o + 2Z * (k - n))} =
  groups_say_def l p n a o; if k = n then () else group_told l p (n + 1Z) a (o + 2Z) k
[@@decreases k - n]
(* No known distance of a group is farther than the one that is given for the farthest, or nearer than the one for the nearest. *)
let (distance_past @ total) (l : t option list) (a : {a : t list | is_told l a 6Z}) (i : {i : t | 0Z <= i && i < number_at l 7Z}) (k : {k : t | 1Z <= k && k <= 10Z && out a (33Z * i + 2Z * k) = 0Z})
    (c : {c : t | first_class k <= c && c < first_class k + classes k && number_at l (line_at l 8Z 0Z 1Z i + 2Z * c) = 0Z}) :
    {u : unit | let d = out a (33Z * i + 2Z * k - 1Z) in let v = number_at l (line_at l 8Z 0Z 1Z i + 2Z * c - 1Z) in if k = 1Z || k = 3Z || k = 5Z then v <= d else d <= v} =
  service_here l a i; let p = line_at l 8Z 0Z 1Z i in let o = 1Z + 33Z * i in service_says_def l p a o; group_told l p 1Z a o k; let o = o + 2Z * (k - 1Z) in group_says_def l p k a o; from_class_def p k; to_class_def p k; is_far_def k;
  none_past (is_far k) l (from_class p k) (classes k) (out a o) (c - first_class k)

let rec (homes_same @ total) (l : t option list) (g : t) (q : t) (i : t) (m : t) : {u : unit | brought_in l g 3Z q i m = group_sum l g q i m} =
  brought_in_def l g 3Z q i m; brings_in_def l g 3Z q i; worth_def l i; group_sum_def l g q i m; if m <= 0Z then () else homes_same l g (behind_line l q 0Z 2Z) (i + 2Z) (m - 1Z)
[@@decreases if m <= 0Z then 0Z else m]
let rec (home_at @ total) (l : t option list) (n : t) (last : t) (a : t list) (o : {o : t | homes_say l n last a o}) (g : {g : t | n <= g && g <= last}) : {u : unit | home_says l g a (o + 5Z * (g - n))} =
  homes_say_def l n last a o; if g = n then () else home_at l (n + 1Z) last a (o + 5Z) g
[@@decreases if n <= g then g - n else 0Z]
(* The households of a group that are there are the sum of the known ones of its records. *)
let (homes_by_sum @ total) (l : t option list) (a : {a : t list | is_told l a 7Z}) (g : {g : t | 1Z <= g && g <= all_groups l 8Z (number_at l 7Z)}) : {u : unit | out a (5Z * g - 1Z) <> 0Z || out a (5Z * g - 2Z) = group_sum l g 8Z (behind_table l 6Z 0Z 2Z + 2Z) (number_at l 7Z)} =
  told_in l 7Z a; right_in_def 7Z (number_at l 1Z) l a; settled_so (homes_question l) (homes_argument l) (homes_size l) (homes_range l) (homes_says l a) a; homes_says_def l a; home_at l 1Z (all_groups l 8Z (number_at l 7Z)) a 1Z g; let o = 5Z * g - 4Z in home_says_def l g a o;
  let c = cells_at l in cells_at_def l; let m = number_at l 7Z in homes_same l g 8Z c m; is_figure_def a (o + 2Z) (why_gaps (number_at l 2Z) (brought_in l g 1Z 8Z c m) (brought_in l g 2Z 8Z c m) (first_unknown l g 8Z c m)) (brought_in l g 3Z 8Z c m)

let (value_same @ total) (l : t option list) (key : t) (j : t) : {u : unit | data_at l key === data_of l key && has_value l key j === (why_datum (data_of l key) j = 0Z) && value_of l key j = seen (data_of l key) (2Z * j + 1Z)
    && (why (data_at l key) (2Z * j + 2Z) = 2Z) === (why_datum (data_of l key) j = 2Z)} =
  data_at_def l key; data_of_def l key; has_value_def l key j; value_of_def l key j; let v = data_of l key in why_datum_def v j; or_else_def (why v (2Z * j + 2Z)) (if seen v (2Z * j + 2Z) <> 0Z then 4Z else if why v (2Z * j + 1Z) = 3Z then 3Z else 0Z)
let (list_same @ total) (l : t option list) (w : t) : {u : unit | list_at l w === lists_of l w && is_listed (list_at l w) === (why_list (lists_of l w) = 0Z)} = list_at_def l w; lists_of_def l w; let v = lists_of l w in is_listed_def v; why_list_def v; home_def v
let (passes_same @ total) (l : t option list) (v : t) : {u : unit | passes l v === compares (number_at l 3Z) v (number_at l 4Z)} = passes_def l v; is_so_def (number_at l 3Z) (v - number_at l 4Z); compares_def (number_at l 3Z) v (number_at l 4Z)
let rec (values_same @ total) (l : t option list) (w : t) (j : t) (n : t) : {u : unit | works_there l w j n = values_there l w j n && works_of l w j n = values_sum l w j n} =
  works_there_def l w j n; works_of_def l w j n; values_there_def l w j n; values_sum_def l w j n; value_same l w j; lacks_def l w j; if n <= j then () else values_same l w (j + 1Z) n
[@@decreases if j < n then n - j else 0Z]
(* By works a mark is there by how many of the numbers are known, and then it is whether their sum passes. *)
let (mark_by_sum @ total) (l : t option list) (a : {a : t list | is_told l a 8Z && number_at l 2Z = 1Z}) (w : {w : t | 1Z <= w && w <= number_at l 8Z}) :
    {u : unit | let f = number_at l 9Z in there_by a (2Z * w - 1Z) (number_at l 5Z) f (values_there l w 0Z f) && (out a (2Z * w) <> 0Z || out a (2Z * w - 1Z) = (if compares (number_at l 3Z) (values_sum l w 0Z f) (number_at l 4Z) then 1Z else 0Z))} =
  mark_there_by l a w; mark_told l a w; let f = number_at l 9Z in values_same l w 0Z f; is_marked_def l w; passes_same l (works_of l w 0Z f); is_figure_def a (2Z * w - 1Z) (why_marked l w) (yes (is_marked l w))
(* By villages: the entry at place [i] of the known list of watershed [w]. *)
let[@def transparent] listed_at (l : t option list) (w : t) (i : t) : bool = let v = list_at l w in let q = home v + 1Z in is_listed v && q < i && i < behind_bag l q && 1Z <= number_at l i
let (one_passes @ total) (l : t option list) (a : {a : t list | is_told l a 8Z && number_at l 2Z = 0Z}) (w : {w : t | 1Z <= w && w <= number_at l 8Z})
    (i : {i : t | listed_at l w i && has_value l (number_at l i) 0Z && compares (number_at l 3Z) (value_of l (number_at l i) 0Z) (number_at l 4Z)}) : {u : unit | out a (2Z * w - 1Z) = 1Z && out a (2Z * w) = 0Z} =
  list_same l w; lists_of_def l w; let x = number_at l i in value_same l x 0Z; passes_same l (value_of l x 0Z); one_is_enough l a w i
let rec (silent_none @ total) (l : t option list) (i : t) (stop : {s : t | first_silent l i s = 0Z}) (j : {j : t | i <= j && j < stop && 1Z <= number_at l j}) : {u : unit | why_datum (data_of l (number_at l j)) 0Z = 0Z} =
  first_silent_def l i stop; if i = j then () else silent_none l (i + 1Z) stop j
[@@decreases j - i]
(* With [unknown] = 0 a mark 0 means that the list is known, that each village of it has a known amount, and that none passes. *)
let (zero_is_known @ total) (l : t option list) (a : {a : t list | is_told l a 8Z && number_at l 2Z = 0Z && number_at l 6Z = 0Z}) (w : {w : t | 1Z <= w && w <= number_at l 8Z && out a (2Z * w - 1Z) = 0Z}) :
    {u : unit | is_listed (list_at l w)} =
  mark_told l a w; list_same l w; is_figure_def a (2Z * w - 1Z) (why_marked l w) (yes (is_marked l w)); why_marked_def l w; why_by_villages_def l w
let (zero_is_each @ total) (l : t option list) (a : {a : t list | is_told l a 8Z && number_at l 2Z = 0Z && number_at l 6Z = 0Z}) (w : {w : t | 1Z <= w && w <= number_at l 8Z && out a (2Z * w - 1Z) = 0Z}) (i : {i : t | listed_at l w i}) :
    {u : unit | let x = number_at l i in has_value l x 0Z && not (compares (number_at l 3Z) (value_of l x 0Z) (number_at l 4Z))} =
  mark_told l a w; list_same l w; lists_of_def l w; is_figure_def a (2Z * w - 1Z) (why_marked l w) (yes (is_marked l w)); why_marked_def l w; is_marked_def l w; why_by_villages_def l w; let v = lists_of l w in let q = home v + v.g in let x = number_at l i in value_same l x 0Z;
  or_else_def (why_list v) (if list_passes l w then 0Z else first_silent l (q + 1Z) (behind_bag l q)); silent_none l (q + 1Z) (behind_bag l q) i; if compares (number_at l 3Z) (value_of l x 0Z) (number_at l 4Z) then one_passes l a w i else ()
let rec (votes_same @ total) (l : t option list) (a : {a : t list | is_told l a 8Z}) (x : t) (what : {k : t | 1Z <= k && k <= 3Z}) (w : {w : t | 1Z <= w}) : {u : unit | spoken l x what w = votes l a x what w} =
  spoken_def l x what w; votes_def l a x what w; if number_at l 8Z < w then () else begin speaks_def l x what w; list_same l w; mark_told l a w; is_figure_def a (2Z * w - 1Z) (why_marked l w) (yes (is_marked l w)); votes_same l a x what (w + 1Z) end
[@@decreases if w <= number_at l 8Z then number_at l 8Z - w + 1Z else 0Z]
let rec (asked_at @ total) (l : t option list) (i : t) (stop : t) (a : t list) (o : {o : t | each_village l i stop a o}) (j : {j : t | i <= j && j < stop}) :
    {u : unit | let o = o + 4Z * (j - i) in let x = number_at l j in out a o = village_mark l x && out a (o + 1Z) = why_village l x && out a (o + 2Z) = spoken l x 2Z 1Z && out a (o + 3Z) = spoken l x 1Z 1Z} =
  each_village_def l i stop a o; if i = j then () else asked_at l (i + 1Z) stop a (o + 4Z) j
[@@decreases j - i]
(* The figure of a village that is asked for, its k and its n, by the marks that the answer gives to the watersheds. *)
let (asked_by_votes @ total) (l : t option list) (a : {a : t list | is_told l a 8Z}) (i : {i : t | 0Z <= i && i < number_at l 11Z}) :
    {u : unit | let o = 5Z + 2Z * number_at l 8Z + 4Z * i in let x = number_at l (12Z + i) in out a (o + 3Z) = votes l a x 1Z 1Z && out a (o + 2Z) = votes l a x 2Z 1Z && (out a (o + 1Z) <> 0Z || out a o = (if 1Z <= votes l a x 3Z 1Z then 1Z else 0Z))} =
  marked_told l a; marked_says_def l a; asked_at l 12Z (12Z + number_at l 11Z) a (5Z + 2Z * number_at l 8Z) (12Z + i); let x = number_at l (12Z + i) in votes_same l a x 1Z 1Z; votes_same l a x 2Z 1Z; votes_same l a x 3Z 1Z; village_mark_def l x

(* {1 A question inside of its ranges is answered}  What is asked of a place is given by a function, so that the ranges can be written where the law is stated. *)

let rec (none_odd @ total) (l : t option list) (whole : (i : t) -> {u : unit | not (odd_at l i)}) (i : t) (stop : t) : {u : unit | not (some_odd l i stop)} = some_odd_def l i stop; whole i; if i < stop then none_odd l whole (i + 1Z) stop else ()
[@@decreases if i < stop then stop - i else 0Z]
let rec (lines_whole @ total) (l : t option list) (whole : (i : t) -> {u : unit | not (odd_at l i)}) (p : t) (g : t) (h : t) (m : t) : {u : unit | not (some_odd_line l p g h m)} =
  some_odd_line_def l p g h m; let next = behind_line l p g h in none_odd l whole p next; if m <= 0Z then () else lines_whole l whole next g h (m - 1Z)
[@@decreases if m < 0Z then 0Z else m]
(* [n] cells from place [i] on, of which the first has the number [j]. *)
let rec (cells_fit @ total) (l : t option list) (i : t) (low : t) (high : t) (n : {n : t | 0Z <= n}) (j : {j : t | 0Z <= j && j <= n}) (good : (j : {j : t | 0Z <= j && j < n}) -> {u : unit | fits l (i + 2Z * j) low high 1Z 5Z}) :
    {u : unit | not (some_wrong_cell l (i + 2Z * j) (i + 2Z * n) low high)} =
  let p = i + 2Z * j in some_wrong_cell_def l p (i + 2Z * n) low high; if j < n then begin good j; fits_def l p low high 1Z 5Z; is_wrong_cell_def l p low high; cells_fit l i low high n (j + 1Z) good end else ()
[@@decreases n - j]
let (answered_so @ total) (question : bool) (argument : bool) (length : bool) (range : bool) (says : bool) (a : {a : t list | question && not argument && not length && not range && settled question argument length range says a}) : {u : unit | out a 0Z = 0Z} =
  settled_def question argument length range says a

(* [i] is the first of the lines that are looked at, of [m]. *)
let rec (names_short @ total) (l : t option list) (p : t) (g : t) (m : t) (i : {i : t | 0Z <= i}) (short : (i : {i : t | 0Z <= i && i < m}) -> {u : unit | number_at l (line_at l p g 1Z i + g) <= 1_000Z}) : {u : unit | not (some_long l (line_at l p g 1Z i) g 1Z (m - i) 1_000Z)} =
  some_long_def l (line_at l p g 1Z i) g 1Z (m - i) 1_000Z; line_at_def l p g 1Z (i + 1Z); if i < m then begin short i; names_short l p g m (i + 1Z) short end else ()
[@@decreases if i < m then m - i else 0Z]
let rec (villages_right @ total) (l : {l : t option list | 0Z <= number_at l 10Z}) (m : t) (i : {i : t | 0Z <= i})
    (good : (i : {i : t | 0Z <= i && i < m}) -> (j : {j : t | 0Z <= j && j < number_at l 10Z + 2Z}) -> {u : unit | fits l (line_at l 13Z (4Z + 2Z * number_at l 10Z) 1Z i + 2Z * j) 0Z 1_000_000Z 1Z 5Z}) : {u : unit | not (some_wrong_village l (line_at l 13Z (wide_line l) 1Z i) (m - i))} =
  let g = wide_line l in wide_line_def l; let p = line_at l 13Z g 1Z i in some_wrong_village_def l p (m - i); line_at_def l 13Z g 1Z (i + 1Z);
  if i < m then begin let n = number_at l 10Z + 2Z in cells_fit l p 0Z 1_000_000Z n 0Z (fun j -> good i j); villages_right l m (i + 1Z) good end else ()
[@@decreases if i < m then m - i else 0Z]
let (works_answered @ total) (l : {l : t option list | number_at l 0Z = 5Z && number_at l 1Z = 324Z && works_question l && 0Z <= number_at l 2Z && number_at l 2Z <= 1Z && 0Z <= number_at l 3Z && number_at l 3Z <= 1Z
      && 0Z <= number_at l 4Z && number_at l 4Z <= number_at l 5Z && number_at l 5Z <= 1_000_000_000Z && 0Z <= number_at l 6Z && number_at l 6Z <= 1Z
      && 0Z <= number_at l 7Z && number_at l 7Z <= number_at l 8Z && number_at l 8Z <= 1_000_000_000Z && 0Z <= number_at l 9Z && number_at l 9Z <= 1Z
      && 1Z <= number_at l 10Z && number_at l 10Z <= 1_000Z && 1Z <= number_at l 12Z && number_at l 12Z <= 100_000Z})
    (whole : (i : t) -> {u : unit | not (odd_at l i)}) (short : (i : {i : t | 0Z <= i && i < number_at l 12Z}) -> {u : unit | let g = 4Z + 2Z * number_at l 10Z in number_at l (line_at l 13Z g 1Z i + g) <= 1_000Z})
    (good : (i : {i : t | 0Z <= i && i < number_at l 12Z}) -> (j : {j : t | 0Z <= j && j < number_at l 10Z + 2Z}) -> {u : unit | fits l (line_at l 13Z (4Z + 2Z * number_at l 10Z) 1Z i + 2Z * j) 0Z 1_000_000Z 1Z 5Z})
    (a : {a : t list | right l a}) : {u : unit | out a 0Z = 0Z} =
  let g = wide_line l in let m = number_at l 12Z in wide_line_def l; whole 0Z; whole 1Z; right_def l a; right_in_def 5Z 324Z l a; works_argument_def l; none_odd l whole 2Z 10Z; bad_limits_def l 4Z; bad_limits_def l 7Z; line_at_def l 13Z g 1Z 0Z;
  works_size_def l; names_short l 13Z g m 0Z (fun i -> short i); works_range_def l; lines_whole l whole 13Z g 1Z m; villages_right l m 0Z (fun i j -> good i j); answered_so (works_question l) (works_argument l) (works_size l) (works_range l) (works_says l a) a

let rec (lengths_right @ total) (l : t option list) (m : t) (i : {i : t | 0Z <= i}) (wide : (i : {i : t | 0Z <= i && i < m}) -> {u : unit | number_at l (line_at l 8Z 0Z 1Z i) = 46Z}) : {u : unit | not (some_other_length l (line_at l 8Z 0Z 1Z i) (m - i))} =
  some_other_length_def l (line_at l 8Z 0Z 1Z i) (m - i); line_at_def l 8Z 0Z 1Z (i + 1Z); if i < m then begin wide i; lengths_right l m (i + 1Z) wide end else ()
[@@decreases if i < m then m - i else 0Z]
(* The lines of a question follow each other, so each line but the last has a place behind it. *)
let rec (behind_there @ total) (l : t option list) (p : t) (g : t) (h : t) (m : {m : t | 0Z <= behind_lines l p g h m}) (i : {i : t | 0Z <= i && i <= m}) : {u : unit | behind_lines l (line_at l p g h i) g h (m - i) = behind_lines l p g h m} =
  line_at_def l p g h i; if i = 0Z then () else begin behind_there l p g h m (i - 1Z); behind_lines_def l (line_at l p g h (i - 1Z)) g h (m - i + 1Z) end
[@@decreases i]
let rec (distances_right @ total) (l : {l : t option list | 0Z <= behind_lines l 8Z 0Z 1Z (number_at l 7Z)}) (i : {i : t | 0Z <= i}) (wide : (i : {i : t | 0Z <= i && i < number_at l 7Z}) -> {u : unit | number_at l (line_at l 8Z 0Z 1Z i) = 46Z})
    (good : (i : {i : t | 0Z <= i && i < number_at l 7Z}) -> (j : {j : t | 0Z <= j && j < 23Z}) -> {u : unit | fits l (line_at l 8Z 0Z 1Z i + 1Z + 2Z * j) 0Z 20_015_114_000Z 1Z 5Z}) : {u : unit | not (some_wrong_distance l (line_at l 8Z 0Z 1Z i) (number_at l 7Z - i))} =
  let m = number_at l 7Z in let p = line_at l 8Z 0Z 1Z i in some_wrong_distance_def l p (m - i); line_at_def l 8Z 0Z 1Z (i + 1Z);
  if i < m then begin behind_there l 8Z 0Z 1Z m i; behind_lines_def l p 0Z 1Z (m - i); behind_line_def l p 0Z 1Z; behind_bag_def l p; wide i; cells_fit l (p + 1Z) 0Z 20_015_114_000Z 23Z 0Z (fun j -> good i j); distances_right l (i + 1Z) wide good end else ()
[@@decreases if i < number_at l 7Z then number_at l 7Z - i else 0Z]
let (reach_answered @ total) (l : {l : t option list | number_at l 0Z = 6Z && number_at l 1Z = 322Z && reach_question l && 0Z <= number_at l 2Z && number_at l 2Z <= 1Z && 0Z <= number_at l 3Z && number_at l 3Z <= 1Z
      && 0Z <= number_at l 4Z && number_at l 4Z <= 20_015_114_000Z && 0Z <= number_at l 5Z && number_at l 5Z <= 20_015_114_000Z && 1Z <= number_at l 7Z && number_at l 7Z <= 100_000Z})
    (whole : (i : t) -> {u : unit | not (odd_at l i)}) (wide : (i : {i : t | 0Z <= i && i < number_at l 7Z}) -> {u : unit | number_at l (line_at l 8Z 0Z 1Z i) = 46Z})
    (good : (i : {i : t | 0Z <= i && i < number_at l 7Z}) -> (j : {j : t | 0Z <= j && j < 23Z}) -> {u : unit | fits l (line_at l 8Z 0Z 1Z i + 1Z + 2Z * j) 0Z 20_015_114_000Z 1Z 5Z}) (a : {a : t list | right l a}) : {u : unit | out a 0Z = 0Z} =
  whole 0Z; whole 1Z; right_def l a; right_in_def 6Z 322Z l a; let m = number_at l 7Z in reach_question_def l; behind_table_def l 6Z 0Z 1Z; Place_laws.amount_up l; reach_argument_def l; none_odd l whole 2Z 6Z; line_at_def l 8Z 0Z 1Z 0Z; reach_size_def l; lengths_right l m 0Z (fun i -> wide i);
  reach_range_def l; lines_whole l whole 8Z 0Z 1Z m; distances_right l 0Z wide good; answered_so (reach_question l) (reach_argument l) (reach_size l) (reach_range l) (reach_says l a) a

let rec (texts_short @ total) (l : t option list) (m : t) (i : {i : t | 0Z <= i}) (short : (i : {i : t | 0Z <= i && i < m}) -> {u : unit | let p = line_at l 8Z 0Z 2Z i in number_at l p <= 1_000Z && number_at l (behind_bag l p) <= 1_000Z}) : {u : unit | not (some_long l (line_at l 8Z 0Z 2Z i) 0Z 2Z (m - i) 1_000Z)} =
  some_long_def l (line_at l 8Z 0Z 2Z i) 0Z 2Z (m - i) 1_000Z; line_at_def l 8Z 0Z 2Z (i + 1Z); if i < m then begin short i; texts_short l m (i + 1Z) short end else ()
[@@decreases if i < m then m - i else 0Z]
let (homes_answered @ total) (l : {l : t option list | number_at l 0Z = 7Z && number_at l 1Z = 326Z && homes_question l && 0Z <= number_at l 2Z && number_at l 2Z <= 1Z && number_at l 7Z <= 1_000_000Z}) (whole : (i : t) -> {u : unit | not (odd_at l i)})
    (short : (i : {i : t | 0Z <= i && i < number_at l 7Z}) -> {u : unit | let p = line_at l 8Z 0Z 2Z i in number_at l p <= 1_000Z && number_at l (behind_bag l p) <= 1_000Z}) (good : (j : {j : t | 0Z <= j && j < number_at l 7Z}) -> {u : unit | fits l (cells_at l + 2Z * j) 0Z 10_000_000Z 1Z 5Z})
    (a : {a : t list | right l a}) : {u : unit | out a 0Z = 0Z} =
  whole 0Z; whole 1Z; whole 2Z; right_def l a; right_in_def 7Z 326Z l a; let m = number_at l 7Z in homes_question_def l; behind_table_def l (behind_table l 6Z 0Z 2Z) 2Z 0Z; Place_laws.amount_up l; homes_argument_def l; line_at_def l 8Z 0Z 2Z 0Z; homes_size_def l; texts_short l m 0Z (fun i -> short i);
  homes_range_def l; lines_whole l whole (cells_at l) 2Z 0Z m; (if 0Z <= m then cells_fit l (cells_at l) 0Z 10_000_000Z m 0Z (fun j -> good j) else some_wrong_cell_def l (cells_at l) (cells_at l + 2Z * m) 0Z 10_000_000Z); answered_so (homes_question l) (homes_argument l) (homes_size l) (homes_range l) (homes_says l a) a

let rec (none_again @ total) (l : t option list) (i : t) (stop : t) (k : {k : t | i < k}) (differ : (i : {i : t | 12Z <= i && i < stop}) -> (k : {k : t | i < k && k < stop}) -> {u : unit | number_at l i <> number_at l k}) : {u : unit | i < 12Z || stop <= i || not (stands_in l (number_at l i) k stop)} =
  stands_in_def l (number_at l i) k stop; if 12Z <= i && k < stop then begin differ i k; none_again l i stop (k + 1Z) differ end else ()
[@@decreases if k < stop then stop - k else 0Z]
let rec (none_twice @ total) (l : t option list) (i : {i : t | 12Z <= i}) (stop : t) (differ : (i : {i : t | 12Z <= i && i < stop}) -> (k : {k : t | i < k && k < stop}) -> {u : unit | number_at l i <> number_at l k}) : {u : unit | not (some_twice l i stop)} =
  some_twice_def l i stop; if i < stop then begin none_again l i stop (i + 1Z) differ; none_twice l (i + 1Z) stop differ end else ()
[@@decreases if i < stop then stop - i else 0Z]
let rec (all_inside @ total) (l : t option list) (i : {i : t | 12Z <= i}) (stop : t) (named : (i : {i : t | 12Z <= i && i < stop}) -> {u : unit | 1Z <= number_at l i && number_at l i <= 1_000_000_000Z}) : {u : unit | not (some_outside l i stop 1Z 1_000_000_000Z)} =
  some_outside_def l i stop 1Z 1_000_000_000Z; if i < stop then begin named i; all_inside l (i + 1Z) stop named end else ()
[@@decreases if i < stop then stop - i else 0Z]
let rec (keys_high @ total) (l : t option list) (p : t) (g : t) (h : t) (m : t) (i : {i : t | 0Z <= i}) (high : (i : {i : t | 0Z <= i && i < m}) -> {u : unit | 1Z <= number_at l (line_at l p g h i)}) : {u : unit | not (some_low_key l (line_at l p g h i) g h (m - i))} =
  some_low_key_def l (line_at l p g h i) g h (m - i); line_at_def l p g h (i + 1Z); if i < m then begin high i; keys_high l p g h m (i + 1Z) high end else ()
[@@decreases if i < m then m - i else 0Z]
let rec (values_fit @ total) (l : t option list) (i : t) (low : t) (high : t) (n : {n : t | 0Z <= n}) (j : {j : t | 0Z <= j && j <= n}) (good : (j : {j : t | 0Z <= j && j < n}) -> {u : unit | fits l (i + 2Z * j) low high 4Z 4Z}) :
    {u : unit | not (some_wrong_value l (i + 2Z * j) (i + 2Z * n) low high)} =
  let p = i + 2Z * j in some_wrong_value_def l p (i + 2Z * n) low high; if j < n then begin good j; fits_def l p low high 4Z 4Z; values_fit l i low high n (j + 1Z) good end else ()
[@@decreases n - j]
let rec (data_fit @ total) (l : t option list) (p : t) (f : {f : t | 0Z <= f}) (m : t) (low : t) (high : t) (i : {i : t | 0Z <= i})
    (good : (i : {i : t | 0Z <= i && i < m}) -> (j : {j : t | 0Z <= j && j < f}) -> {u : unit | fits l (line_at l p (1Z + 2Z * f) 0Z i + 1Z + 2Z * j) low high 4Z 4Z}) : {u : unit | not (some_wrong_data l (line_at l p (1Z + 2Z * f) 0Z i) (1Z + 2Z * f) (m - i) low high)} =
  let g = 1Z + 2Z * f in let q = line_at l p g 0Z i in some_wrong_data_def l q g (m - i) low high; line_at_def l p g 0Z (i + 1Z); if i < m then begin values_fit l (q + 1Z) low high f 0Z (fun j -> good i j); data_fit l p f m low high (i + 1Z) good end else ()
[@@decreases if i < m then m - i else 0Z]
let[@def transparent] lists_place (l : t option list) : t = behind_table l 10Z 1Z 0Z
let[@def transparent] data_place (l : t option list) : t = behind_table l (lists_place l) 1Z 1Z
let (marked_answered @ total) (l : {l : t option list | number_at l 0Z = 8Z && number_at l 1Z = 319Z && marked_question l && 0Z <= number_at l 2Z && number_at l 2Z <= 1Z && 1Z <= number_at l 3Z && number_at l 3Z <= 6Z
      && -100_000_000_000_000Z <= number_at l 4Z && number_at l 4Z <= 100_000_000_000_000Z && 0Z <= number_at l 5Z && number_at l 5Z <= 1Z && 0Z <= number_at l 6Z && number_at l 6Z <= 1Z && 0Z <= number_at l 7Z && number_at l 7Z <= 1Z
      && 1Z <= number_at l 8Z && number_at l 8Z <= 100_000Z && 1Z <= number_at l 9Z && number_at l 9Z <= 1_000Z}) (whole : (i : t) -> {u : unit | not (odd_at l i)})
    (named : (i : {i : t | 12Z <= i && i < 12Z + number_at l 11Z}) -> {u : unit | 1Z <= number_at l i && number_at l i <= 1_000_000_000Z})
    (differ : (i : {i : t | 12Z <= i && i < 12Z + number_at l 11Z}) -> (k : {k : t | i < k && k < 12Z + number_at l 11Z}) -> {u : unit | number_at l i <> number_at l k})
    (listed : (i : {i : t | 0Z <= i && i < line_count l (lists_place l)}) -> {u : unit | 1Z <= number_at l (line_at l (lists_place l + 2Z) 1Z 1Z i)})
    (keyed : (i : {i : t | 0Z <= i && i < line_count l (data_place l)}) -> {u : unit | 1Z <= number_at l (line_at l (data_place l + 2Z) (1Z + 2Z * number_at l 9Z) 0Z i)})
    (good : (i : {i : t | 0Z <= i && i < line_count l (data_place l)}) -> (j : {j : t | 0Z <= j && j < number_at l 9Z}) ->
      {u : unit | fits l (line_at l (data_place l + 2Z) (1Z + 2Z * number_at l 9Z) 0Z i + 1Z + 2Z * j) (if number_at l 2Z = 0Z then -100_000_000_000_000Z else 0Z) (if number_at l 2Z = 0Z then 100_000_000_000_000Z else 1_000_000Z) 4Z 4Z})
    (a : {a : t list | right l a}) : {u : unit | out a 0Z = 0Z} =
  whole 0Z; whole 1Z; right_def l a; right_in_def 8Z 319Z l a; marked_argument_def l; none_odd l whole 2Z 9Z; marked_size_def l; let stop = 12Z + number_at l 11Z in none_twice l 12Z stop (fun i k -> differ i k); marked_range_def l;
  let e = lists_place l + 2Z in let z = data_place l + 2Z in let f = number_at l 9Z in let g = 1Z + 2Z * f in let n = line_count l (lists_place l) in let m = line_count l (data_place l) in
  lines_whole l whole 12Z 1Z 0Z (number_at l 11Z); lines_whole l whole e 1Z 1Z n; lines_whole l whole z g 0Z m; all_inside l 12Z stop (fun i -> named i); line_at_def l e 1Z 1Z 0Z; line_at_def l z g 0Z 0Z; keys_high l e 1Z 1Z n 0Z (fun i -> listed i); keys_high l z g 0Z m 0Z (fun i -> keyed i);
  data_fit l z f m (if number_at l 2Z = 0Z then -100_000_000_000_000Z else 0Z) (if number_at l 2Z = 0Z then 100_000_000_000_000Z else 1_000_000Z) 0Z (fun i j -> good i j);
  answered_so (marked_question l) (marked_argument l) (marked_size l) (marked_range l) (marked_says l a) a
