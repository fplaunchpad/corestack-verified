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
