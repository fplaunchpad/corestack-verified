(* The second statement fixes the numbers of an answer: two lists of numbers that it takes for one line are the same, and at most one reason of refusal
   fits a line. Nothing of the definition is used. *)
open Bigint
open Plain
open Plain_texts
open Plain_answers

(* {1 Lists by their places} *)

(* The numbers at the places from [i] up to and without [stop] are the same. *)
let[@def] rec same_from (a : t list) (b : t list) (i : t) (stop : t) : bool = stop <= i || (out a i = out b i && same_from a b (i + 1Z) stop)
[@@decreases if i < stop then stop - i else 0Z]
let rec (size_0 @ total) (l : t list) : {u : unit | 0Z <= size l} = size_def l; match l with [] -> () | _ :: r -> size_0 r
let rec (shifted @ total) (x : t) (y : t) (a : t list) (b : t list) (i : {i : t | 0Z <= i}) (stop : {s : t | same_from (x :: a) (y :: b) (i + 1Z) (s + 1Z)}) : {u : unit | same_from a b i stop} =
  same_from_def (x :: a) (y :: b) (i + 1Z) (stop + 1Z); same_from_def a b i stop; out_def (x :: a) (i + 1Z); out_def (y :: b) (i + 1Z);
  if i < stop then shifted x y a b (i + 1Z) stop else ()
[@@decreases if i < stop then stop - i else 0Z]
let rec (same_list @ total) (a : t list) (b : {b : t list | size a = size b && same_from a b 0Z (size a)}) : {u : unit | a === b} =
  size_def a; size_def b; same_from_def a b 0Z (size a); out_def a 0Z; out_def b 0Z;
  match a, b with [], [] -> () | x :: a, y :: b -> size_0 a; size_0 b; shifted x y a b 0Z (size a); same_list a b | [], _ :: r -> size_0 r | _ :: r, [] -> size_0 r
let rec (longer @ total) (a : t list) (b : t list) (i : t) (stop : {s : t | i <= s && same_from a b i s && out a s = out b s}) : {u : unit | same_from a b i (stop + 1Z)} =
  same_from_def a b i stop; same_from_def a b i (stop + 1Z); same_from_def a b (stop + 1Z) (stop + 1Z); if i < stop then longer a b (i + 1Z) stop else ()
[@@decreases if i < stop then stop - i else 0Z]

(* {1 Figures} *)

let (apart @ total) (r : t) (s : {s : t | r < s}) (q : {q : t | 0Z < q}) : {u : unit | r * q + q <= s * q} = let _ : {u : unit | s * q = r * q + (s - r) * q && q <= (s - r) * q} = () in ()
let (one_nearest @ total) (p : t) (q : t) (r : {r : t | is_nearest p q r}) (s : {s : t | is_nearest p q s}) : {u : unit | r = s} =
  is_nearest_def p q r; is_nearest_def p q s; if r < s then apart r s q else if s < r then apart s r q else ()
(* The two lists are the same in front of place [o], and then in front of [o + 2]. *)
let (one_figure @ total) (a : t list) (b : t list) (o : {o : t | 0Z <= o && same_from a b 0Z o}) (reason : t) (v : {v : t | is_figure a o reason v && is_figure b o reason v}) : {u : unit | same_from a b 0Z (o + 2Z)} =
  is_figure_def a o reason v; is_figure_def b o reason v; longer a b 0Z o; longer a b 0Z (o + 1Z)
let (one_quotient @ total) (a : t list) (b : t list) (o : {o : t | 0Z <= o && same_from a b 0Z o}) (reason : t) (p : t) (q : {q : t | is_quotient a o reason p q && is_quotient b o reason p q}) : {u : unit | same_from a b 0Z (o + 2Z)} =
  is_quotient_def a o reason p q; is_quotient_def b o reason p q; (if reason = 0Z then one_nearest p q (out a o) (out b o) else ()); longer a b 0Z o; longer a b 0Z (o + 1Z)

(* {1 The sections} *)

(* The two lists have the numbers of the answer from place [o] on for the same line, and are the same in front of it. *)
let (one_class @ total) (reason : t) (class_ : t) (a : t list) (b : t list) (o : {o : t | 0Z <= o && same_from a b 0Z o && class_says reason class_ a o && class_says reason class_ b o}) : {u : unit | same_from a b 0Z (o + 3Z)} =
  class_says_def reason class_ a o; class_says_def reason class_ b o; one_figure a b o reason class_; longer a b 0Z (o + 2Z)
let[@def transparent] by_lines (l : t option list) : bool = let k = number_at l 0Z in k = 3Z || k = 7Z || k = 8Z || k = 9Z || k = 13Z || k = 14Z
let (one_line @ total) (l : {l : t option list | by_lines l}) (p : t) (a : t list) (b : t list) (o : {o : t | 0Z <= o && same_from a b 0Z o && line_says l p a o && line_says l p b o}) : {u : unit | same_from a b 0Z (o + wide (number_at l 0Z))} =
  let k = number_at l 0Z in line_says_def l p a o; line_says_def l p b o; wide_def k; 
  if k = 3Z then begin work_says_def l p a o; work_says_def l p b o; one_figure a b o (why_year l p) (stamp_day l p).year; longer a b 0Z (o + 2Z) end
  else if k = 7Z then begin
    fish_says_def l p a o; fish_says_def l p b o; let reason = or_else (blank_at l p) (or_else (blank_at l (p + 1Z)) (blank_at l (p + 2Z))) in let limit = number_at l 1Z in
    let rabi = limit < number_at l p in let zaid = limit < number_at l (p + 1Z) in let falls = number_at l (p + 2Z) = -1Z in
    one_figure a b o reason (if falls then (if rabi && zaid then 67Z else if rabi then 34Z else if zaid then 33Z else 0Z) else if rabi && zaid then 100Z else if rabi then 67Z else if zaid then 66Z else 33Z); one_figure a b (o + 2Z) reason (yes (rabi && zaid && not falls)) end
  else if k = 8Z then begin
    topic_says_def l p a o; topic_says_def l p b o; let use = number_at l 1Z in let v = number_at l p in let name = named_class l (p + 1Z) in
    if use = 1Z || (use = 2Z && name = 0Z) then one_class (blank_at l p) (number_class l v) a b o else one_class (if name = 0Z then 4Z else if name = -1Z then 6Z else 0Z) name a b o end
  else if k = 9Z then begin school_says_def l p a o; school_says_def l p b o; let e = number_at l p - number_at l 1Z in let h = number_at l (p + 1Z) - number_at l 2Z in one_class (or_else (blank_at l p) (blank_at l (p + 1Z))) (if e < 0Z && h < 0Z then 1Z else if 0Z < e && 0Z < h then 3Z else 2Z) a b o end
  else if k = 13Z then begin mixed_says_def l p a o; mixed_says_def l p b o; 
    let one = is_group l p in let two = is_group l (p + 1Z) in let three = is_group l (p + 2Z) in let four = is_group l (p + 3Z) in
    let several = (one && (two || three || four)) || (two && (three || four)) || (three && four) in
    let blank = number_at l p = gone () || number_at l (p + 1Z) = gone () || number_at l (p + 2Z) = gone () || number_at l (p + 3Z) = gone () in
    one_figure a b o (if several then 0Z else if blank then 4Z else if one || two || three || four then 0Z else 5Z) (if several then 2Z else 1Z); longer a b 0Z (o + 2Z); longer a b 0Z (o + 3Z); longer a b 0Z (o + 4Z); longer a b 0Z (o + 5Z) end
  else begin area_says_def l p a o; area_says_def l p b o; one_quotient a b o (blank_at l p) (number_at l p * 1_000_000_000_000Z) (4_840Z * 9_144Z * 9_144Z); one_quotient a b (o + 2Z) (blank_at l p) (number_at l p) 10_000Z end
let rec (one_lines @ total) (l : {l : t option list | by_lines l}) (p : t) (m : t) (a : t list) (b : t list) (o : {o : t | 0Z <= o && same_from a b 0Z o && lines_say l p m a o && lines_say l p m b o}) : {u : unit | a === b} =
  let k = number_at l 0Z in lines_say_def l p m a o; lines_say_def l p m b o; wide_def k; if m <= 0Z then same_list a b else begin one_line l p a b o; one_lines l (behind_line l p (numbers_in k 1Z) (bags_in k 1Z)) (m - 1Z) a b (o + wide k) end
[@@decreases if m < 0Z then 0Z else m]

let (one_season @ total) (l : t option list) (y : t) (s : t) (a : t list) (b : t list) (o : {o : t | 0Z <= o && same_from a b 0Z o && season_says l y s a o && season_says l y s b o}) : {u : unit | same_from a b 0Z (o + 6Z)} =
  season_says_def l y s a o; season_says_def l y s b o; let m = number_at l 7Z in let reason = why_gaps (number_at l 5Z) (added l y s 1Z 8Z m) (added l y s 2Z 8Z m) 4Z in common_length_def ();
  (if number_at l 4Z = 1Z then one_figure a b o reason (last_value l y s 8Z m 0Z) else one_quotient a b o reason (added l y s 3Z 8Z m) (if shares_out l then common_length () else 1Z));
  longer a b 0Z (o + 2Z); longer a b 0Z (o + 3Z); longer a b 0Z (o + 4Z); longer a b 0Z (o + 5Z)
let rec (one_seasons @ total) (l : t option list) (y : t) (a : t list) (b : t list) (o : {o : t | 0Z <= o && same_from a b 0Z o && seasons_say l y 0Z a o && seasons_say l y 0Z b o}) : {u : unit | a === b} =
  seasons_say_def l y 0Z a o; seasons_say_def l y 0Z b o;
  if number_at l 2Z < y then same_list a b
  else begin
    let p = o + 6Z in let q = o + 12Z in seasons_say_def l y 1Z a p; seasons_say_def l y 1Z b p; seasons_say_def l y 2Z a q; seasons_say_def l y 2Z b q;
    one_season l y 0Z a b o; one_season l y 1Z a b p; one_season l y 2Z a b q; one_seasons l (y + 1Z) a b (o + 18Z) end
[@@decreases if y <= number_at l 2Z then number_at l 2Z - y + 1Z else 0Z]

let rec (one_levels @ total) (l : t option list) (i : t) (stop : t) (a : t list) (b : t list) (o : {o : t | 0Z <= o && same_from a b 0Z o && levels_say l i stop a o && levels_say l i stop b o}) : {u : unit | a === b} =
  levels_say_def l i stop a o; levels_say_def l i stop b o;
  if stop <= i then same_list a b else if is_new l i then begin longer a b 0Z o; one_figure a b (o + 1Z) (why_level l i) (level_at l i); one_levels l (i + 1Z) stop a b (o + 3Z) end else one_levels l (i + 1Z) stop a b o
[@@decreases if i < stop then stop - i else 0Z]
let (one_villages @ total) (l : t option list) (a : t list) (b : {b : t list | same_from a b 0Z 1Z && villages_say l a && villages_say l b}) : {u : unit | a === b} =
  villages_say_def l a; villages_say_def l b; let stop = 8Z + number_at l 7Z in let reason = why_gaps (number_at l 4Z) (brought l 6Z 8Z stop) (brought l 5Z 8Z stop) (first_gap l 8Z stop) in
  longer a b 0Z 1Z; one_figure a b 2Z reason (brought l 0Z 8Z stop); one_figure a b 4Z reason (brought l 1Z 8Z stop); one_figure a b 6Z reason (brought l 2Z 8Z stop); one_figure a b 8Z reason (brought l 3Z 8Z stop); one_figure a b 10Z reason (brought l 4Z 8Z stop); longer a b 0Z 12Z; longer a b 0Z 13Z; one_levels l 8Z stop a b 14Z

let rec (one_marks @ total) (l : t option list) (i : t) (stop : t) (a : t list) (b : t list) (o : {o : t | 0Z <= o && same_from a b 0Z o && each_says l i stop a o && each_says l i stop b o}) : {u : unit | a === b} =
  each_says_def l i stop a o; each_says_def l i stop b o; if stop <= i then same_list a b else begin longer a b 0Z o; longer a b 0Z (o + 1Z); longer a b 0Z (o + 2Z); longer a b 0Z (o + 3Z); one_marks l (i + 1Z) stop a b (o + 4Z) end
[@@decreases if i < stop then stop - i else 0Z]
let (one_mark_answer @ total) (l : t option list) (a : t list) (b : {b : t list | same_from a b 0Z 1Z && marks_say l a && marks_say l b}) : {u : unit | a === b} =
  marks_say_def l a; marks_say_def l b; longer a b 0Z 1Z; longer a b 0Z 2Z; longer a b 0Z 3Z; longer a b 0Z 4Z; one_marks l 8Z (8Z + number_at l 7Z) a b 5Z

let rec (one_numbers @ total) (l : t option list) (q : t) (m : {m : t | 0Z <= m}) (a : t list) (b : t list) (o : {o : t | 0Z <= o && same_from a b 0Z o && numbers_say l q m a o && numbers_say l q m b o}) : {u : unit | same_from a b 0Z (o + m)} =
  numbers_say_def l q m a o; numbers_say_def l q m b o; if m = 0Z then () else begin longer a b 0Z o; one_numbers l (behind_line l q 0Z 2Z) (m - 1Z) a b (o + 1Z) end
[@@decreases m]
let rec (one_firsts @ total) (l : t option list) (n : t) (last : t) (a : t list) (b : t list) (o : {o : t | 0Z <= o && same_from a b 0Z o && firsts_say l n last a o && firsts_say l n last b o}) : {u : unit | a === b} =
  firsts_say_def l n last a o; firsts_say_def l n last b o; if last < n then same_list a b else begin longer a b 0Z o; one_firsts l (n + 1Z) last a b (o + 1Z) end
[@@decreases if n <= last then last - n + 1Z else 0Z]
let (one_settlements @ total) (l : {l : t option list | 0Z <= number_at l 7Z}) (a : t list) (b : {b : t list | same_from a b 0Z 1Z && settlements_say l a && settlements_say l b}) : {u : unit | a === b} =
  settlements_say_def l a; settlements_say_def l b; let m = number_at l 7Z in longer a b 0Z 1Z; one_numbers l 8Z m a b 2Z; one_firsts l 1Z (out a 1Z) a b (2Z + m)

let rec (one_shares @ total) (l : t option list) (r : t) (a : t list) (b : t list) (o : {o : t | 0Z <= o && same_from a b 0Z o && shares_say l r a o && shares_say l r b o}) : {u : unit | a === b} =
  shares_say_def l r a o; shares_say_def l r b o;
  if number_at l 7Z <= r then same_list a b
  else begin let v = number_at l (share_behind l r 8Z (8Z + number_at l 7Z)) in (if v = gone () then () else one_nearest v 100Z (out a (o + 1Z)) (out b (o + 1Z))); longer a b 0Z o; longer a b 0Z (o + 1Z); one_shares l (r + 1Z) a b (o + 2Z) end
[@@decreases if r < number_at l 7Z then number_at l 7Z - r else 0Z]
let (one_rest @ total) (l : t option list) (a : t list) (b : {b : t list | same_from a b 0Z 1Z && rest_says l a && rest_says l b}) : {u : unit | a === b} =
  rest_says_def l a; rest_says_def l b;
  let n = number_at l 7Z in let least = number_at l 1Z in let sum = all_shares l 8Z (8Z + n) in let reason = if n = 0Z then 5Z else if is_among l (gone ()) 8Z (8Z + n) then 4Z else 0Z in
  one_quotient a b 1Z reason (1_000_000Z - sum) 100Z; one_figure a b 3Z reason (yes (sum + least < 1_000_000Z)); one_figure a b 5Z reason (yes (1_000_000Z + least < sum)); one_shares l 0Z a b 7Z

let rec (one_patterns @ total) (l : t option list) (w : t) (a : t list) (b : t list) (o : {o : t | 0Z <= o && same_from a b 0Z o && patterns_say l w a o && patterns_say l w b o}) : {u : unit | a === b} =
  patterns_say_def l w a o; patterns_say_def l w b o; if number_at l 1Z < w then same_list a b else begin one_figure a b o (yes (number_at l 6Z = 0Z)) (stresses_at l w 8Z (line_count l 6Z)); one_patterns l (w + 1Z) a b (o + 2Z) end
[@@decreases if w <= number_at l 1Z then number_at l 1Z - w + 1Z else 0Z]

let (one_side @ total) (l : t option list) (side : t) (a : t list) (b : t list) (o : {o : t | 0Z <= o && same_from a b 0Z o && side_says l side a o && side_says l side b o}) : {u : unit | same_from a b 0Z (o + 6Z)} =
  side_says_def l side a o; side_says_def l side b o; longer a b 0Z o; longer a b 0Z (o + 1Z); longer a b 0Z (o + 2Z); longer a b 0Z (o + 3Z); longer a b 0Z (o + 4Z); longer a b 0Z (o + 5Z)
let (one_records @ total) (l : t option list) (a : t list) (b : {b : t list | same_from a b 0Z 1Z && records_say l a && records_say l b}) : {u : unit | a === b} =
  records_say_def l a; records_say_def l b; one_side l 1Z a b 1Z; one_side l 2Z a b 7Z; longer a b 0Z 13Z; same_list a b

(* {1 One answer}  The count of the lines of table 1 is a number from 0 on in each line that is a question. *)

let rec (amount_0 @ total) (l : t option list) : {u : unit | 0Z <= amount l} = amount_def l; match l with [] -> () | _ :: r -> amount_0 r
let (count_up @ total) (l : {l : t option list | is_question l}) : {u : unit | number_at l 0Z = 12Z || 0Z <= number_at l 7Z} =
  is_question_def l; amount_0 l; let k = number_at l 0Z in second_def l; third_def l; behind_table_def l 6Z (numbers_in k 1Z) (bags_in k 1Z); behind_table_def l (second l) (numbers_in k 2Z) (bags_in k 2Z); behind_table_def l (third l) (numbers_in k 3Z) (bags_in k 3Z)
let (one_answer @ total) (l : {l : t option list | is_question l}) (a : {a : t list | answer_says l a}) (b : {b : t list | answer_says l b}) : {u : unit | a === b} = ghost_ (
  is_question_def l; outside_def 3Z (number_at l 0Z) 15Z; count_up l; answer_says_def l a; answer_says_def l b; same_from_def a b 0Z 0Z; longer a b 0Z 0Z; let k = number_at l 0Z in
  if k = 4Z then one_seasons l (number_at l 1Z) a b 1Z else if k = 5Z then one_villages l a b else if k = 6Z then one_mark_answer l a b else if k = 10Z then one_settlements l a b
  else if k = 11Z then one_rest l a b else if k = 12Z then one_patterns l 0Z a b 1Z else if k = 15Z then one_records l a b else one_lines l 8Z (number_at l 7Z) a b 1Z)

(* At most one reason fits, and none fits an accepted line. *)
let (one_reason @ total) (l : t option list) (v : {v : t | is_refused l v}) (w : {w : t | is_refused l w}) : {u : unit | v = w} = is_refused_def l v; is_refused_def l w
let (not_both @ total) (l : t option list) (v : {v : t | is_refused l v}) : {u : unit | not (is_accepted l)} = is_refused_def l v; is_accepted_def l
