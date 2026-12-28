(* The second statement fixes the numbers of an answer: two lists of numbers that it takes for one line are the same, and at most one reason of refusal
   fits a line. Nothing of the definition is used. *)
open Bigint
open Plain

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

let rec (one_fields @ total) (v : view) (j : t) (n : t) (a : t list) (b : t list) (o : {o : t | 0Z <= o && same_from a b 0Z o && fields_say v j n a o && fields_say v j n b o}) : {u : unit | n < j || same_from a b 0Z (o + 2Z * (n - j))} =
  fields_say_def v j n a o; fields_say_def v j n b o; if n <= j then () else begin one_figure a b o (why v j) (seen v j); one_fields v (j + 1Z) n a b (o + 2Z) end
[@@decreases if j < n then n - j else 0Z]
let rec (one_rows @ total) (l : {l : t option list | 0Z <= number_at l 1Z}) (i : t) (stop : t) (a : t list) (b : t list) (o : {o : t | 0Z <= o && same_from a b 0Z o && rows_say l i stop a o && rows_say l i stop b o}) : {u : unit | a === b} =
  rows_say_def l i stop a o; rows_say_def l i stop b o;
  if stop <= i then same_list a b else begin longer a b 0Z o; one_fields (record l i) 0Z (number_at l 1Z) a b (o + 1Z); one_rows l (i + 1Z) stop a b (o + 1Z + 2Z * number_at l 1Z) end
[@@decreases if i < stop then stop - i else 0Z]
let (one_matching @ total) (l : {l : t option list | 0Z <= number_at l 1Z}) (a : t list) (b : {b : t list | same_from a b 0Z 1Z && matching_says l a && matching_says l b}) : {u : unit | a === b} =
  matching_says_def l a; matching_says_def l b;
  let n = number_at l 6Z in let stop = 7Z + n in let absent = number_at l (second l) = 0Z in let found = with_record l 7Z stop in let all = last_ones l 7Z stop false in let some = last_ones l 7Z stop true in
  longer a b 0Z 1Z; longer a b 0Z 2Z; longer a b 0Z 3Z; one_quotient a b 4Z (if absent then 1Z else if n = 0Z then 5Z else 0Z) (1_000_000Z * found) n; longer a b 0Z 6Z; longer a b 0Z 7Z;
  one_quotient a b 8Z (if absent then 1Z else if all = 0Z then 5Z else 0Z) (1_000_000Z * some) all; longer a b 0Z 10Z; one_rows l 7Z stop a b 11Z

let (one_herd @ total) (v : view) (quiet : t) (j : t) (stop : t) (a : t list) (b : t list) (o : {o : t | 0Z <= o && same_from a b 0Z o && herd_says v quiet j stop a o && herd_says v quiet j stop b o}) : {u : unit | same_from a b 0Z (o + 2Z)} =
  herd_says_def v quiet j stop a o; herd_says_def v quiet j stop b o; one_figure a b o (why_herd v quiet j stop) (all_heads v j stop)
let rec (one_villages @ total) (l : t option list) (i : t) (stop : t) (a : t list) (b : t list) (o : {o : t | 0Z <= o && same_from a b 0Z o && villages_say l i stop a o && villages_say l i stop b o}) : {u : unit | a === b} =
  villages_say_def l i stop a o; villages_say_def l i stop b o;
  if stop <= i then same_list a b
  else begin
    let v = { l; p = second l; f = 10Z; key = number_at l i } in let q = number_at l 1Z in village_says_def v q a o; village_says_def v q b o;
    one_herd v q 0Z 2Z a b o; one_herd v q 2Z 4Z a b (o + 2Z); one_herd v q 4Z 6Z a b (o + 4Z); one_herd v q 6Z 8Z a b (o + 6Z); one_herd v q 8Z 10Z a b (o + 8Z); one_herd v q 0Z 4Z a b (o + 10Z); one_herd v q 4Z 10Z a b (o + 12Z);
    one_herd v q 0Z 10Z a b (o + 14Z); longer a b 0Z (o + 16Z); one_villages l (i + 1Z) stop a b (o + 17Z) end
[@@decreases if i < stop then stop - i else 0Z]

let (one_numbers @ total) (l : t option list) (a : t list) (b : {b : t list | same_from a b 0Z 1Z && numbers_say l a && numbers_say l b}) : {u : unit | a === b} =
  numbers_say_def l a; numbers_say_def l b;
  if number_at l 5Z = 0Z then begin one_figure a b 1Z 1Z 0Z; same_list a b end
  else begin one_figure a b 1Z 0Z (if out a 4Z = 0Z && out a 5Z = 0Z && out a 6Z = 0Z then 1Z else 0Z); longer a b 0Z 3Z; longer a b 0Z 4Z; longer a b 0Z 5Z; longer a b 0Z 6Z; longer a b 0Z 7Z; same_list a b end
let rec (one_each @ total) (l : t option list) (q : t) (n : {n : t | 0Z <= n}) (a : t list) (b : t list) (o : {o : t | 0Z <= o && same_from a b 0Z o && each_name_says l q n a o && each_name_says l q n b o}) : {u : unit | same_from a b 0Z (o + n)} =
  each_name_says_def l q n a o; each_name_says_def l q n b o; if n = 0Z then () else begin longer a b 0Z o; one_each l (behind_line l q (-1Z)) (n - 1Z) a b (o + 1Z) end
[@@decreases n]
let (one_names @ total) (l : {l : t option list | 0Z <= number_at l 6Z}) (a : t list) (b : {b : t list | same_from a b 0Z 1Z && names_say l a && names_say l b}) : {u : unit | a === b} =
  names_say_def l a; names_say_def l b; let n = number_at l 6Z in
  if number_at l (second l) = 0Z then begin one_figure a b 1Z 1Z 0Z; same_list a b end
  else begin one_figure a b 1Z 0Z (if out a (4Z + n) = 0Z then 1Z else 0Z); one_each l 7Z n a b 3Z; longer a b 0Z (3Z + n); longer a b 0Z (4Z + n); longer a b 0Z (5Z + n); same_list a b end

let (one_group @ total) (l : t option list) (g : t) (a : t list) (b : t list) (o : {o : t | 0Z <= o && same_from a b 0Z o && group_says l g a o && group_says l g b o}) : {u : unit | same_from a b 0Z (o + 14Z)} =
  group_says_def l g a o; group_says_def l g b o; let stop = 7Z + 2Z * number_at l 6Z in let gaps = number_at l 2Z in
  let s2 = added l g 2Z 7Z stop in let s8 = added l g 8Z 7Z stop in
  longer a b 0Z o; longer a b 0Z (o + 1Z); longer a b 0Z (o + 2Z); longer a b 0Z (o + 3Z); one_figure a b (o + 4Z) (why_gaps gaps s2 (added l g 4Z 7Z stop) (first_gap l g 1Z 7Z stop)) (added l g 5Z 7Z stop); longer a b 0Z (o + 6Z);
  one_quotient a b (o + 7Z) (or_else (why_gaps gaps s2 (added l g 6Z 7Z stop) (first_gap l g 2Z 7Z stop)) (if s8 = 0Z then 5Z else 0Z)) (added l g 7Z 7Z stop) s8;
  longer a b 0Z (o + 9Z); longer a b 0Z (o + 10Z); longer a b 0Z (o + 11Z); longer a b 0Z (o + 12Z); longer a b 0Z (o + 13Z)
let rec (one_groups @ total) (l : t option list) (g : t) (a : t list) (b : t list) (o : {o : t | 0Z <= o && same_from a b 0Z o && groups_say l g a o && groups_say l g b o}) : {u : unit | a === b} =
  groups_say_def l g a o; groups_say_def l g b o; let next = next_group l g 7Z (7Z + 2Z * number_at l 6Z) in if next = 0Z then same_list a b else begin one_group l next a b o; one_groups l next a b (o + 14Z) end
[@@decreases if o <= size a then size a - o else 0Z]

let rec (one_sheds @ total) (l : t option list) (w : t) (a : t list) (b : t list) (o : {o : t | 0Z <= o && same_from a b 0Z o && sheds_say l w a o && sheds_say l w b o}) : {u : unit | a === b} =
  sheds_say_def l w a o; sheds_say_def l w b o;
  if number_at l 1Z < w then same_list a b
  else begin
    shed_says_def l w a o; shed_says_def l w b o;
    let v = { l; p = 5Z; f = 2Z; key = w } in let u = { l; p = second l; f = 1Z; key = w } in let j = which_area l w in let small = seen v j <= number_at l 3Z in let reason = if why v j <> 0Z then why v j else if small then 0Z else why u 0Z in
    let label = seen u 0Z in let other = outside 0Z label 3Z in
    one_figure a b o (why v j) (seen v j); one_figure a b (o + 2Z) reason (if small || label = 2Z || other then 0Z else 1Z); one_figure a b (o + 4Z) reason (if small || label = 1Z || label = 2Z || other then 0Z else 1Z); one_sheds l (w + 1Z) a b (o + 6Z) end
[@@decreases if w <= number_at l 1Z then number_at l 1Z - w + 1Z else 0Z]

(* One height is the lowest, and one the highest. *)
let rec (not_lower @ total) (l : t option list) (i : t) (stop : t) (r : {r : t | none_lower l i stop r}) (s : {s : t | some_height l i stop s}) : {u : unit | r <= s} =
  none_lower_def l i stop r; some_height_def l i stop s; if i < stop && not (number_at l i <> gone () && 10Z * number_at l i = s) then not_lower l (i + 1Z) stop r s else ()
[@@decreases if i < stop then stop - i else 0Z]
let rec (not_higher @ total) (l : t option list) (i : t) (stop : t) (r : {r : t | none_higher l i stop r}) (s : {s : t | some_height l i stop s}) : {u : unit | s <= r} =
  none_higher_def l i stop r; some_height_def l i stop s; if i < stop && not (number_at l i <> gone () && 10Z * number_at l i = s) then not_higher l (i + 1Z) stop r s else ()
[@@decreases if i < stop then stop - i else 0Z]
let (one_heights @ total) (l : t option list) (a : t list) (b : {b : t list | same_from a b 0Z 1Z && heights_say l a && heights_say l b}) : {u : unit | a === b} =
  heights_say_def l a; heights_say_def l b; let n = line_count l 5Z in let stop = 7Z + n in let k = known_heights l 7Z stop in let reason = if number_at l 5Z = 0Z then 1Z else why_gaps (number_at l 1Z) n k 4Z in
  (if reason = 0Z then begin not_lower l 7Z stop (out a 1Z) (out b 1Z); not_lower l 7Z stop (out b 1Z) (out a 1Z); not_higher l 7Z stop (out a 3Z) (out b 3Z); not_higher l 7Z stop (out b 3Z) (out a 3Z) end else ());
  longer a b 0Z 1Z; longer a b 0Z 2Z; longer a b 0Z 3Z; longer a b 0Z 4Z; one_quotient a b 5Z reason (10Z * sum_of_heights l 7Z stop) k; longer a b 0Z 7Z; longer a b 0Z 8Z; same_list a b

(* {1 One answer} *)

(* The numbers of an accepted line that count something are not below 0. *)
let (counts_up @ total) (l : {l : t option list | is_accepted l}) : {u : unit | let k = number_at l 0Z in (k <> 3Z || 0Z <= number_at l 1Z) && (k = 3Z || k = 4Z || k = 6Z || k = 7Z || k = 8Z || k = 51Z || 0Z <= number_at l 6Z)} =
  is_accepted_def l; bad_argument_def l
let (one_answer @ total) (l : {l : t option list | is_accepted l}) (a : {a : t list | answer_says l a}) (b : {b : t list | answer_says l b}) : {u : unit | a === b} = ghost_ (
  answer_says_def l a; answer_says_def l b; counts_up l; same_from_def a b 0Z 0Z; longer a b 0Z 0Z; let k = number_at l 0Z in
  if k = 3Z then one_matching l a b else if k = 4Z then one_villages l 7Z (7Z + number_at l 6Z) a b 1Z else if k = 6Z then one_groups l 0Z a b 1Z else if k = 7Z then one_sheds l 1Z a b 1Z
  else if k = 8Z then one_heights l a b else if k = 51Z then one_numbers l a b else one_names l a b)

(* At most one reason fits, and none fits an accepted line. *)
let (one_reason @ total) (l : t option list) (v : {v : t | is_refused l v}) (w : {w : t | is_refused l w}) : {u : unit | v = w} = is_refused_def l v; is_refused_def l w
let (not_both @ total) (l : t option list) (v : {v : t | is_refused l v}) : {u : unit | not (is_accepted l)} = is_refused_def l v; is_accepted_def l
