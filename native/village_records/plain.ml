(* The rule a second time, about the words of a line and the numbers of the line that is given out for it. Nothing of the definition is used here, not its
   types either: what a number means is said by its place alone. Number 0 is the first of a line. The laws join the two.

   [l] are the words of a line of the input: a whole number, or None. [a] are the numbers of its answer, with the 0 in front. *)
open Bigint

(* {1 The numbers of a line} *)

(* What stands for a missing value. *)
let[@def transparent] gone (u : unit) : t = -1_000_000_000_000Z
let[@def] rec amount (l : t option list) : t = match l with [] -> 0Z | _ :: rest -> amount rest + 1Z
(* A word that is no whole number counts as missing, and [odd_at] tells the two apart. 0 behind the end. *)
let[@def] rec number_at (l : t option list) (i : t) : t =
  match l with [] -> 0Z | w :: rest -> if i <= 0Z then (match w with None -> gone () | Some v -> v) else number_at rest (i - 1Z)
let[@def] rec odd_at (l : t option list) (i : t) : bool = match l with [] -> false | w :: rest -> if i <= 0Z then (match w with None -> true | Some _ -> false) else odd_at rest (i - 1Z)
(* The same for an answer. *)
let[@def] rec size (a : t list) : t = match a with [] -> 0Z | _ :: rest -> size rest + 1Z
let[@def] rec out (a : t list) (i : t) : t = match a with [] -> 0Z | v :: rest -> if i <= 0Z then v else out rest (i - 1Z)
let[@def transparent] agree (a : bool) (b : bool) : bool = if a then b else not b
let[@def transparent] outside (low : t) (v : t) (high : t) : bool = v < low || high < v

(* {1 Where a table and its lines stand}  A line is [kind a b c d] at places 0 to 4, the first table from place 5 on, and the second behind it. A table is a
   0, or a 1, how many lines, and the lines. [f] is how many fields follow the key of a line, and -1 when a count follows it and then as many fields.
   A place of -1 says that the numbers are not laid out so. *)

(* The place behind the line that begins at place [p]. *)
let[@def] behind_line (l : t option list) (p : t) (f : t) : t =
  if not (f < 0Z) then (if amount l < p + 1Z + f then -1Z else p + 1Z + f)
  else
    let count = number_at l (p + 1Z) in
    if amount l <= p + 1Z || odd_at l (p + 1Z) || count < 0Z || amount l < p + 2Z + count then -1Z else p + 2Z + count
(* The place behind [m] lines of which the first begins at [p]. *)
let[@def] rec behind_lines (l : t option list) (p : t) (f : t) (m : t) : t =
  if m <= 0Z then p else let next = behind_line l p f in if next < 0Z then -1Z else behind_lines l next f (m - 1Z)
[@@decreases if m < 0Z then 0Z else m]
let[@def] behind_table (l : t option list) (p : t) (f : t) : t =
  if p < 0Z || amount l <= p || odd_at l p then -1Z
  else if number_at l p = 0Z then p + 1Z
  else if number_at l p <> 1Z || amount l <= p + 1Z || odd_at l (p + 1Z) || number_at l (p + 1Z) < 0Z then -1Z
  else behind_lines l (p + 2Z) f (number_at l (p + 1Z))
(* Where the fields of a line begin. *)
let[@def] first_field (p : t) (f : t) : t = if f < 0Z then p + 2Z else p + 1Z

let[@def] first_shape (kind : t) : t = if kind = 3Z || kind = 4Z || kind = 8Z then 0Z else if kind = 6Z || kind = 51Z then 1Z else if kind = 7Z then 2Z else -1Z
let[@def] second_shape (kind : t) : t = if kind = 8Z || kind = 51Z then 0Z else if kind = 7Z then 1Z else if kind = 6Z then 4Z else if kind = 4Z then 10Z else -1Z
let[@def] second (l : t option list) : t = behind_table l 5Z (first_shape (number_at l 0Z))
(* How many lines a table at place [p] has. *)
let[@def] line_count (l : t option list) (p : t) : t = if number_at l p = 0Z then 0Z else number_at l (p + 1Z)

(* {1 Which lines are a question} *)

(* Each number from place [i] up to and without [stop] is 0. *)
let[@def] rec only_zeros (l : t option list) (i : t) (stop : t) : bool = stop <= i || (number_at l i = 0Z && only_zeros l (i + 1Z) stop)
[@@decreases if i < stop then stop - i else 0Z]
(* Each of [m] lines from place [p] on is 1 and what stands there; or 0 without a sign, for names; or 0 or 2 and a 0, for numbers. *)
let[@def] rec entries_fine (l : t option list) (kind : t) (p : t) (f : t) (m : t) : bool =
  m <= 0Z
  || ((let key = number_at l p in
       key = 1Z || (if kind = 52Z then key = 0Z && number_at l (p + 1Z) = 0Z else (key = 0Z || key = 2Z) && only_zeros l (first_field p f) (behind_line l p f)))
    && entries_fine l kind (behind_line l p f) f (m - 1Z))
[@@decreases if m < 0Z then 0Z else m]
let[@def] table_fine (l : t option list) (kind : t) (p : t) (f : t) : bool = number_at l p = 0Z || entries_fine l kind (p + 2Z) f (number_at l (p + 1Z))
let[@def] is_question (l : t option list) : bool =
  let kind = number_at l 0Z in let v (i : t) = number_at l i in
  7Z <= amount l && not (odd_at l 0Z)
  && (kind = 3Z || kind = 4Z || kind = 6Z || kind = 7Z || kind = 8Z || kind = 51Z || kind = 52Z)
  && (kind <> 52Z || v 1Z = 0Z) && (kind = 6Z || kind = 7Z || kind = 51Z || (v 2Z = 0Z && v 3Z = 0Z)) && (kind = 51Z || v 4Z = 0Z)
  && behind_table l (second l) (second_shape kind) = amount l
  && (kind = 7Z || kind = 8Z || kind = 51Z || v 5Z = 1Z) && ((kind <> 8Z && kind <> 51Z) || v (second l) = 0Z)
  && ((kind <> 51Z && kind <> 52Z) || (table_fine l kind 5Z (first_shape kind) && table_fine l kind (second l) (second_shape kind)))

(* {1 Texts}  The signs of a text stand from place [i] up to and without [stop]. Neither text is cleaned: the two are compared sign by sign. *)

let[@def] is_gap (c : t) : bool = c = 32Z || c = 45Z || c = 95Z || c = 13Z || (9Z <= c && c <= 10Z)
(* The same sign, or a capital and its small letter. *)
let[@def] is_sign (c : t) (d : t) : bool = c = d || (65Z <= c && c <= 90Z && d - c = 32Z) || (65Z <= d && d <= 90Z && c - d = 32Z)
(* The first place from [i] on that has no gap. *)
let[@def] rec past_gaps (l : t option list) (i : t) (stop : t) : {r : t | i <= r} = if i < stop && is_gap (number_at l i) then past_gaps l (i + 1Z) stop else i
[@@decreases if i < stop then stop - i else 0Z]
(* Both texts have the same signs in the same order, and where a gap stands between two signs of one, one stands between those of the other. How long a gap is,
   and gaps at the ends, say nothing. [inside]: a sign stands in front. *)
let[@def] rec alike (l : t option list) (i : t) (stop : t) (k : t) (last : t) (inside : bool) : bool =
  let x = past_gaps l i stop in let y = past_gaps l k last in
  if stop <= x || last <= y then stop <= x && last <= y
  else (not inside || agree (i < x) (k < y)) && is_sign (number_at l x) (number_at l y) && alike l (x + 1Z) stop (y + 1Z) last true
[@@decreases if i < stop then stop - i else 0Z]
(* The sign, or the small letter for a capital, is [d]. *)
let[@def] is_small (c : t) (d : t) : bool = if 65Z <= c && c <= 90Z then c - 65Z = d - 97Z else c = d
(* The text is [name], which has small letters and single spaces. [state]: 0 before the first sign, 1 behind a sign, 2 in a gap behind a sign. A gap stands for
   one space of the name, and at the ends for nothing. *)
let[@def] rec reads (l : t option list) (i : t) (stop : t) (name : t list) (state : t) : bool =
  if stop <= i then (match name with [] -> true | _ -> false)
  else
    let c = number_at l i in
    if is_gap c then reads l (i + 1Z) stop name (if state = 0Z then 0Z else 2Z)
    else
      match name with
      | [] -> false
      | d :: rest -> if state = 2Z then (d = 32Z && (match rest with [] -> false | e :: rest -> is_small c e && reads l (i + 1Z) stop rest 1Z)) else is_small c d && reads l (i + 1Z) stop rest 1Z
[@@decreases if i < stop then stop - i else 0Z]
(* The words no data. The letters n, o, d, a, t and a are the 14th, 15th, 4th, 1st, 20th and 1st. *)
let[@def] no_data_ (u : unit) : t list = [ 96Z + 14Z; 96Z + 15Z; 32Z; 96Z + 4Z; 96Z + 1Z; 96Z + 20Z; 96Z + 1Z ]
let[@def] says_nothing (l : t option list) (i : t) (stop : t) : bool = reads l i stop [] 0Z || reads l i stop (no_data_ ()) 0Z

(* The line at place [p] is the entry of a column of names, or an allowed name: 1, how many signs, and the signs. *)
let[@def] nameless (l : t option list) (p : t) : bool = number_at l p = 0Z || says_nothing l (p + 2Z) (behind_line l p (-1Z))
let[@def] same_name (l : t option list) (p : t) (q : t) : bool = alike l (p + 2Z) (behind_line l p (-1Z)) (q + 2Z) (behind_line l q (-1Z)) false
(* Of [m] lines from place [q] on, some has the name of the line at place [p]. *)
let[@def] rec name_among (l : t option list) (p : t) (q : t) (m : t) : bool = 0Z < m && (same_name l p q || name_among l p (behind_line l q (-1Z)) (m - 1Z))
[@@decreases if m < 0Z then 0Z else m]

(* {1 Why a question is refused}  Each reason alone: 11 Argument, 12 Size, 13 Range. *)

(* {2 Argument} *)

(* Some of the numbers at the places from [i] up to and without [stop] is outside. *)
let[@def] rec some_outside (l : t option list) (i : t) (stop : t) (low : t) (high : t) : bool = i < stop && (outside low (number_at l i) high || some_outside l (i + 1Z) stop low high)
[@@decreases if i < stop then stop - i else 0Z]
let[@def] rec some_odd_word (l : t option list) (i : t) (stop : t) : bool = i < stop && (odd_at l i || some_odd_word l (i + 1Z) stop)
[@@decreases if i < stop then stop - i else 0Z]
(* Of [m] names from place [p] on one has a sign that is no whole number, is missing, or stands once more behind. *)
let[@def] rec bad_names (l : t option list) (p : t) (m : t) : bool =
  0Z < m && (let next = behind_line l p (-1Z) in some_odd_word l p next || nameless l p || name_among l p next (m - 1Z) || bad_names l next (m - 1Z))
[@@decreases if m < 0Z then 0Z else m]
(* No limit is 0 and 0, a limit is 1 and a number. *)
let[@def] bad_limit (has : t) (v : t) : bool = if has = 0Z then v <> 0Z else has <> 1Z || outside (-1_000_000_000_000_000_000Z) v 1_000_000_000_000_000_000Z
let[@def] not_named (v : t) : bool = v <> 0Z && v <> 1Z
let[@def] bad_argument (l : t option list) : bool =
  let kind = number_at l 0Z in let v (i : t) = number_at l i in
  some_odd_word l 1Z 5Z
  || (if kind = 3Z then v 1Z <= -1Z || 1_001Z <= v 1Z
      else if kind = 4Z then not_named (v 1Z) || some_outside l 7Z (second l) 1Z 1_000_000_000Z
      else if kind = 6Z then not_named (v 1Z) || not_named (v 2Z) || not_named (v 3Z)
      else if kind = 7Z then v 1Z <= 0Z || 100_001Z <= v 1Z || v 2Z <= -1Z || 4Z <= v 2Z || outside 0Z (v 3Z) 100_000_000_000_000Z
      else if kind = 8Z then not_named (v 1Z)
      else if kind = 51Z then bad_limit (v 1Z) (v 2Z) || bad_limit (v 3Z) (v 4Z) || (v 1Z = 1Z && v 3Z = 1Z && v 4Z < v 2Z)
      else v 6Z <= 0Z || 101Z <= v 6Z || bad_names l 7Z (v 6Z))

(* {2 Size} *)

(* Of [m] lines from place [p] on some has less than [low] or more than [high] fields. *)
let[@def] rec some_uneven (l : t option list) (p : t) (m : t) (low : t) (high : t) : bool = 0Z < m && (outside low (number_at l (p + 1Z)) high || some_uneven l (behind_line l p (-1Z)) (m - 1Z) low high)
[@@decreases if m < 0Z then 0Z else m]
let[@def] bad_size (l : t option list) : bool =
  let kind = number_at l 0Z in let e = second l in let m = line_count l e in
  10_000_001Z <= m
  || (kind <> 4Z && kind <> 52Z && (if kind = 8Z then 1_000_000_001Z else 10_000_001Z) <= line_count l 5Z)
  || (kind = 3Z && some_uneven l (e + 2Z) m (number_at l 1Z) (number_at l 1Z))
  || (kind = 52Z && (some_uneven l 7Z (number_at l 6Z) 0Z 1_000Z || some_uneven l (e + 2Z) m 0Z 1_000Z))

(* {2 Range} *)

(* What may stand in the key of a line, and what in its field [j], the first is 0. *)
let[@def] key_fits (kind : t) (is_second : bool) (v : t) : bool =
  if kind = 52Z || ((kind = 4Z || kind = 51Z) && not is_second) then true
  else if is_second || kind = 7Z then not (outside 1Z v 1_000_000_000Z)
  else v = gone () || (if kind = 8Z then not (outside (-100_000Z) v 1_000_000Z) else not (outside (-1_000_000_000Z) v 1_000_000_000Z))
let[@def] field_fits (kind : t) (is_second : bool) (j : t) (v : t) : bool =
  v = gone () || kind = 52Z || kind = 8Z
  || (if kind = 4Z then not (outside 0Z v 10_000_000Z)
      else if kind = 6Z then
        (if not is_second then not (outside 1Z v 1_000_000_000Z) else if j = 1Z then not (outside 0Z v 1_000_000Z) else if j = 0Z || j = 2Z then not (outside 0Z v 100_000_000Z) else v = 1Z || v = 2Z || v = 3Z)
      else if kind = 7Z then (if is_second then v = 0Z || v = 1Z || v = 2Z || v = 3Z else not (outside 0Z v 100_000_000_000_000Z))
      else not (outside (-1_000_000_000_000_000_000Z) v 1_000_000_000_000_000_000Z))
(* The numbers from [i] up to and without [stop] are the fields from [j] on. *)
let[@def] rec some_misfit (l : t option list) (i : t) (stop : t) (kind : t) (is_second : bool) (j : t) : bool =
  i < stop && (not (field_fits kind is_second j (number_at l i)) || some_misfit l (i + 1Z) stop kind is_second (j + 1Z))
[@@decreases if i < stop then stop - i else 0Z]
let[@def] rec bad_lines (l : t option list) (p : t) (f : t) (m : t) (kind : t) (is_second : bool) : bool =
  0Z < m
  && (let next = behind_line l p f in
      some_odd_word l p next || not (key_fits kind is_second (number_at l p)) || some_misfit l (first_field p f) next kind is_second 0Z || bad_lines l next f (m - 1Z) kind is_second)
[@@decreases if m < 0Z then 0Z else m]
let[@def] bad_range (l : t option list) : bool =
  let kind = number_at l 0Z in let e = second l in
  bad_lines l 7Z (first_shape kind) (line_count l 5Z) kind false || bad_lines l (e + 2Z) (second_shape kind) (line_count l e) kind true

(* {2 The first reason} *)

let[@def] is_refused (l : t option list) (why : t) : bool =
  (why = 11Z && bad_argument l) || (why = 12Z && bad_size l && not (bad_argument l)) || (why = 13Z && bad_range l && not (bad_size l) && not (bad_argument l))
let[@def] is_accepted (l : t option list) : bool = not (bad_argument l || bad_size l || bad_range l)

(* {1 Cells}  A table that begins at place [p] of the line, seen from one number. *)

type view = { l : t option list; p : t; f : t; key : t }
(* The place of the last line with the key among [m] lines from place [p] on, -1 when there is none. *)
let[@def] rec last_line (l : t option list) (p : t) (f : t) (m : t) (key : t) : t =
  if m <= 0Z then -1Z else let later = last_line l (behind_line l p f) f (m - 1Z) key in if 0Z <= later then later else if number_at l p = key then p else -1Z
[@@decreases if m < 0Z then 0Z else m]
let[@def] home (v : view) : t = last_line v.l (v.p + 2Z) v.f (number_at v.l (v.p + 1Z)) v.key
(* Some of [m] lines from place [p] on has the key and in field [j] another number than [x]. *)
let[@def] rec some_other (l : t option list) (p : t) (f : t) (m : t) (key : t) (j : t) (x : t) : bool =
  0Z < m && ((number_at l p = key && number_at l (first_field p f + j) <> x) || some_other l (behind_line l p f) f (m - 1Z) key j x)
[@@decreases if m < 0Z then 0Z else m]
let[@def] seen (v : view) (j : t) : t = number_at v.l (first_field (home v) v.f + j)
(* Whether the number is matched: 0, or 1 no layer, 7 no number, 2 no line. *)
let[@def] match_ (v : view) : t = if number_at v.l v.p = 0Z then 1Z else if v.key <= 0Z then 7Z else if home v < 0Z then 2Z else 0Z
(* The reason of a cell: these, 3 differ, 4 blank, and 0 known; then the value is [seen]. *)
let[@def] why (v : view) (j : t) : t =
  if match_ v <> 0Z then match_ v
  else if some_other v.l (v.p + 2Z) v.f (number_at v.l (v.p + 1Z)) v.key j (seen v j) then 3Z
  else if seen v j = gone () then 4Z
  else 0Z

(* {1 Figures of the answer}  A value at place [o] and its reason behind it. *)

let[@def] is_figure (a : t list) (o : t) (reason : t) (v : t) : bool = out a (o + 1Z) = reason && out a o = (if reason = 0Z then v else gone ())
(* [r] is the whole number nearest to p / q, a half up: p / q - 1/2 < r <= p / q + 1/2. *)
let[@def] is_nearest (p : t) (q : t) (r : t) : bool = 2Z * p - q < 2Z * (r * q) && 2Z * (r * q) <= 2Z * p + q
let[@def] is_quotient (a : t list) (o : t) (reason : t) (p : t) (q : t) : bool = out a (o + 1Z) = reason && (if reason = 0Z then is_nearest p q (out a o) else out a o = gone ())
let[@def transparent] or_else (r : t) (s : t) : t = if r = 0Z then s else r
(* Why a figure over [n] places is missing of which [k] are known, when [first] is the reason of the first missing one. [gaps] is 1 for skip. *)
let[@def transparent] why_gaps (gaps : t) (n : t) (k : t) (first : t) : t = if n = 0Z then 5Z else if k = n || (gaps = 1Z && 1Z <= k) then 0Z else first

(* {1 Section 3}  [3 F 0 0 0], the rows, a number each, and the records. The answer has: 1 rows, 2 without a number, 3 matched, 4 and 5 coverage, 6 villages,
   7 matched, 8 and 9 coverage, 10 keys in no row, and from 11 on for each row its state and [F] figures. *)

let[@def] record (l : t option list) (i : t) : view = { l; p = second l; f = -1Z; key = number_at l i }
let[@def] rec comes_again (l : t option list) (v : t) (i : t) (stop : t) : bool = i < stop && (number_at l i = v || comes_again l v (i + 1Z) stop)
[@@decreases if i < stop then stop - i else 0Z]
(* Of the rows from place [i] up to [stop]: how many have no number, how many are matched, and how many of those that do not come again have a number, and are
   matched. *)
let[@def] rec no_number (l : t option list) (i : t) (stop : t) : t = if stop <= i then 0Z else no_number l (i + 1Z) stop + (if number_at l i <= 0Z then 1Z else 0Z)
[@@decreases if i < stop then stop - i else 0Z]
let[@def] rec with_record (l : t option list) (i : t) (stop : t) : t = if stop <= i then 0Z else with_record l (i + 1Z) stop + (if match_ (record l i) = 0Z then 1Z else 0Z)
[@@decreases if i < stop then stop - i else 0Z]
let[@def] rec last_ones (l : t option list) (i : t) (stop : t) (only_matched : bool) : t =
  if stop <= i then 0Z
  else last_ones l (i + 1Z) stop only_matched + (if number_at l i <= 0Z || comes_again l (number_at l i) (i + 1Z) stop || (only_matched && match_ (record l i) <> 0Z) then 0Z else 1Z)
[@@decreases if i < stop then stop - i else 0Z]
(* Of [m] records from place [p] on: how many have a key that no later one has and no row. *)
let[@def] rec in_no_row (l : t option list) (p : t) (m : t) : t =
  if m <= 0Z then 0Z
  else let next = behind_line l p (-1Z) in in_no_row l next (m - 1Z) + (if last_line l next (-1Z) (m - 1Z) (number_at l p) < 0Z && not (comes_again l (number_at l p) 7Z (7Z + number_at l 6Z)) then 1Z else 0Z)
[@@decreases if m < 0Z then 0Z else m]
let[@def] rec fields_say (v : view) (j : t) (n : t) (a : t list) (o : t) : bool = n <= j || (is_figure a o (why v j) (seen v j) && fields_say v (j + 1Z) n a (o + 2Z))
[@@decreases if j < n then n - j else 0Z]
let[@def] rec rows_say (l : t option list) (i : t) (stop : t) (a : t list) (o : t) : bool =
  if stop <= i then size a = o
  else out a o = match_ (record l i) && fields_say (record l i) 0Z (number_at l 1Z) a (o + 1Z) && rows_say l (i + 1Z) stop a (o + 1Z + 2Z * number_at l 1Z)
[@@decreases if i < stop then stop - i else 0Z]
let[@def] matching_says (l : t option list) (a : t list) : bool =
  let n = number_at l 6Z in let stop = 7Z + n in let e = second l in let absent = number_at l e = 0Z in
  let why_not (whole : t) = if absent then 1Z else if whole = 0Z then 5Z else 0Z in
  let found = with_record l 7Z stop in let all = last_ones l 7Z stop false in let some = last_ones l 7Z stop true in
  out a 1Z = n && out a 2Z = no_number l 7Z stop && out a 3Z = found && is_quotient a 4Z (why_not n) (1_000_000Z * found) n
  && out a 6Z = all && out a 7Z = some && is_quotient a 8Z (why_not all) (1_000_000Z * some) all && out a 10Z = in_no_row l (e + 2Z) (line_count l e)
  && rows_say l 7Z stop a 11Z

(* {1 Section 4}  [4 quiet 0 0 0], the villages that are asked for, and the counts: male and female cattle, buffalo, sheep, goats, pigs. *)

(* A count with [quiet]: its reason, and what it adds. *)
let[@def] why_heads (v : view) (quiet : t) (j : t) : t = if quiet = 1Z && why v j = 4Z then 0Z else why v j
let[@def] heads (v : view) (j : t) : t = if why v j = 0Z then seen v j else 0Z
(* The first missing of the counts from [j] up to and without [stop], and their sum. *)
let[@def] rec why_herd (v : view) (quiet : t) (j : t) (stop : t) : t = if stop <= j then 0Z else or_else (why_heads v quiet j) (why_herd v quiet (j + 1Z) stop)
[@@decreases if j < stop then stop - j else 0Z]
let[@def] rec all_heads (v : view) (j : t) (stop : t) : t = if stop <= j then 0Z else all_heads v (j + 1Z) stop + heads v j
[@@decreases if j < stop then stop - j else 0Z]
let[@def] rec known_counts (v : view) (j : t) (stop : t) : t = if stop <= j then 0Z else known_counts v (j + 1Z) stop + (if why v j = 0Z then 1Z else 0Z)
[@@decreases if j < stop then stop - j else 0Z]
let[@def] herd_says (v : view) (quiet : t) (j : t) (stop : t) (a : t list) (o : t) : bool = is_figure a o (why_herd v quiet j stop) (all_heads v j stop)
let[@def] village_says (v : view) (quiet : t) (a : t list) (o : t) : bool =
  herd_says v quiet 0Z 2Z a o && herd_says v quiet 2Z 4Z a (o + 2Z) && herd_says v quiet 4Z 6Z a (o + 4Z) && herd_says v quiet 6Z 8Z a (o + 6Z) && herd_says v quiet 8Z 10Z a (o + 8Z)
  && herd_says v quiet 0Z 4Z a (o + 10Z) && herd_says v quiet 4Z 10Z a (o + 12Z) && herd_says v quiet 0Z 10Z a (o + 14Z) && out a (o + 16Z) = known_counts v 0Z 10Z
let[@def] rec villages_say (l : t option list) (i : t) (stop : t) (a : t list) (o : t) : bool =
  if stop <= i then size a = o else village_says { l; p = second l; f = 10Z; key = number_at l i } (number_at l 1Z) a o && villages_say l (i + 1Z) stop a (o + 17Z)
[@@decreases if i < stop then stop - i else 0Z]

(* {1 Section 5, numbers}  [51 (0 0 or 1 lo) (0 0 or 1 hi)] and the column, two numbers for each entry. *)

let[@def] too_low (l : t option list) (i : t) : bool = number_at l i = 1Z && number_at l 1Z = 1Z && number_at l (i + 1Z) < number_at l 2Z
let[@def] too_high (l : t option list) (i : t) : bool = number_at l i = 1Z && number_at l 3Z = 1Z && number_at l 4Z < number_at l (i + 1Z)
(* How many of the entries from place [i] on are such: [what] is 0 for a missing one, 2 for no number, 3 for below and 4 for above. *)
let[@def] is_such (l : t option list) (what : t) (i : t) : bool = if what = 3Z then too_low l i else if what = 4Z then too_high l i else number_at l i = what
let[@def] rec such (l : t option list) (what : t) (i : t) (stop : t) : t = if stop <= i then 0Z else such l what (i + 2Z) stop + (if is_such l what i then 1Z else 0Z)
[@@decreases if i < stop then stop - i else 0Z]
let[@def] is_wrong (l : t option list) (i : t) : bool = number_at l i = 2Z || too_low l i || too_high l i
(* The entry at place [i] is the [k]-th. Which one is the first wrong one, 0 for none. *)
let[@def] rec first_wrong (l : t option list) (i : t) (stop : t) (k : t) : t = if stop <= i then 0Z else if is_wrong l i then k else first_wrong l (i + 2Z) stop (k + 1Z)
[@@decreases if i < stop then stop - i else 0Z]
let[@def] numbers_say (l : t option list) (a : t list) : bool =
  let stop = 7Z + 2Z * number_at l 6Z in
  if number_at l 5Z = 0Z then size a = 3Z && is_figure a 1Z 1Z 0Z
  else
    size a = 8Z && out a 3Z = such l 0Z 7Z stop && out a 4Z = such l 2Z 7Z stop && out a 5Z = such l 3Z 7Z stop && out a 6Z = such l 4Z 7Z stop && out a 7Z = first_wrong l 7Z stop 1Z
    && is_figure a 1Z 0Z (if out a 4Z = 0Z && out a 5Z = 0Z && out a 6Z = 0Z then 1Z else 0Z)

(* {1 Section 5, names}  [52 0 0 0 0], the allowed names, and the column. *)

(* Of [m] entries from place [p] on: how many are missing, how many have the name at place [q], and how many are there and have none of the [n] names. *)
let[@def] rec how_nameless (l : t option list) (p : t) (m : t) : t = if m <= 0Z then 0Z else how_nameless l (behind_line l p (-1Z)) (m - 1Z) + (if nameless l p then 1Z else 0Z)
[@@decreases if m < 0Z then 0Z else m]
let[@def] rec how_named (l : t option list) (q : t) (p : t) (m : t) : t = if m <= 0Z then 0Z else how_named l q (behind_line l p (-1Z)) (m - 1Z) + (if not (nameless l p) && same_name l p q then 1Z else 0Z)
[@@decreases if m < 0Z then 0Z else m]
let[@def] is_stray (l : t option list) (n : t) (p : t) : bool = not (nameless l p || name_among l p 7Z n)
let[@def] rec strays (l : t option list) (n : t) (p : t) (m : t) : t = if m <= 0Z then 0Z else strays l n (behind_line l p (-1Z)) (m - 1Z) + (if is_stray l n p then 1Z else 0Z)
[@@decreases if m < 0Z then 0Z else m]
let[@def] rec first_stray (l : t option list) (n : t) (p : t) (m : t) (k : t) : t = if m <= 0Z then 0Z else if is_stray l n p then k else first_stray l n (behind_line l p (-1Z)) (m - 1Z) (k + 1Z)
[@@decreases if m < 0Z then 0Z else m]
(* The names from place [q] on have their numbers from place [o] on. *)
let[@def] rec each_name_says (l : t option list) (q : t) (n : t) (a : t list) (o : t) : bool =
  n <= 0Z || (out a o = how_named l q (second l + 2Z) (line_count l (second l)) && each_name_says l (behind_line l q (-1Z)) (n - 1Z) a (o + 1Z))
[@@decreases if n < 0Z then 0Z else n]
let[@def] names_say (l : t option list) (a : t list) : bool =
  let e = second l in let m = line_count l e in let n = number_at l 6Z in
  if number_at l e = 0Z then size a = 3Z && is_figure a 1Z 1Z 0Z
  else
    size a = 6Z + n && each_name_says l 7Z n a 3Z && out a (3Z + n) = how_nameless l (e + 2Z) m && out a (4Z + n) = strays l n (e + 2Z) m && out a (5Z + n) = first_stray l n (e + 2Z) m 1Z
    && is_figure a 1Z 0Z (if out a (4Z + n) = 0Z then 1Z else 0Z)

(* {1 Section 6}  [6 repeat gaps weigh 0], the rows, a village and its group each, and the records: a, x, p and c. *)

let[@def] facts (l : t option list) (i : t) : view = { l; p = second l; f = 4Z; key = number_at l i }
(* Some row in front of place [i] has this village and this group. *)
let[@def] rec earlier (l : t option list) (v : t) (g : t) (i : t) : bool = 9Z <= i && ((number_at l (i - 2Z) = v && number_at l (i - 1Z) = g) || earlier l v g (i - 2Z))
[@@decreases if 9Z <= i then i else 0Z]
(* The row at place [i] is a place of group [g]: with once, a village that came before is left out. *)
let[@def] is_place (l : t option list) (g : t) (i : t) : bool = number_at l (i + 1Z) = g && (number_at l 1Z = 1Z || number_at l i <= 0Z || not (earlier l (number_at l i) g i))
(* What is added up or counted for a group: 1 its animals; 2 the index, by the people when [weigh] is 1. The reason of a place, and what it adds. *)
let[@def] why_place (l : t option list) (what : t) (i : t) : t =
  let v = facts l i in if what = 1Z then why v 0Z else if number_at l 3Z = 1Z then or_else (why v 1Z) (why v 2Z) else why v 1Z
let[@def] adds (l : t option list) (what : t) (i : t) : t =
  let v = facts l i in if what = 1Z then seen v 0Z else if number_at l 3Z = 1Z then seen v 1Z * seen v 2Z else seen v 1Z
(* What the row at place [i] adds to number [n] of group [g]: 1 its rows, 2 its places, 3 those that are matched, 4 and 5 the known animals and their sum, 6 and
   7 the same of the index, 8 the divisor of the mean, 9, 10 and 11 the classes 1, 2 and 3, and 12 the places without one. *)
let[@def] share (l : t option list) (g : t) (n : t) (i : t) : t =
  let v = facts l i in let one (b : bool) = if b then 1Z else 0Z in
  if n = 1Z then one (number_at l (i + 1Z) = g)
  else if not (is_place l g i) then 0Z
  else if n = 2Z then 1Z
  else if n = 3Z then one (match_ v = 0Z)
  else if n = 4Z then one (why_place l 1Z i = 0Z)
  else if n = 5Z then (if why_place l 1Z i = 0Z then adds l 1Z i else 0Z)
  else if n = 6Z then one (why_place l 2Z i = 0Z)
  else if n = 7Z then (if why_place l 2Z i = 0Z then adds l 2Z i else 0Z)
  else if n = 8Z then (if why_place l 2Z i = 0Z then (if number_at l 3Z = 1Z then seen v 2Z else 1Z) else 0Z)
  else if n = 12Z then one (why v 3Z <> 0Z)
  else one (why v 3Z = 0Z && seen v 3Z = n - 8Z)
let[@def] rec added (l : t option list) (g : t) (n : t) (i : t) (stop : t) : t = if stop <= i then 0Z else added l g n (i + 2Z) stop + share l g n i
[@@decreases if i < stop then stop - i else 0Z]
(* The reason of the first missing place of the group. *)
let[@def] rec first_gap (l : t option list) (g : t) (what : t) (i : t) (stop : t) : t =
  if stop <= i then 0Z else if is_place l g i && why_place l what i <> 0Z then why_place l what i else first_gap l g what (i + 2Z) stop
[@@decreases if i < stop then stop - i else 0Z]
let[@def] group_says (l : t option list) (g : t) (a : t list) (o : t) : bool =
  let stop = 7Z + 2Z * number_at l 6Z in let gaps = number_at l 2Z in let sum (n : t) = added l g n 7Z stop in
  let why_mean = why_gaps gaps (sum 2Z) (sum 6Z) (first_gap l g 2Z 7Z stop) in
  out a o = g && out a (o + 1Z) = sum 1Z && out a (o + 2Z) = sum 2Z && out a (o + 3Z) = sum 3Z
  && is_figure a (o + 4Z) (why_gaps gaps (sum 2Z) (sum 4Z) (first_gap l g 1Z 7Z stop)) (sum 5Z) && out a (o + 6Z) = sum 4Z
  && is_quotient a (o + 7Z) (or_else why_mean (if sum 8Z = 0Z then 5Z else 0Z)) (sum 7Z) (sum 8Z) && out a (o + 9Z) = sum 6Z
  && out a (o + 10Z) = sum 9Z && out a (o + 11Z) = sum 10Z && out a (o + 12Z) = sum 11Z && out a (o + 13Z) = sum 12Z

(* The group that comes behind [g]: the smallest larger one of the rows from place [i] on, else M when a row has it, else 0. Behind M there is none, and all
   are behind 0. *)
let[@def] rec next_group (l : t option list) (g : t) (i : t) (stop : t) : t =
  if stop <= i || g = gone () then 0Z
  else
    let h = number_at l (i + 1Z) in let other = next_group l g (i + 2Z) stop in
    if h = gone () then (if other = 0Z then h else other) else if h <= g then other else if other = 0Z || other = gone () || h < other then h else other
[@@decreases if i < stop then stop - i else 0Z]
(* The groups behind [g] have their numbers from place [o] on, the smallest first. *)
let[@def] rec groups_say (l : t option list) (g : t) (a : t list) (o : t) : bool =
  let next = next_group l g 7Z (7Z + 2Z * number_at l 6Z) in
  if next = 0Z then size a = o else o + 14Z <= size a && group_says l next a o && groups_say l next a (o + 14Z)
[@@decreases if o <= size a then size a - o else 0Z]

(* {1 Section 7}  [7 W from least 0], the areas: own and shape, and the terrain: label. *)

(* Some watershed from [w] to [last] has a known own area. *)
let[@def] rec own_known (l : t option list) (w : t) (last : t) : bool = w <= last && (why { l; p = 5Z; f = 2Z; key = w } 0Z = 0Z || own_known l (w + 1Z) last)
[@@decreases if w <= last then last - w + 1Z else 0Z]
(* Which of the two areas counts for watershed [w]: 0 own, 1 shape. *)
let[@def] which_area (l : t option list) (w : t) : t =
  let from = number_at l 2Z in
  if from = 2Z then (if why { l; p = 5Z; f = 2Z; key = w } 0Z = 0Z then 0Z else 1Z) else if from = 3Z then (if own_known l 1Z (number_at l 1Z) then 0Z else 1Z) else from
let[@def] shed_says (l : t option list) (w : t) (a : t list) (o : t) : bool =
  let v = { l; p = 5Z; f = 2Z; key = w } in let u = { l; p = second l; f = 1Z; key = w } in let j = which_area l w in
  let small = seen v j <= number_at l 3Z in let reason = if why v j <> 0Z then why v j else if small then 0Z else why u 0Z in let label = seen u 0Z in
  let other = outside 0Z label 3Z in
  is_figure a o (why v j) (seen v j) && is_figure a (o + 2Z) reason (if small || label = 2Z || other then 0Z else 1Z) && is_figure a (o + 4Z) reason (if small || label = 1Z || label = 2Z || other then 0Z else 1Z)
let[@def] rec sheds_say (l : t option list) (w : t) (a : t list) (o : t) : bool = if number_at l 1Z < w then size a = o else shed_says l w a o && sheds_say l (w + 1Z) a (o + 6Z)
[@@decreases if w <= number_at l 1Z then number_at l 1Z - w + 1Z else 0Z]

(* {1 Section 8}  [8 gaps 0 0 0] and the heights, one after the other. *)

let[@def] rec known_heights (l : t option list) (i : t) (stop : t) : t = if stop <= i then 0Z else known_heights l (i + 1Z) stop + (if number_at l i = gone () then 0Z else 1Z)
[@@decreases if i < stop then stop - i else 0Z]
let[@def] rec sum_of_heights (l : t option list) (i : t) (stop : t) : t = if stop <= i then 0Z else sum_of_heights l (i + 1Z) stop + (if number_at l i = gone () then 0Z else number_at l i)
[@@decreases if i < stop then stop - i else 0Z]
(* Ten times some known height is [r], and no known height is lower, and higher. *)
let[@def] rec some_height (l : t option list) (i : t) (stop : t) (r : t) : bool = i < stop && ((number_at l i <> gone () && 10Z * number_at l i = r) || some_height l (i + 1Z) stop r)
[@@decreases if i < stop then stop - i else 0Z]
let[@def] rec none_lower (l : t option list) (i : t) (stop : t) (r : t) : bool = stop <= i || ((number_at l i = gone () || r <= 10Z * number_at l i) && none_lower l (i + 1Z) stop r)
[@@decreases if i < stop then stop - i else 0Z]
let[@def] rec none_higher (l : t option list) (i : t) (stop : t) (r : t) : bool = stop <= i || ((number_at l i = gone () || 10Z * number_at l i <= r) && none_higher l (i + 1Z) stop r)
[@@decreases if i < stop then stop - i else 0Z]
let[@def] heights_say (l : t option list) (a : t list) : bool =
  let n = line_count l 5Z in let stop = 7Z + n in let k = known_heights l 7Z stop in
  let reason = if number_at l 5Z = 0Z then 1Z else why_gaps (number_at l 1Z) n k 4Z in
  size a = 9Z && out a 2Z = reason && out a 4Z = reason
  && (if reason = 0Z then some_height l 7Z stop (out a 1Z) && none_lower l 7Z stop (out a 1Z) && some_height l 7Z stop (out a 3Z) && none_higher l 7Z stop (out a 3Z) else out a 1Z = gone () && out a 3Z = gone ())
  && is_quotient a 5Z reason (10Z * sum_of_heights l 7Z stop) k && out a 7Z = (if number_at l 5Z = 0Z then 0Z else k) && out a 8Z = n

(* {1 The answer} *)

(* [a] are the numbers of the answer to an accepted line. *)
let[@def] answer_says (l : t option list) (a : t list) : bool =
  let kind = number_at l 0Z in
  out a 0Z = 0Z
  && (if kind = 3Z then matching_says l a else if kind = 4Z then villages_say l 7Z (7Z + number_at l 6Z) a 1Z else if kind = 6Z then groups_say l 0Z a 1Z
      else if kind = 7Z then sheds_say l 1Z a 1Z else if kind = 8Z then heights_say l a else if kind = 51Z then numbers_say l a else names_say l a)
