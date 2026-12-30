(* Section 8 of the rule, entry 319: the villages of the marked watersheds. Definition.

   A question is [8 319 by op limit gaps unknown absent W F] and three tables: the villages that are asked for, a number each; the lists, a watershed and a bag; and
   the data, a key and F times two numbers, a value and 0, or M and 4. With [by] = villages the key is a village and F is 1. *)
open Bigint
open Cell_spec
open Question_spec
open Ask_spec

(* {1 Data and lists} *)

(* Number [j] of a key, the first is 0. Two lines differ when the value or the reason does. An amount can be the number that stands for M elsewhere, so it is the
   reason that says whether a value is there. *)
let[@def] datum (data : layer) (k : t) (j : t) : figure =
  let r = cell data k (2Z * j + 2Z) in let c = cell data k (2Z * j + 1Z) in
  if r.why <> 0Z then missing r.why else if r.v <> 0Z then missing 4Z else if c.why = 3Z then missing 3Z else known (if c.why = 4Z then m () else c.v)
let[@def] rec data_from (data : layer) (k : t) (j : t) (n : t) : figure list = if j < n then datum data k j :: data_from data k (j + 1Z) n else []
[@@decreases if j < n then n - j else 0Z]
(* Why a list is missing, 0 when it is known. *)
let[@def] list_reason (lists : layer) (w : t) : t =
  match lists with Absent -> 1Z | Lines l -> (match bags_found w l with [] -> 2Z | b :: rest -> if not (all_same_bags b rest) then 3Z else match b with Blank -> 4Z | Full _ -> 0Z)
let[@def] villages_in (lists : layer) (w : t) : t list = match bag_cell lists w with Blank -> [] | Full l -> l

(* {1 Step 1, the mark of a watershed} *)

(* [op]: 1 =, 2 <>, 3 >, 4 <, 5 >= and 6 <=. *)
let[@def] holds (op : t) (x : t) (y : t) : bool = if op = 1Z then x = y else if op = 2Z then x <> y else if op = 3Z then x > y else if op = 4Z then x < y else if op = 5Z then x >= y else x <= y
let[@def] test (op : t) (limit : t) (c : figure) : figure = over c.why (one_if (holds op c.v limit))
(* The tests of the villages of a list. One that comes twice has its test twice, which changes no mark. *)
let[@def] rec tests (op : t) (limit : t) (data : layer) (l : t list) : figure list =
  match l with [] -> [] | v :: rest -> if 1Z <= v then test op limit (datum data v 0Z) :: tests op limit data rest else tests op limit data rest
let[@def] rec some_one (l : figure list) : bool = match l with [] -> false | c :: rest -> (c.why = 0Z && c.v = 1Z) || some_one rest
(* With [unknown] = 1 a test that is missing fails, and with 0 its reason is kept. *)
let[@def] any_of (unknown : t) (l : figure list) : figure = if some_one l then known 1Z else over (if unknown = 1Z then 0Z else first_missing l) 0Z

type terms = { by : t; op : t; limit : t; gaps : t; unknown : t; absent : t; last : t; f : t }
let[@def] terms_of (l : word list) : terms = { by = arg l 2Z; op = arg l 3Z; limit = arg l 4Z; gaps = arg l 5Z; unknown = arg l 6Z; absent = arg l 7Z; last = arg l 8Z; f = arg l 9Z }
let[@def] watershed_mark (q : terms) (lists : layer) (data : layer) (w : t) : figure =
  if q.by = 0Z then (let r = list_reason lists w in if r <> 0Z then missing r else any_of q.unknown (tests q.op q.limit data (villages_in lists w)))
  else test q.op q.limit (total q.gaps (all_filled q.absent (data_from data w 0Z q.f)))
let[@def] rec marks (q : terms) (lists : layer) (data : layer) (w : t) : figure list = if w <= q.last then watershed_mark q lists data w :: marks q lists data (w + 1Z) else []
[@@decreases if w <= q.last then q.last - w + 1Z else 0Z]

(* {1 Step 2, the villages} *)

(* The marks, the first that of watershed [w], of those whose list is known and has the village. *)
let[@def] rec marks_on (lists : layer) (l : figure list) (w : t) (village : t) : figure list =
  match l with [] -> [] | c :: rest -> if is_in village (villages_in lists w) then c :: marks_on lists rest (w + 1Z) village else marks_on lists rest (w + 1Z) village
let[@def] rec village_marks (gaps : t) (lists : layer) (l : figure list) (villages : t list) : Rule_spec.mark list =
  match villages with [] -> [] | v :: rest -> Rule_spec.mark gaps (marks_on lists l 1Z v) :: village_marks gaps lists l rest
let[@def] rec put_all (l : figure list) (rest : t list) : t list = match l with [] -> rest | c :: l -> put c (put_all l rest)
let[@def] marked_answer (q : terms) (lists : layer) (data : layer) (villages : t list) : t list =
  let l = marks q lists data 1Z in put_all l (Rule_spec.marks_answer (Rule_spec.without_list lists 1Z q.last) (village_marks q.gaps lists l villages))

(* {1 A question} *)

let[@def] marked_arguments (l : word list) : bool =
  not (odd_args l 2Z 9Z) && is_choice (arg l 2Z) && from_to 1Z (arg l 3Z) 6Z && from_to (-100_000_000_000_000Z) (arg l 4Z) 100_000_000_000_000Z
  && is_choice (arg l 5Z) && is_choice (arg l 6Z) && is_choice (arg l 7Z) && from_to 1Z (arg l 8Z) 100_000Z
let[@def] marked_sizes (l : word list) (villages : line list) : bool = (arg l 2Z = 0Z || from_to 1Z (arg l 9Z) 1_000Z) && all_different (asked villages)
let[@def] rec keys_right (l : line list) : bool = match l with [] -> true | x :: rest -> 1Z <= key x && keys_right rest
let[@def] rec asked_right (l : line list) : bool = match l with [] -> true | x :: rest -> from_to 1Z (key x) 1_000_000_000Z && asked_right rest
(* A value is known with 0, or M with 4. *)
let[@def] rec values_right (low : t) (high : t) (l : figure list) : bool = match l with [] -> true | c :: rest -> (if c.why = 0Z then from_to low c.v high else c.why = 4Z && c.v = m ()) && values_right low high rest
let[@def] behind_key (l : t list) : t list = match l with [] -> [] | _ :: rest -> rest
let[@def] rec data_right (low : t) (high : t) (l : line list) : bool = match l with [] -> true | x :: rest -> values_right low high (cells_of (behind_key x.nums)) && data_right low high rest
let[@def] marked_ranges (l : word list) (villages : line list) (lists : line list) (data : line list) : bool =
  none_odd villages && none_odd lists && none_odd data && asked_right villages && keys_right lists && keys_right data
  && (if arg l 2Z = 0Z then data_right (-100_000_000_000_000Z) 100_000_000_000_000Z data else data_right 0Z 1_000_000Z data)
let[@def] marked_reply (l : word list) : t list =
  let f = arg l 9Z in
  if is_odd_arg l 9Z || f < 0Z || (arg l 2Z = 0Z && f <> 1Z) then [ 2Z ]
  else
    match tables_behind 10Z [ { g = 1Z; h = 0Z }; { g = 1Z; h = 1Z }; { g = 1Z + 2Z * f; h = 0Z } ] l with
    | Tables [ Lines villages; lists; data ] ->
      let why = reason (marked_arguments l) (marked_sizes l villages) (marked_ranges l villages (lines_in lists) (lines_in data)) in
      if why <> 0Z then [ why ] else 0Z :: marked_answer (terms_of l) lists data (Rule_spec.keys_of villages)
    | _ -> [ 2Z ]
