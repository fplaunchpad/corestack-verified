(* A question from the words of its line, why it is refused, and its answer. Definition. README.md has the same as tables. A word is a whole number, or
   None when it is none.

   Every line is [kind a b c d e] and three tables. The kind is the section of the rule. A table is 0 when it is absent, or 1, how many lines it has, and the
   lines. A line is its numbers and then its bags. A bag is M, or how many numbers it has and the numbers. *)
open Bigint
open Cell_spec

type word = t option
(* A word that is no whole number is M, and [is_odd] says so. *)
let[@def] number (w : word) : t = match w with Some v -> v | None -> m ()
let[@def] is_odd (w : word) : bool = match w with Some _ -> false | None -> true
let[@def] rec numbers (l : word list) : t list = match l with [] -> [] | w :: rest -> number w :: numbers rest
let[@def] rec odd_among (l : word list) : bool = match l with [] -> false | w :: rest -> is_odd w || odd_among rest

(* {1 The kinds of questions} *)

let[@def] is_kind (k : t) : bool = 3Z <= k && k <= 15Z
(* How many of a, b, c, d and e have a meaning. The others are 0. *)
let[@def] arguments (k : t) : t = if k = 4Z then 5Z else if k = 5Z || k = 8Z then 4Z else if k = 6Z || k = 9Z then 2Z else if k = 7Z || k = 11Z || k = 12Z || k = 15Z then 1Z else 0Z
(* How many numbers and how many bags the lines of table 1, 2 or 3 have. *)
let[@def] numbers_of (k : t) (table : t) : t =
  if table = 1Z then (if k = 3Z || k = 10Z then 0Z else if k = 9Z || k = 12Z then 2Z else if k = 7Z || k = 15Z then 3Z else if k = 13Z then 4Z else if k = 4Z then 5Z else 1Z)
  else if table = 2Z && k = 5Z then 4Z else if table = 3Z && k = 6Z then 2Z else 1Z
let[@def] bags_of (k : t) (table : t) : t =
  if table = 1Z then (if k = 3Z || k = 10Z then 2Z else if k = 8Z || k = 12Z then 1Z else 0Z) else if table = 2Z && k = 6Z then 1Z else 0Z

(* {1 Reading} *)

type question = { kind : t; a : t; b : t; c : t; d : t; e : t; odd_ : bool; table1 : layer; table2 : layer; table3 : layer }

(* The first [n] words, and the words behind them. *)
type split = Split of word list * word list | Short
let[@def] rec split (n : t) (l : word list) : split =
  if n <= 0Z then Split ([], l) else match l with [] -> Short | w :: rest -> (match split (n - 1Z) rest with Split (a, b) -> Split (w :: a, b) | Short -> Short)
[@@decreases if n < 0Z then 0Z else n]

(* A bag, whether a word in it is no whole number, and the words behind it. *)
type bag_read = Bag of bag * bool * word list | No_bag
let[@def] bag_of (l : word list) : bag_read =
  match l with
  | Some n :: l -> if n = m () then Bag (Blank, false, l) else if n < 0Z then No_bag else (match split n l with Split (a, b) -> Bag (Full (numbers a), odd_among a, b) | Short -> No_bag)
  | _ -> No_bag
type line_read = Line of line * word list | No_line
(* A line of [g] numbers and [h] bags. *)
let[@def] line_of (g : t) (h : t) (l : word list) : line_read =
  match split g l with
  | Short -> No_line
  | Split (a, l) ->
    let nums = numbers a in let odd = odd_among a in
    if h = 0Z then Line ({ nums; one = Blank; two = Blank; odd }, l)
    else
      (match bag_of l with
       | No_bag -> No_line
       | Bag (one, o, l) ->
         if h = 1Z then Line ({ nums; one; two = Blank; odd = odd || o }, l)
         else (match bag_of l with No_bag -> No_line | Bag (two, p, l) -> Line ({ nums; one; two; odd = odd || o || p }, l)))

type lines_read = Lines_of of line list * word list | No_lines
let[@def] rec lines_of (g : t) (h : t) (n : t) (l : word list) : lines_read =
  if n <= 0Z then Lines_of ([], l)
  else match line_of g h l with No_line -> No_lines | Line (x, l) -> (match lines_of g h (n - 1Z) l with Lines_of (xs, l) -> Lines_of (x :: xs, l) | No_lines -> No_lines)
[@@decreases if n < 0Z then 0Z else n]
type layer_read = Layer of layer * word list | No_layer
let[@def] layer_of (g : t) (h : t) (l : word list) : layer_read =
  match l with
  | Some there :: l ->
    if there = 0Z then Layer (Absent, l)
    else if there = 1Z then
      (match l with Some n :: l -> if n < 0Z then No_layer else (match lines_of g h n l with Lines_of (xs, l) -> Layer (Lines xs, l) | No_lines -> No_layer) | _ -> No_layer)
    else No_layer
  | _ -> No_layer

(* The texts have characters of Unicode only. *)
let[@def] is_text (b : bag) : bool = match b with Blank -> true | Full l -> Words_spec.all_characters l
let[@def] rec are_texts (l : line list) : bool = match l with [] -> true | x :: rest -> is_text x.one && is_text x.two && are_texts rest
let[@def] has_texts (k : t) : bool = k = 3Z || k = 8Z || k = 10Z
let[@def] is_there (l : layer) : bool = match l with Absent -> false | Lines _ -> true
(* Table 1 is a list, and has to be there, but in section 12, where it is a layer. Tables 2 and 3 are there only in the sections that have them. *)
let[@def] is_formed (q : question) : bool =
  let k = q.kind in let n = arguments k in
  (1Z <= n || q.a = 0Z) && (2Z <= n || q.b = 0Z) && (3Z <= n || q.c = 0Z) && (4Z <= n || q.d = 0Z) && (5Z <= n || q.e = 0Z)
  && (is_there q.table1 || k = 12Z) && (not (is_there q.table2) || k = 5Z || k = 6Z) && (not (is_there q.table3) || k = 6Z)
  && (not (has_texts k) || are_texts (lines_in q.table1))

let[@def] is_empty (l : word list) : bool = match l with [] -> true | _ -> false
let[@def] read (l : word list) : question option =
  match l with
  | Some kind :: a :: b :: c :: d :: e :: l ->
    if not (is_kind kind) then None
    else
      (match layer_of (numbers_of kind 1Z) (bags_of kind 1Z) l with
       | No_layer -> None
       | Layer (table1, l) ->
         (match layer_of (numbers_of kind 2Z) (bags_of kind 2Z) l with
          | No_layer -> None
          | Layer (table2, l) ->
            (match layer_of (numbers_of kind 3Z) (bags_of kind 3Z) l with
             | No_layer -> None
             | Layer (table3, l) ->
               let q = { kind; a = number a; b = number b; c = number c; d = number d; e = number e; odd_ = is_odd a || is_odd b || is_odd c || is_odd d || is_odd e; table1; table2; table3 } in
               if is_empty l && is_formed q then Some q else None)))
  | _ -> None

(* {1 Refusals}  Reason 11 is Argument, 12 Size and 13 Range. The first one that holds is given, and 0 stands for none. *)

let[@def] from_to (low : t) (v : t) (high : t) : bool = low <= v && v <= high

(* {2 Argument} *)

let[@def] arguments_right (q : question) : bool =
  let k = q.kind in
  not q.odd_
  && (if k = 4Z then from_to 1_900Z q.a 2_200Z && from_to 1_900Z q.b 2_200Z && q.a <= q.b && q.b - q.a + 1Z <= 100Z && from_to 0Z q.c 1Z && from_to 0Z q.d 1Z && from_to 0Z q.e 1Z
      else if k = 5Z then from_to 0Z q.a 10_000Z && from_to 0Z q.b 10_000Z && from_to 0Z q.c 1Z && from_to 0Z q.d 1Z
      else if k = 6Z then from_to 1Z q.a 100_000Z && from_to 0Z q.b 1Z
      else if k = 7Z || k = 11Z then from_to 0Z q.a 1_000_000Z
      else if k = 8Z then from_to 0Z q.a 2Z && from_to 0Z q.b 1_000_000_000Z && from_to 0Z q.c 1_000_000_000Z && q.b <= q.c && from_to 0Z q.d 1Z
      else if k = 9Z then from_to 0Z q.a 20_015_114Z && from_to 0Z q.b 20_015_114Z
      else if k = 12Z then from_to 1Z q.a 100_000Z
      else if k = 15Z then from_to 0Z q.a 2Z
      else true)

(* {2 Size} *)

(* The most lines of table 1. The others have 10,000,000 at most. *)
let[@def] most_lines (k : t) : t = if k = 4Z then 10_000Z else if k = 11Z then 1_000Z else 10_000_000Z
(* The most numbers in a bag: characters of a text, villages of a watershed, watersheds of a pattern. *)
let[@def] most_in_bag (k : t) : t = if k = 6Z || k = 12Z then 100_000Z else 1_000Z
let[@def] is_short (most : t) (b : bag) : bool = match b with Blank -> true | Full l -> length l <= most
let[@def] rec all_short (most : t) (l : line list) : bool = match l with [] -> true | x :: rest -> is_short most x.one && is_short most x.two && all_short most rest
(* A number that is asked for twice. Words that are no whole numbers are not the same number. *)
let[@def] rec asked (l : line list) : t list = match l with [] -> [] | x :: rest -> if x.odd then asked rest else key x :: asked rest
let[@def] rec all_different (l : t list) : bool = match l with [] -> true | v :: rest -> not (is_in v rest) && all_different rest
let[@def] sizes_right (q : question) : bool =
  let k = q.kind in let l1 = lines_in q.table1 in let l2 = lines_in q.table2 in
  how_many l1 <= most_lines k && how_many l2 <= 10_000_000Z && how_many (lines_in q.table3) <= 10_000_000Z
  && all_short (most_in_bag k) l1 && all_short (most_in_bag k) l2 && (k <> 6Z || all_different (asked l1))

(* {2 Range} *)

(* What may stand in a place: a number from one to another, the same or M, or a number from one on. *)
type range = Always of t * t | With_gaps of t * t | From of t
let[@def] fits (r : range) (v : t) : bool = match r with Always (low, high) -> from_to low v high | With_gaps (low, high) -> v = m () || from_to low v high | From low -> low <= v
(* Number [j] of the lines of a table, the first is 0. *)
let[@def] range_of (k : t) (table : t) (j : t) : range =
  if k = 4Z then (if j = 0Z then Always (1_900Z, 2_201Z) else if j = 1Z then Always (1Z, 12Z) else if j = 2Z || j = 3Z then Always (1Z, 31Z) else With_gaps (-1_000_000_000Z, 1_000_000_000Z))
  else if k = 5Z then (if table = 1Z then With_gaps (-1_000_000_000Z, 1_000_000_000Z) else if j = 0Z then Always (1Z, 1_000_000_000Z) else With_gaps (0Z, 100_000_000Z))
  else if k = 6Z then (if table = 1Z then Always (1Z, 1_000_000_000Z) else if j = 0Z then From 1Z else With_gaps (0Z, 1Z))
  else if k = 7Z then (if j = 2Z then With_gaps (-1Z, 1Z) else With_gaps (0Z, 1_000_000Z))
  else if k = 8Z then With_gaps (0Z, 1_000_000_000Z)
  else if k = 9Z then With_gaps (0Z, 20_015_114Z)
  else if k = 11Z then With_gaps (0Z, 1_000_000Z)
  else if k = 12Z then (if j = 0Z then Always (1Z, 1_000_000_000Z) else Always (0Z, 1Z))
  else if k = 13Z then With_gaps (0Z, 10_000_000Z)
  else if k = 14Z then With_gaps (0Z, 100_000_000_000Z)
  else if j = 0Z then Always (1Z, 2Z) else if j = 1Z then With_gaps (1Z, 5Z) else Always (0Z, 1Z)
let[@def] rec numbers_right (k : t) (table : t) (j : t) (l : t list) : bool = match l with [] -> true | v :: rest -> fits (range_of k table j) v && numbers_right k table (j + 1Z) rest
(* The watersheds of a pattern are from 1 to [last], and it has a list. Other bags have no range. *)
let[@def] rec all_from_to (low : t) (high : t) (l : t list) : bool = match l with [] -> true | v :: rest -> from_to low v high && all_from_to low high rest
let[@def] bag_right (k : t) (last : t) (b : bag) : bool = k <> 12Z || (match b with Blank -> false | Full l -> all_from_to 1Z last l)
let[@def] rec lines_right (k : t) (table : t) (last : t) (l : line list) : bool =
  match l with [] -> true | x :: rest -> not x.odd && numbers_right k table 0Z x.nums && bag_right k last x.one && lines_right k table last rest
(* Each first day is a date, and each period begins after the last day of the one before it. *)
let[@def] rec dates_right (l : line list) : bool = match l with [] -> true | x :: rest -> Words_spec.is_date (field x.nums 0Z) (field x.nums 1Z) (field x.nums 2Z) && dates_right rest
let[@def] rec in_order (l : line list) : bool =
  match l with [] -> true | x :: rest -> (match rest with [] -> true | y :: _ -> (Rule_spec.period x).Rule_spec.days.Rule_spec.behind <= (Rule_spec.period y).Rule_spec.days.Rule_spec.first) && in_order rest
let[@def] ranges_right (q : question) : bool =
  let k = q.kind in let l = lines_in q.table1 in
  lines_right k 1Z q.a l && lines_right k 2Z q.a (lines_in q.table2) && lines_right k 3Z q.a (lines_in q.table3) && (k <> 4Z || (dates_right l && in_order l))

let[@def] refusal (q : question) : t = if not (arguments_right q) then 11Z else if not (sizes_right q) then 12Z else if not (ranges_right q) then 13Z else 0Z

(* {1 The answer} *)

(* The sections in which each line of table 1 has an answer of its own: these are the numbers for the line [x]. *)
let[@def] block (q : question) (x : line) (rest : t list) : t list =
  let k = q.kind in let v (j : t) : t = field x.nums j in let f (j : t) : figure = plain (field x.nums j) in
  if k = 3Z then put (Words_spec.year_of x.one) (Words_spec.kind_of x.two :: rest)
  else if k = 7Z then Rule_spec.fish q.a (f 0Z) (f 1Z) (f 2Z) rest
  else if k = 8Z then Rule_spec.put_class (Rule_spec.class_of q.a q.b q.c q.d x.one (v 0Z)) rest
  else if k = 9Z then Rule_spec.put_class (Rule_spec.schools q.a q.b (f 0Z) (f 1Z)) rest
  else if k = 13Z then put (Rule_spec.mixture [ f 0Z; f 1Z; f 2Z; f 3Z ]) (Rule_spec.presence (f 0Z) :: Rule_spec.presence (f 1Z) :: Rule_spec.presence (f 2Z) :: Rule_spec.presence (f 3Z) :: rest)
  else let a = f 0Z in put (over a.why (Rule_spec.acres a.v)) (put (over a.why (Rule_spec.square_km a.v)) rest)
let[@def] rec blocks (q : question) (l : line list) : t list = match l with [] -> [] | x :: rest -> block q x (blocks q rest)

let[@def] answer (q : question) : t list =
  let k = q.kind in let l = lines_in q.table1 in
  if k = 4Z then Rule_spec.seasons q.c q.d q.e (Rule_spec.periods l) q.a q.b
  else if k = 5Z then (let rows = Rule_spec.keys_of l in Rule_spec.groups_answer q.c q.d rows (Rule_spec.villages q.a q.b q.table2 (Rule_spec.once [] rows)))
  else if k = 6Z then Rule_spec.marks_answer (Rule_spec.without_list q.table2 1Z q.a) (Rule_spec.all_marks q.b q.table2 q.table3 q.a (Rule_spec.keys_of l))
  else if k = 10Z then (let keys = Rule_spec.record_keys l in Rule_spec.settlements keys (Rule_spec.sorted keys))
  else if k = 11Z then Rule_spec.shares_answer q.a (Rule_spec.keys_of l)
  else if k = 12Z then Rule_spec.patterns_answer q.table1 q.a
  else if k = 15Z then Rule_spec.status_answer q.a l
  else blocks q l

(* 2 when the words are no question, then the reasons of the rule, and 0 before an answer. *)
let[@def] reply (l : word list) : t list =
  match read l with None -> [ 2Z ] | Some q -> let why = refusal q in if why <> 0Z then [ why ] else 0Z :: answer q
