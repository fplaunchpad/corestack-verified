(* A question from the words of its line, why it is refused, and its answer. Definition. README.md has the same as tables. A word is a whole number, or
   None when it is none.

   Every line is [kind a b c d] and two tables. A table is 0 when it is absent, or 1, how many lines it has, and the lines. *)
open Bigint
open Cell_spec

type word = t option
(* A word that is no whole number is M, and [is_odd] says so. *)
let[@def] number (w : word) : t = match w with Some v -> v | None -> m ()
let[@def] is_odd (w : word) : bool = match w with Some _ -> false | None -> true
let[@def] rec numbers (l : word list) : t list = match l with [] -> [] | w :: rest -> number w :: numbers rest
let[@def] rec some_odd (l : word list) : bool = match l with [] -> false | w :: rest -> is_odd w || some_odd rest

(* {1 The kinds of questions}  3 rows and records, 4 animals, 51 a column of numbers, 52 a column of names, 6 groups, 7 watersheds, 8 heights. *)

let[@def] is_kind (kind : t) : bool = kind = 3Z || kind = 4Z || kind = 51Z || kind = 52Z || kind = 6Z || kind = 7Z || kind = 8Z
(* How many of a, b, c and d have a meaning. The others are 0. *)
let[@def] arguments (kind : t) : t = if kind = 51Z then 4Z else if kind = 6Z || kind = 7Z then 3Z else if kind = 52Z then 0Z else 1Z
(* How many fields follow the key of a line in the first table and in the second. -1 is a count and then as many fields. *)
let[@def] fields_of_first (kind : t) : t = if kind = 52Z then -1Z else if kind = 7Z then 2Z else if kind = 51Z || kind = 6Z then 1Z else 0Z
let[@def] fields_of_second (kind : t) : t = if kind = 3Z || kind = 52Z then -1Z else if kind = 4Z then 10Z else if kind = 6Z then 4Z else if kind = 7Z then 1Z else 0Z

(* {1 Reading} *)

type question = { kind : t; a : t; b : t; c : t; d : t; odd_ : bool; one : layer; two : layer }

(* The first [n] words, and the words behind them. *)
type split = Split of word list * word list | Short
let[@def] rec split (n : t) (l : word list) : split =
  if n <= 0Z then Split ([], l) else match l with [] -> Short | w :: rest -> (match split (n - 1Z) rest with Split (a, b) -> Split (w :: a, b) | Short -> Short)
[@@decreases if n < 0Z then 0Z else n]

type line_read = Line of line * word list | No_line
let[@def] line_with (key : word) (n : t) (l : word list) : line_read =
  match split n l with Split (a, b) -> Line ({ key = number key; fields = numbers a; odd = is_odd key || some_odd a }, b) | Short -> No_line
let[@def] line_of (f : t) (l : word list) : line_read =
  match l with
  | [] -> No_line
  | key :: l -> if 0Z <= f then line_with key f l else (match l with Some n :: l -> if n < 0Z then No_line else line_with key n l | _ -> No_line)

type lines_read = Lines_of of line list * word list | No_lines
let[@def] rec lines_of (f : t) (n : t) (l : word list) : lines_read =
  if n <= 0Z then Lines_of ([], l)
  else match line_of f l with No_line -> No_lines | Line (x, l) -> (match lines_of f (n - 1Z) l with Lines_of (xs, l) -> Lines_of (x :: xs, l) | No_lines -> No_lines)
[@@decreases if n < 0Z then 0Z else n]
type layer_read = Layer of layer * word list | No_layer
let[@def] layer_of (f : t) (l : word list) : layer_read =
  match l with
  | Some there :: l ->
    if there = 0Z then Layer (Absent, l)
    else if there = 1Z then
      (match l with Some n :: l -> if n < 0Z then No_layer else (match lines_of f n l with Lines_of (xs, l) -> Layer (Lines xs, l) | No_lines -> No_layer) | _ -> No_layer)
    else No_layer
  | _ -> No_layer

(* An entry of a column: 1 and what stands there, or 0, and in a column of numbers also 2, and nothing. *)
let[@def] rec all_zero (l : t list) : bool = match l with [] -> true | v :: rest -> v = 0Z && all_zero rest
let[@def] is_entry (kind : t) (x : line) : bool = x.key = 1Z || (kind = 52Z && x.key = 0Z && length x.fields = 0Z) || (kind = 51Z && (x.key = 0Z || x.key = 2Z) && all_zero x.fields)
let[@def] rec all_entries (kind : t) (l : line list) : bool = match l with [] -> true | x :: rest -> is_entry kind x && all_entries kind rest
let[@def] is_column (kind : t) (l : layer) : bool = match l with Absent -> true | Lines l -> all_entries kind l
let[@def] is_there (l : layer) : bool = match l with Absent -> false | Lines _ -> true
(* The first table has to be there when it is a list, and the second is not there when the section has none. *)
let[@def] is_formed (q : question) : bool =
  let k = q.kind in
  let n = arguments k in
  (1Z <= n || q.a = 0Z) && (2Z <= n || q.b = 0Z) && (3Z <= n || q.c = 0Z) && (4Z <= n || q.d = 0Z)
  && (is_there q.one || k = 51Z || k = 7Z || k = 8Z) && (not (is_there q.two) || not (k = 51Z || k = 8Z))
  && ((k <> 51Z && k <> 52Z) || (is_column k q.one && is_column k q.two))

let[@def] is_empty (l : word list) : bool = match l with [] -> true | _ -> false
let[@def] read (l : word list) : question option =
  match l with
  | Some kind :: a :: b :: c :: d :: l ->
    if not (is_kind kind) then None
    else
      (match layer_of (fields_of_first kind) l with
       | No_layer -> None
       | Layer (one, l) ->
         (match layer_of (fields_of_second kind) l with
          | No_layer -> None
          | Layer (two, l) ->
            let q = { kind; a = number a; b = number b; c = number c; d = number d; odd_ = is_odd a || is_odd b || is_odd c || is_odd d; one; two } in
            if is_empty l && is_formed q then Some q else None))
  | _ -> None

(* {1 Refusals}  Reason 11 is Argument, 12 Size and 13 Range. The first one that holds is given, and 0 stands for none. *)

let[@def] from_to (low : t) (v : t) (high : t) : bool = low <= v && v <= high
let[@def] choice (v : t) : bool = v = 0Z || v = 1Z

(* {2 Argument} *)

let[@def] rec keys_of (l : line list) : t list = match l with [] -> [] | x :: rest -> x.key :: keys_of rest
let[@def] lines_in (l : layer) : line list = match l with Absent -> [] | Lines l -> l
let[@def] rec all_from_to (low : t) (high : t) (l : t list) : bool = match l with [] -> true | v :: rest -> from_to low v high && all_from_to low high rest
let[@def] rec none_odd (l : line list) : bool = match l with [] -> true | x :: rest -> not x.odd && none_odd rest
let[@def] rec how_many (l : line list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + how_many rest
(* A flag 0 with 0, or 1 with a limit. *)
let[@def] limit_right (has : t) (v : t) : bool = (has = 0Z && v = 0Z) || (has = 1Z && from_to (-1_000_000_000_000_000_000Z) v 1_000_000_000_000_000_000Z)
let[@def] names_fine (l : line list) : bool = from_to 1Z (how_many l) 100Z && none_odd l && Column_spec.names_right (Column_spec.all_called l)
let[@def] arguments_right (q : question) : bool =
  let k = q.kind in
  not q.odd_
  && (if k = 3Z then from_to 0Z q.a 1_000Z
      else if k = 4Z then choice q.a && all_from_to 1Z 1_000_000_000Z (keys_of (lines_in q.one))
      else if k = 51Z then limit_right q.a q.b && limit_right q.c q.d && (q.a = 0Z || q.c = 0Z || q.b <= q.d)
      else if k = 52Z then names_fine (lines_in q.one)
      else if k = 6Z then choice q.a && choice q.b && choice q.c
      else if k = 7Z then from_to 1Z q.a 100_000Z && from_to 0Z q.b 3Z && from_to 0Z q.c 100_000_000_000_000Z
      else choice q.a)

(* {2 Size} *)

(* The most lines of the first table, -1 for no limit: those are arguments. *)
let[@def] most_of_first (kind : t) : t = if kind = 4Z || kind = 52Z then -1Z else if kind = 8Z then 1_000_000_000Z else 10_000_000Z
let[@def] few (most : t) (l : layer) : bool = most < 0Z || how_many (lines_in l) <= most
let[@def] rec all_with (n : t) (l : line list) : bool = match l with [] -> true | x :: rest -> length x.fields = n && all_with n rest
let[@def] rec all_short (l : line list) : bool = match l with [] -> true | x :: rest -> length x.fields <= 1_000Z && all_short rest
let[@def] sizes_right (q : question) : bool =
  few (most_of_first q.kind) q.one && few 10_000_000Z q.two
  && (if q.kind = 3Z then all_with q.a (lines_in q.two) else if q.kind = 52Z then all_short (lines_in q.one) && all_short (lines_in q.two) else true)

(* {2 Range} *)

(* What may stand in a place: any number, M or a number from one to another, or only the numbers from one to another. *)
type span = Any | With_gaps of t * t | Always of t * t
let[@def] fits (s : span) (v : t) : bool = match s with Any -> true | With_gaps (low, high) -> v = m () || from_to low v high | Always (low, high) -> from_to low v high
(* The key of a line in the first (1) and the second (2) table. *)
let[@def] key_span (kind : t) (which : t) : span =
  if kind = 52Z || (which = 1Z && (kind = 4Z || kind = 51Z)) then Any
  else if which = 1Z && (kind = 3Z || kind = 6Z) then With_gaps (-1_000_000_000Z, 1_000_000_000Z)
  else if which = 1Z && kind = 8Z then With_gaps (-100_000Z, 1_000_000Z)
  else Always (1Z, 1_000_000_000Z)
(* Field [j], the first is 0. *)
let[@def] field_span (kind : t) (which : t) (j : t) : span =
  if kind = 3Z || kind = 51Z then With_gaps (-1_000_000_000_000_000_000Z, 1_000_000_000_000_000_000Z)
  else if kind = 4Z then With_gaps (0Z, 10_000_000Z)
  else if kind = 6Z then
    (if which = 1Z then With_gaps (1Z, 1_000_000_000Z)                                                                         (* a group *)
     else if j = 0Z || j = 2Z then With_gaps (0Z, 100_000_000Z) else if j = 1Z then With_gaps (0Z, 1_000_000Z) else With_gaps (1Z, 3Z))  (* a, p, x, c *)
  else if kind = 7Z then (if which = 1Z then With_gaps (0Z, 100_000_000_000_000Z) else With_gaps (0Z, 3Z))
  else Any
let[@def] rec fields_right (kind : t) (which : t) (j : t) (l : t list) : bool = match l with [] -> true | v :: rest -> fits (field_span kind which j) v && fields_right kind which (j + 1Z) rest
let[@def] rec lines_right (kind : t) (which : t) (l : line list) : bool =
  match l with [] -> true | x :: rest -> not x.odd && fits (key_span kind which) x.key && fields_right kind which 0Z x.fields && lines_right kind which rest

let[@def] refusal (q : question) : t =
  if not (arguments_right q) then 11Z else if not (sizes_right q) then 12Z else if not (lines_right q.kind 1Z (lines_in q.one) && lines_right q.kind 2Z (lines_in q.two)) then 13Z else 0Z

(* {1 The answer} *)

let[@def] answer (q : question) : t list =
  let k = q.kind in let one = lines_in q.one in
  if k = 3Z then Rule_spec.matching q.two (looks q.two q.a (keys_of one))
  else if k = 4Z then Rule_spec.herds q.a (looks q.two 10Z (keys_of one))
  else if k = 51Z then Column_spec.checked_numbers q.a q.b q.c q.d q.one
  else if k = 52Z then Column_spec.checked_names one q.two
  else if k = 6Z then Rule_spec.groups q.a q.b q.c one q.two (Rule_spec.sorted (Rule_spec.groups_in one))
  else if k = 7Z then (let l = Rule_spec.sheds q.one q.two 1Z q.a in Rule_spec.labelled q.b q.c (Rule_spec.some_own l) l)
  else Rule_spec.relief q.a q.one

(* 2 when the words are no question, then the reasons of the rule, and 0 before an answer. *)
let[@def] reply (l : word list) : t list =
  match read l with None -> [ 2Z ] | Some q -> let why = refusal q in if why <> 0Z then [ why ] else 0Z :: answer q
