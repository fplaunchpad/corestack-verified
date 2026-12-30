(* Section 5 of the rule, its two kinds of layers: the villages of the watersheds, and an amount for a village. Definition.

   A layer is absent, or it is some lines with a key. The cell of a key is the first of these that holds: no layer, no line, two lines that differ, blank, known. *)
open Bigint
open Word_spec
open Cell_spec

(* The entries of a list and the amounts are words, each a number or the mark. *)
type bag = Blank | Full of word list
type list_line = { watershed : word; bag : bag }
type lists = No_lists | Lists of list_line list
type value_line = { village : word; amount : word }
type values = No_layer | Layer of value_line list

let[@def] is_key (k : t) (w : word) : bool = match w with Word (Some v) -> v = k | Word None | Odd -> false
let[@def] same_word (a : word) (b : word) : bool = match a, b with Word None, Word None -> true | Word (Some a), Word (Some b) -> a = b | Odd, Odd -> true | _ -> false

(* {1 The villages of a watershed} *)

(* Two lists are the same when they have the same entries in the same order, as they stand. *)
let[@def] rec same_entries (a : word list) (b : word list) : bool = match a, b with [], [] -> true | x :: a, y :: b -> same_word x y && same_entries a b | _ -> false
let[@def] same_bag (a : bag) (b : bag) : bool = match a, b with Blank, Blank -> true | Full a, Full b -> same_entries a b | _ -> false
let[@def] rec bags_at (k : t) (l : list_line list) : bag list = match l with [] -> [] | x :: rest -> if is_key k x.watershed then x.bag :: bags_at k rest else bags_at k rest
let[@def] rec all_same_bags (b : bag) (l : bag list) : bool = match l with [] -> true | c :: rest -> same_bag b c && all_same_bags b rest
(* Its list, or why there is none. *)
type listed = Listed of word list | Unlisted of t
let[@def] list_at (lists : lists) (k : t) : listed =
  match lists with
  | No_lists -> Unlisted 1Z
  | Lists l -> (match bags_at k l with [] -> Unlisted 2Z | b :: rest -> if not (all_same_bags b rest) then Unlisted 3Z else match b with Blank -> Unlisted 4Z | Full e -> Listed e)

(* Each village once, where it first comes. An entry below 1 is no village, and the mark, which counts as 0 here, is none. *)
let[@def] rec seen_in (v : t) (l : t list) : bool = match l with [] -> false | w :: rest -> v = w || seen_in v rest
let[@def] rec different (seen : t list) (l : word list) : t list =
  match l with
  | [] -> []
  | e :: rest -> let v = number e in if v < 1Z || seen_in v seen then different seen rest else v :: different (v :: seen) rest

(* {1 The amount of a village} *)

let[@def] rec amounts_at (k : t) (l : value_line list) : word list = match l with [] -> [] | x :: rest -> if is_key k x.village then x.amount :: amounts_at k rest else amounts_at k rest
let[@def] rec all_same_words (v : word) (l : word list) : bool = match l with [] -> true | w :: rest -> same_word v w && all_same_words v rest
let[@def] amount_of (values : values) (k : t) : cell =
  match values with
  | No_layer -> missing 1Z
  | Layer l -> (match amounts_at k l with [] -> missing 2Z | v :: rest -> if not (all_same_words v rest) then missing 3Z else match v with Word None -> missing 4Z | Word (Some _) | Odd -> known (number v))
