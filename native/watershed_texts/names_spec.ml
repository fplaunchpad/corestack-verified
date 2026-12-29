(* Section 16 of the rule: the code of a kind from its name. Definition.

   A question is [16 table n] and n names. A name is [0 reason] when it is absent, or [1 k] and the numbers of its k characters in Unicode. *)
open Bigint
open Word_spec
open Cell_spec

(* {1 Names}  The letters are the numbers of their characters. *)

type named = { letters : t list; code : t }
let[@def] aquifers (u : unit) : named list =
  [ { letters = [ 104Z; 97Z; 114Z; 100Z; 32Z; 114Z; 111Z; 99Z; 107Z ]; code = 0Z };  (* hard rock *)
    { letters = [ 97Z; 108Z; 108Z; 117Z; 118Z; 105Z; 117Z; 109Z ]; code = 1Z };  (* alluvium *)
    { letters = [ 97Z; 108Z; 108Z; 117Z; 118Z; 105Z; 97Z; 108Z ]; code = 1Z } ]  (* alluvial *)
let[@def] classes (u : unit) : named list =
  [ { letters = [ 115Z; 97Z; 102Z; 101Z ]; code = 0Z };  (* safe *)
    { letters = [ 115Z; 101Z; 109Z; 105Z; 32Z; 99Z; 114Z; 105Z; 116Z; 105Z; 99Z; 97Z; 108Z ]; code = 1Z };  (* semi critical *)
    { letters = [ 99Z; 114Z; 105Z; 116Z; 105Z; 99Z; 97Z; 108Z ]; code = 2Z };  (* critical *)
    { letters = [ 111Z; 118Z; 101Z; 114Z; 32Z; 101Z; 120Z; 112Z; 108Z; 111Z; 105Z; 116Z; 101Z; 100Z ]; code = 3Z };  (* over exploited *)
    { letters = [ 110Z; 111Z; 116Z; 32Z; 97Z; 115Z; 115Z; 101Z; 115Z; 115Z; 101Z; 100Z ]; code = 4Z };  (* not assessed *)
    { letters = [ 110Z; 111Z; 116Z; 32Z; 97Z; 99Z; 99Z; 101Z; 115Z; 115Z; 101Z; 100Z ]; code = 4Z } ]  (* not accessed *)
let[@def] no_data (u : unit) : t list = [ 110Z; 111Z; 32Z; 100Z; 97Z; 116Z; 97Z ]  (* no data *)

(* {1 A text made plain} *)

(* A capital becomes a small letter, and a hyphen, an underscore, a tab, a line end and a return become a space, which is 32. *)
let[@def] folded (c : t) : t = if 65Z <= c && c <= 90Z then c + 32Z else if c = 45Z || c = 95Z || c = 9Z || c = 10Z || c = 13Z then 32Z else c
(* [place] is 0 in front of the first letter, 1 behind a letter, and 2 behind a letter and spaces, of which one is written when another letter comes. *)
let[@def] rec tidy (place : t) (l : word list) : t list =
  match l with
  | [] -> []
  | w :: rest -> let c = folded (number w) in if c = 32Z then tidy (if place = 0Z then 0Z else 2Z) rest else if place = 2Z then 32Z :: c :: tidy 1Z rest else c :: tidy 1Z rest
let[@def] rec same_letters (a : t list) (b : t list) : bool = match a, b with [], [] -> true | x :: a, y :: b -> x = y && same_letters a b | _ -> false
(* The code of a name of the table, and -1 when it has none of this name. *)
let[@def] rec looked_up (text : t list) (table : named list) : t = match table with [] -> -1Z | n :: rest -> if same_letters text n.letters then n.code else looked_up text rest

type name = Unnamed of word | Text of word list
(* [table] is 0 for the aquifers and 1 for the classes of extraction. *)
let[@def] code_of (table : t) (n : name) : cell =
  match n with
  | Unnamed w -> missing (number w)
  | Text l -> let text = tidy 0Z l in
    if same_letters text [] || same_letters text (no_data ()) then missing 4Z else let code = looked_up text (if table = 0Z then aquifers () else classes ()) in if code < 0Z then missing 5Z else known code

(* {1 A question} *)

type names_read = Names of name list * word list | No_names
let[@def] rec names_of (n : t) (l : word list) : names_read =
  if n <= 0Z then Names ([], l)
  else match l with
    | Word (Some there) :: w :: rest ->
      if there = 0Z then (match names_of (n - 1Z) rest with Names (a, b) -> Names (Unnamed w :: a, b) | No_names -> No_names)
      else if there = 1Z then
        (match w with
         | Word (Some k) when 0Z <= k -> (match Latest_spec.split k rest with Latest_spec.Short -> No_names | Latest_spec.Split (a, rest) -> (match names_of (n - 1Z) rest with Names (more, b) -> Names (Text a :: more, b) | No_names -> No_names))
         | _ -> No_names)
      else No_names
    | _ -> No_names
[@@decreases if n < 0Z then 0Z else n]
let[@def] rec short_names (l : name list) : bool = match l with [] -> true | n :: rest -> (match n with Unnamed _ -> true | Text a -> words a <= 1_000Z) && short_names rest
let[@def] rec are_letters (l : word list) : bool = match l with [] -> true | w :: rest -> is_from_to 0Z w 1_114_111Z && are_letters rest
let[@def] rec are_names (l : name list) : bool = match l with [] -> true | n :: rest -> (match n with Unnamed w -> is_from_to 1Z w 5Z | Text a -> are_letters a) && are_names rest

(* The code, and the same as a fraction. *)
let[@def] put_code (c : cell) (rest : t option list) : t option list = put c (if c.why <> 0Z then None :: None :: Some c.why :: rest else c.v :: Some 1Z :: Some 0Z :: rest)
let[@def] rec codes (table : t) (l : name list) : t option list = match l with [] -> [] | n :: rest -> put_code (code_of table n) (codes table rest)
let[@def] names_reply (l : word list) : t option list =
  match l with
  | _ :: table :: Word (Some n) :: rest ->
    if n < 0Z then refuse 2Z
    else
      (match names_of n rest with
       | Names (names, []) ->
         if not (is_from_to 0Z table 1Z) then refuse 11Z else if n < 1Z || 100_000Z < n || not (short_names names) then refuse 12Z else if not (are_names names) then refuse 13Z
         else Some 0Z :: codes (number table) names
       | _ -> refuse 2Z)
  | _ -> refuse 2Z
