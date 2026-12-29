(* Texts: sections 1 and 3 of the rule, the names of section 8 and the keys of section 10. Definition. A text is the list of its characters, each as its number
   in Unicode. *)
open Bigint
open Cell_spec

(* A number of Unicode for a character: from 0 to 1,114,111, without the 2,048 numbers from 55,296 on that stand for no character. *)
let[@def] is_character (c : t) : bool = 0Z <= c && c <= 1_114_111Z && not (55_296Z <= c && c <= 57_343Z)
let[@def] rec all_characters (l : t list) : bool = match l with [] -> true | c :: rest -> is_character c && all_characters rest

(* {1 Cleaning a text} *)

(* A letter A to Z becomes a to z, and the signs 45, 95, 9, 10 and 13 a space. *)
let[@def] plain_sign (c : t) : t = if 65Z <= c && c <= 90Z then c + 32Z else if c = 45Z || c = 95Z || c = 9Z || c = 10Z || c = 13Z then 32Z else c
let[@def] rec plain_signs (l : t list) : t list = match l with [] -> [] | c :: rest -> plain_sign c :: plain_signs rest
(* Several spaces in a row become one. *)
let[@def] rec one_space (l : t list) : t list =
  match l with [] -> [] | c :: rest -> (match one_space rest with d :: more -> if c = 32Z && d = 32Z then d :: more else c :: d :: more | [] -> [ c ])
let[@def] front_off (l : t list) : t list = match l with [] -> [] | c :: rest -> if c = 32Z then rest else l
let[@def] rec end_off (l : t list) : t list = match l with [] -> [] | c :: rest -> (match rest with [] -> if c = 32Z then [] else l | _ -> c :: end_off rest)
let[@def] tidy (l : t list) : t list = end_off (front_off (one_space (plain_signs l)))

(* {1 The year of a stamp} *)

let[@def] is_leap (y : t) : bool = y mod 4Z = 0Z && (y mod 100Z <> 0Z || y mod 400Z = 0Z)
let[@def] month_days (y : t) (m : t) : t = if m = 2Z then (if is_leap y then 29Z else 28Z) else if m = 4Z || m = 6Z || m = 9Z || m = 11Z then 30Z else 31Z
let[@def] is_date (y : t) (m : t) (d : t) : bool = 1Z <= m && m <= 12Z && 1Z <= d && d <= month_days y m

(* Spaces at both ends. *)
let[@def] rec front_spaces_off (l : t list) : t list = match l with [] -> [] | c :: rest -> if c = 32Z then front_spaces_off rest else l
let[@def] rec end_spaces_off (l : t list) : t list =
  match l with [] -> [] | c :: rest -> (match end_spaces_off rest with [] -> if c = 32Z then [] else [ c ] | d :: more -> c :: d :: more)

(* A number at the front of a text and what follows it, or none. *)
type front = Front of t * t list | Not
let[@def] is_figure_sign (c : t) : bool = 48Z <= c && c <= 57Z
(* One digit, or two when there are two. *)
let[@def] short_number (l : t list) : front =
  match l with
  | [] -> Not
  | c :: rest ->
    if not (is_figure_sign c) then Not
    else (match rest with [] -> Front (c - 48Z, rest) | d :: more -> if is_figure_sign d then Front (10Z * (c - 48Z) + (d - 48Z), more) else Front (c - 48Z, rest))
let[@def] two_digits (l : t list) : front =
  match l with c :: d :: more -> if is_figure_sign c && is_figure_sign d then Front (10Z * (c - 48Z) + (d - 48Z), more) else Not | _ -> Not
let[@def] four_digits (l : t list) : front =
  match two_digits l with Not -> Not | Front (a, rest) -> (match two_digits rest with Not -> Not | Front (b, more) -> Front (100Z * a + b, more))
(* Four digits, or two that stand for 2000 to 2099. *)
let[@def] year_number (l : t list) : front =
  match four_digits l with Front (y, rest) -> Front (y, rest) | Not -> (match two_digits l with Front (y, rest) -> Front (2000Z + y, rest) | Not -> Not)
(* The first three letters of the months, small. *)
let[@def] month_name (m : t) : t list =
  if m = 1Z then [ 106Z; 97Z; 110Z ] (* jan *) else if m = 2Z then [ 102Z; 101Z; 98Z ] (* feb *) else if m = 3Z then [ 109Z; 97Z; 114Z ] (* mar *)
  else if m = 4Z then [ 97Z; 112Z; 114Z ] (* apr *) else if m = 5Z then [ 109Z; 97Z; 121Z ] (* may *) else if m = 6Z then [ 106Z; 117Z; 110Z ] (* jun *)
  else if m = 7Z then [ 106Z; 117Z; 108Z ] (* jul *) else if m = 8Z then [ 97Z; 117Z; 103Z ] (* aug *) else if m = 9Z then [ 115Z; 101Z; 112Z ] (* sep *)
  else if m = 10Z then [ 111Z; 99Z; 116Z ] (* oct *) else if m = 11Z then [ 110Z; 111Z; 118Z ] (* nov *) else [ 100Z; 101Z; 99Z ] (* dec *)
let[@def] small_letter (c : t) : t = if 65Z <= c && c <= 90Z then c + 32Z else c
(* The month from [m] on that has this name, 0 for none. *)
let[@def] rec month_from (m : t) (name : t list) : t = if m > 12Z then 0Z else if same_list (month_name m) name then m else month_from (m + 1Z) name
[@@decreases if m > 12Z then 0Z else 13Z - m]
let[@def] month_word (l : t list) : front =
  match l with a :: b :: c :: rest -> let m = month_from 1Z [ small_letter a; small_letter b; small_letter c ] in if m = 0Z then Not else Front (m, rest) | _ -> Not
let[@def] behind_sign (c : t) (l : t list) : front = match l with [] -> Not | d :: rest -> if d = c then Front (c, rest) else Not

(* What may follow a date: nothing, a space, and with [clock] a large T. *)
let[@def] may_follow (clock : bool) (l : t list) : bool = match l with [] -> true | c :: _ -> c = 32Z || (clock && c = 84Z)

(* The year, month and day at the front of a text, when it begins with this form. *)
type date = Date of t * t * t | No_date
let[@def] form_a (sign : t) (l : t list) : date =
  match four_digits l with Not -> No_date | Front (y, l) ->
  (match behind_sign sign l with Not -> No_date | Front (_, l) ->
  (match short_number l with Not -> No_date | Front (m, l) ->
  (match behind_sign sign l with Not -> No_date | Front (_, l) ->
  (match short_number l with Not -> No_date | Front (d, l) -> if may_follow true l then Date (y, m, d) else No_date))))
(* [word]: the month is a word. *)
let[@def] form_b (word : bool) (l : t list) : date =
  match short_number l with Not -> No_date | Front (d, l) ->
  (match behind_sign 45Z l with Not -> No_date | Front (_, l) ->
  (match (if word then month_word l else short_number l) with Not -> No_date | Front (m, l) ->
  (match behind_sign 45Z l with Not -> No_date | Front (_, l) ->
  (match year_number l with Not -> No_date | Front (y, l) -> if may_follow false l then Date (y, m, d) else No_date))))
let[@def] or_date (a : date) (b : date) : date = match a with Date (y, m, d) -> Date (y, m, d) | No_date -> b
let[@def] date_of (l : t list) : date = or_date (form_a 45Z l) (or_date (form_a 47Z l) (or_date (form_b false l) (form_b true l)))

let[@def] year_of (stamp : bag) : figure =
  match stamp with
  | Blank -> missing 4Z
  | Full l ->
    (match end_spaces_off (front_spaces_off l) with
     | [] -> missing 4Z
     | c :: rest -> (match date_of (c :: rest) with Date (y, m, d) -> if 1900Z <= y && y <= 2200Z && is_date y m d then known y else missing 6Z | No_date -> missing 6Z))

(* {1 The kind of a work} *)

let[@def] kind_name (k : t) : t list =
  if k = 1Z then [ 115Z; 119Z; 99Z; 32Z; 108Z; 97Z; 110Z; 100Z; 115Z; 99Z; 97Z; 112Z; 101Z; 32Z; 108Z; 101Z; 118Z; 101Z; 108Z; 32Z; 105Z; 109Z; 112Z; 97Z; 99Z; 116Z ] (* swc landscape level impact *)
  else if k = 2Z then [ 97Z; 103Z; 114Z; 105Z; 32Z; 105Z; 109Z; 112Z; 97Z; 99Z; 116Z; 32Z; 104Z; 104Z; 44Z; 32Z; 99Z; 111Z; 109Z; 109Z; 117Z; 110Z; 105Z; 116Z; 121Z ] (* agri impact hh, community *)
  else if k = 3Z then [ 112Z; 108Z; 97Z; 110Z; 116Z; 97Z; 116Z; 105Z; 111Z; 110Z ] (* plantation *)
  else if k = 4Z then [ 105Z; 114Z; 114Z; 105Z; 103Z; 97Z; 116Z; 105Z; 111Z; 110Z; 32Z; 115Z; 105Z; 116Z; 101Z; 32Z; 108Z; 101Z; 118Z; 101Z; 108Z; 32Z; 105Z; 109Z; 112Z; 97Z; 99Z; 116Z ] (* irrigation site level impact *)
  else if k = 5Z then [ 105Z; 114Z; 114Z; 105Z; 103Z; 97Z; 116Z; 105Z; 111Z; 110Z; 32Z; 115Z; 105Z; 116Z; 101Z; 32Z; 108Z; 101Z; 118Z; 101Z; 108Z; 32Z; 110Z; 111Z; 110Z; 32Z; 114Z; 119Z; 104Z ] (* irrigation site level non rwh *)
  else if k = 6Z then [ 104Z; 111Z; 117Z; 115Z; 101Z; 104Z; 111Z; 108Z; 100Z; 32Z; 108Z; 105Z; 118Z; 101Z; 108Z; 105Z; 104Z; 111Z; 111Z; 100Z ] (* household livelihood *)
  else [ 111Z; 116Z; 104Z; 101Z; 114Z; 115Z; 32Z; 104Z; 104Z; 44Z; 32Z; 99Z; 111Z; 109Z; 109Z; 117Z; 110Z; 105Z; 116Z; 121Z ] (* others hh, community *)
(* The kind from [k] to 7 that has this name, 0 for none. *)
let[@def] rec kind_from (k : t) (name : t list) : t = if k > 7Z then 0Z else if same_list (kind_name k) name then k else kind_from (k + 1Z) name
[@@decreases if k > 7Z then 0Z else 8Z - k]
let[@def] kind_of (b : bag) : t = match b with Blank -> 0Z | Full l -> kind_from 1Z (tidy l)

(* {1 Classes by name} *)

let[@def] no_data (u : unit) : t list = [ 110Z; 111Z; 32Z; 100Z; 97Z; 116Z; 97Z ] (* no data *)
let[@def] class_by_name (b : bag) : figure =
  match b with
  | Blank -> missing 4Z
  | Full l ->
    let t = tidy l in
    if same_list [] t || same_list (no_data ()) t then missing 4Z
    else if same_list [ 104Z; 105Z; 103Z; 104Z ] t (* high *) then known 1Z
    else if same_list [ 109Z; 101Z; 100Z; 105Z; 117Z; 109Z ] t (* medium *) then known 2Z
    else if same_list [ 108Z; 111Z; 119Z ] t (* low *) then known 3Z
    else missing 6Z

(* {1 The order of texts} *)

(* -1 when the first list is before the second, 0 when they are the same, 1 when it is behind. A list that is the beginning of another is before it, else the
   smaller number at the first place where they differ decides. *)
let[@def] rec order (a : t list) (b : t list) : t =
  match a, b with
  | [], [] -> 0Z
  | [], _ :: _ -> -1Z
  | _ :: _, [] -> 1Z
  | v :: a, w :: b -> if v < w then -1Z else if w < v then 1Z else order a b
let[@def] rec joined (a : t list) (b : t list) : t list = match a with [] -> b | v :: rest -> v :: joined rest b
(* A text without a name. *)
let[@def] is_nameless (t : t list) : bool = same_list [] t || same_list [ 110Z; 97Z ] t (* na *) || same_list [ 110Z; 47Z; 97Z ] t (* n/a *) || same_list (no_data ()) t
(* What stands for a name in the order: its characters, or for none one number that is larger than that of any character. *)
let[@def] name_key (b : bag) : t list = match b with Blank -> [ 1_114_112Z ] | Full l -> let t = tidy l in if is_nameless t then [ 1_114_112Z ] else t
(* The key of a record: the settlement, a number that is smaller than that of any character, and the type. So the order of the keys is that of the
   settlements, and among equal ones that of the types. *)
let[@def] record_key (x : line) : t list = joined (name_key x.one) (-1Z :: name_key x.two)
