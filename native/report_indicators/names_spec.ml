(* Section 5 of the rule: the name of a class to its code, and the code of a landform to its name. Definition. A text is a list of signs, each as its number. *)
open Bigint
open Cell_spec

(* {1 The text} *)

(* A letter A to Z becomes a to z, and the signs 45, 95, 9, 10 and 13 a space. *)
let[@def] plain_sign (c : t) : t = if 65Z <= c && c <= 90Z then c + 32Z else if c = 45Z || c = 95Z || c = 9Z || c = 10Z || c = 13Z then 32Z else c
let[@def] rec plain_signs (l : t list) : t list = match l with [] -> [] | c :: rest -> plain_sign c :: plain_signs rest
(* Several spaces in a row become one. *)
let[@def] rec one_space (l : t list) : t list =
  match l with [] -> [] | c :: rest -> (match one_space rest with d :: more -> if c = 32Z && d = 32Z then d :: more else c :: d :: more | [] -> [ c ])
let[@def] front_off (l : t list) : t list = match l with [] -> [] | c :: rest -> if c = 32Z then rest else l
let[@def] rec end_off (l : t list) : t list = match l with [] -> [] | c :: rest -> (match rest with [] -> if c = 32Z then [] else l | _ -> c :: end_off rest)
let[@def] tidy (l : t list) : t list = end_off (front_off (one_space (plain_signs l)))

(* {1 The tables} *)

type entry = { name : t list; code : t }
let[@def] no_data (u : unit) : t list = [ 110Z; 111Z; 32Z; 100Z; 97Z; 116Z; 97Z ] (* no data *)
let[@def] aquifer (u : unit) : entry list =
  [ { name = [ 104Z; 97Z; 114Z; 100Z; 32Z; 114Z; 111Z; 99Z; 107Z ] (* hard rock *); code = 0Z };
    { name = [ 97Z; 108Z; 108Z; 117Z; 118Z; 105Z; 117Z; 109Z ] (* alluvium *); code = 1Z };
    { name = [ 97Z; 108Z; 108Z; 117Z; 118Z; 105Z; 97Z; 108Z ] (* alluvial *); code = 1Z } ]
let[@def] groundwater (u : unit) : entry list =
  [ { name = [ 115Z; 97Z; 102Z; 101Z ] (* safe *); code = 0Z };
    { name = [ 115Z; 101Z; 109Z; 105Z; 32Z; 99Z; 114Z; 105Z; 116Z; 105Z; 99Z; 97Z; 108Z ] (* semi critical *); code = 1Z };
    { name = [ 99Z; 114Z; 105Z; 116Z; 105Z; 99Z; 97Z; 108Z ] (* critical *); code = 2Z };
    { name = [ 111Z; 118Z; 101Z; 114Z; 32Z; 101Z; 120Z; 112Z; 108Z; 111Z; 105Z; 116Z; 101Z; 100Z ] (* over exploited *); code = 3Z };
    { name = [ 110Z; 111Z; 116Z; 32Z; 97Z; 115Z; 115Z; 101Z; 115Z; 115Z; 101Z; 100Z ] (* not assessed *); code = 4Z };
    { name = [ 110Z; 111Z; 116Z; 32Z; 97Z; 99Z; 99Z; 101Z; 115Z; 115Z; 101Z; 100Z ] (* not accessed *); code = 4Z } ]
let[@def] drainage (u : unit) : entry list =
  [ { name = [ 101Z; 120Z; 99Z; 101Z; 115Z; 115Z; 105Z; 118Z; 101Z; 108Z; 121Z; 32Z; 100Z; 114Z; 97Z; 105Z; 110Z; 101Z; 100Z ] (* excessively drained *); code = 0Z };
    { name = [ 115Z; 111Z; 109Z; 101Z; 119Z; 104Z; 97Z; 116Z; 32Z; 101Z; 120Z; 99Z; 101Z; 115Z; 115Z; 105Z; 118Z; 101Z; 108Z; 121Z; 32Z; 100Z; 114Z; 97Z; 105Z; 110Z; 101Z; 100Z ] (* somewhat excessively drained *); code = 0Z };
    { name = [ 119Z; 101Z; 108Z; 108Z; 32Z; 100Z; 114Z; 97Z; 105Z; 110Z; 101Z; 100Z ] (* well drained *); code = 1Z };
    { name = [ 109Z; 111Z; 100Z; 101Z; 114Z; 97Z; 116Z; 101Z; 108Z; 121Z; 32Z; 119Z; 101Z; 108Z; 108Z; 32Z; 100Z; 114Z; 97Z; 105Z; 110Z; 101Z; 100Z ] (* moderately well drained *); code = 1Z };
    { name = [ 112Z; 111Z; 111Z; 114Z; 108Z; 121Z; 32Z; 100Z; 114Z; 97Z; 105Z; 110Z; 101Z; 100Z ] (* poorly drained *); code = 2Z };
    { name = [ 118Z; 101Z; 114Z; 121Z; 32Z; 112Z; 111Z; 111Z; 114Z; 108Z; 121Z; 32Z; 100Z; 114Z; 97Z; 105Z; 110Z; 101Z; 100Z ] (* very poorly drained *); code = 2Z };
    { name = [ 105Z; 109Z; 112Z; 101Z; 114Z; 102Z; 101Z; 99Z; 116Z; 108Z; 121Z; 32Z; 100Z; 114Z; 97Z; 105Z; 110Z; 101Z; 100Z ] (* imperfectly drained *); code = 3Z } ]
let[@def] texture (u : unit) : entry list =
  [ { name = [ 115Z; 97Z; 110Z; 100Z ] (* sand *); code = 0Z };
    { name = [ 108Z; 111Z; 97Z; 109Z; 121Z; 32Z; 115Z; 97Z; 110Z; 100Z ] (* loamy sand *); code = 0Z };
    { name = [ 115Z; 97Z; 110Z; 100Z; 121Z; 32Z; 108Z; 111Z; 97Z; 109Z ] (* sandy loam *); code = 0Z };
    { name = [ 115Z; 105Z; 108Z; 116Z ] (* silt *); code = 1Z };
    { name = [ 115Z; 105Z; 108Z; 116Z; 32Z; 108Z; 111Z; 97Z; 109Z ] (* silt loam *); code = 1Z };
    { name = [ 108Z; 111Z; 97Z; 109Z ] (* loam *); code = 1Z };
    { name = [ 115Z; 97Z; 110Z; 100Z; 121Z; 32Z; 99Z; 108Z; 97Z; 121Z; 32Z; 108Z; 111Z; 97Z; 109Z ] (* sandy clay loam *); code = 2Z };
    { name = [ 115Z; 105Z; 108Z; 116Z; 121Z; 32Z; 99Z; 108Z; 97Z; 121Z; 32Z; 108Z; 111Z; 97Z; 109Z ] (* silty clay loam *); code = 2Z };
    { name = [ 99Z; 108Z; 97Z; 121Z; 32Z; 108Z; 111Z; 97Z; 109Z ] (* clay loam *); code = 2Z };
    { name = [ 99Z; 108Z; 97Z; 121Z; 32Z; 40Z; 104Z; 101Z; 97Z; 118Z; 121Z; 41Z ] (* clay (heavy) *); code = 3Z };
    { name = [ 115Z; 105Z; 108Z; 116Z; 121Z; 32Z; 99Z; 108Z; 97Z; 121Z ] (* silty clay *); code = 3Z };
    { name = [ 99Z; 108Z; 97Z; 121Z ] (* clay *); code = 3Z };
    { name = [ 115Z; 97Z; 110Z; 100Z; 121Z; 32Z; 99Z; 108Z; 97Z; 121Z ] (* sandy clay *); code = 3Z } ]
(* 1 aquifer, 2 groundwater, 3 drainage, 4 texture. *)
let[@def] table (n : t) : entry list = if n = 1Z then aquifer () else if n = 2Z then groundwater () else if n = 3Z then drainage () else texture ()

(* The code of the first entry with this name, reason 6 when there is none. *)
let[@def] rec code_in (l : entry list) (text : t list) : figure = match l with [] -> none 6Z | e :: rest -> if same_list e.name text then known e.code else code_in rest text
(* A blank name is an empty text here: both have reason 4. *)
let[@def] code_of_name (n : t) (text : t list) : figure =
  let text = tidy text in match text with [] -> none 4Z | _ -> if same_list text (no_data ()) then none 4Z else code_in (table n) text

(* {1 Landforms} *)

(* The reason, how many signs, and the signs. The number of signs is M when the name is missing. *)
let[@def] landform_name (code : t) : t list =
  if code = 0Z then 0Z :: 22Z :: [ 66Z; 114Z; 111Z; 97Z; 100Z; 32Z; 83Z; 108Z; 111Z; 112Z; 112Z; 121Z; 32Z; 97Z; 110Z; 100Z; 32Z; 72Z; 105Z; 108Z; 108Z; 121Z ] (* Broad Sloppy and Hilly *)
  else if code = 1Z then 0Z :: 13Z :: [ 77Z; 111Z; 115Z; 116Z; 108Z; 121Z; 32Z; 80Z; 108Z; 97Z; 105Z; 110Z; 115Z ] (* Mostly Plains *)
  else if code = 2Z then 0Z :: 24Z :: [ 77Z; 111Z; 115Z; 116Z; 108Z; 121Z; 32Z; 72Z; 105Z; 108Z; 108Z; 115Z; 32Z; 97Z; 110Z; 100Z; 32Z; 86Z; 97Z; 108Z; 108Z; 101Z; 121Z; 115Z ] (* Mostly Hills and Valleys *)
  else if code = 3Z then 0Z :: 23Z :: [ 66Z; 114Z; 111Z; 97Z; 100Z; 32Z; 80Z; 108Z; 97Z; 105Z; 110Z; 115Z; 32Z; 97Z; 110Z; 100Z; 32Z; 83Z; 108Z; 111Z; 112Z; 101Z; 115Z ] (* Broad Plains and Slopes *)
  else [ (if code = m () then 4Z else 6Z); m () ]
