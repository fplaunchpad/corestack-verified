(* Section 4: the second statement says what the definition says. *)
open Bigint
open Basic_spec
open Join_spec
open Plain
open Plain_laws
open Plain_join

(* {1 Texts and keys} *)

let rec (alike_is @ total) (a : letters) (b : letters) : {u : unit | alike a b === same_text a b} =
  alike_def a b; same_text_def a b; no_difference_def a b; amount_def a; amount_def b; amount_is a; amount_is b;
  match a, b with c :: r, d :: s -> alike_is r s; alike_def r s | _ :: r, [] -> amount_is r | [], _ :: s -> amount_is s | _ -> ()
let rec (alike_swap @ total) (a : letters) (b : letters) : {u : unit | same_text a b === same_text b a} = same_text_def a b; same_text_def b a; match a, b with _ :: r, _ :: s -> alike_swap r s | _ -> ()
let rec (same_text_is @ total) (a : letters) (b : letters) : {u : unit | same_text a b === (a === b)} = same_text_def a b; match a, b with _ :: r, _ :: s -> same_text_is r s | _ -> ()
let rec (among_is @ total) (n : letters) (l : letters list) : {u : unit | among n l === has_text n l} = among_def n l; has_text_def n l; match l with [] -> () | m :: rest -> among_is n rest; alike_is m n; alike_swap m n
let (match_is @ total) (a : letters option) (b : letters option) : {u : unit | keys_match a b === same_key b a} =
  keys_match_def a b; same_key_def b a; match a, b with Some a, Some b -> alike_is a b; alike_swap a b | _ -> ()
let rec (lines_are @ total) (key : letters option) (l : table_line list) : {u : unit | lines_with key l === with_key key l} = lines_with_def key l; with_key_def key l; match l with [] -> () | x :: rest -> match_is x.key key; lines_are key rest

(* {1 Lines}  A line so far that goes on in each of the [ways]. *)

let[@def] rec gifts_and (a : gift list) (b : gift list) : gift list = match a with [] -> b | g :: rest -> g :: gifts_and rest b
let[@def] rec goes_on (r : row) (ways : gift list list) (more : row list) : row list = match ways with [] -> more | w :: rest -> { r with gifts = gifts_and r.gifts w } :: goes_on r rest more
let[@def] rec rows_and (a : row list) (b : row list) : row list = match a with [] -> b | r :: rest -> r :: rows_and rest b
let rec (gifts_nothing @ total) (a : gift list) : {u : unit | gifts_and a [] === a} = gifts_and_def a []; match a with [] -> () | _ :: rest -> gifts_nothing rest
let rec (gifts_one @ total) (a : gift list) (g : gift) (w : gift list) : {u : unit | gifts_and (with_held a g) w === gifts_and a (g :: w)} =
  with_held_def a g; gifts_and_def a (g :: w); gifts_and_def (with_held a g) w; gifts_and_def [] w; match a with [] -> () | _ :: rest -> gifts_one rest g w
let rec (goes_front @ total) (r : row) (ways : gift list list) (a : row list) (b : row list) : {u : unit | rows_and (goes_on r ways a) b === goes_on r ways (rows_and a b)} =
  goes_on_def r ways a; goes_on_def r ways (rows_and a b); rows_and_def (goes_on r ways a) b; match ways with [] -> () | _ :: rest -> goes_front r rest a b
let[@def] rec ways_and (a : gift list list) (b : gift list list) : gift list list = match a with [] -> b | w :: rest -> w :: ways_and rest b
let rec (goes_both @ total) (r : row) (a : gift list list) (b : gift list list) (more : row list) : {u : unit | goes_on r (ways_and a b) more === goes_on r a (goes_on r b more)} =
  ways_and_def a b; goes_on_def r a (goes_on r b more); goes_on_def r (ways_and a b) more; match a with [] -> () | _ :: rest -> goes_both r rest b more
let rec (before_split @ total) (g : gift) (w : gift list list) (more : gift list list) : {u : unit | one_before g w more === ways_and (one_before g w []) more} =
  one_before_def g w more; one_before_def g w []; ways_and_def (one_before g w []) more; match w with [] -> () | _ :: rest -> before_split g rest more
let rec (goes_before @ total) (r : row) (g : gift) (w : gift list list) (more : row list) : {u : unit | goes_on r (one_before g w []) more === goes_on { r with gifts = with_held r.gifts g } w more} =
  one_before_def g w []; let s = { r with gifts = with_held r.gifts g } in goes_on_def s w more; goes_on_def r (one_before g w []) more;
  match w with [] -> () | k :: rest -> goes_before r g rest more; gifts_one r.gifts g k
let rec (each_front @ total) (r : row) (columns : letters list) (l : table_line list) (a : row list) (b : row list) : {u : unit | rows_and (one_for_each r columns l a) b === one_for_each r columns l (rows_and a b)} =
  one_for_each_def r columns l a; one_for_each_def r columns l (rows_and a b); rows_and_def (one_for_each r columns l a) b; match l with [] -> () | _ :: rest -> each_front r columns rest a b
let rec (replaced_both @ total) (stays : bool) (t : table) (a : row list) (b : row list) : {u : unit | replaced stays t (rows_and a b) === rows_and (replaced stays t a) (replaced stays t b)} =
  rows_and_def a b; replaced_def stays t a; replaced_def stays t (rows_and a b); let l = replaced stays t b in rows_and_def [] l; rows_and_def (replaced stays t a) l;
  match a with [] -> () | r :: rest -> replaced_both stays t rest b; each_front r t.columns (lines_with r.of_key t.lines) (replaced stays t rest) l
let rec (after_both @ total) (stays : bool) (a : row list) (b : row list) (tables : table option list) : {u : unit | after_all stays (rows_and a b) tables === rows_and (after_all stays a tables) (after_all stays b tables)} =
  after_all_def stays (rows_and a b) tables; after_all_def stays a tables; after_all_def stays b tables;
  match tables with [] -> () | None :: rest -> after_both stays a b rest | Some t :: rest -> replaced_both stays t a b; after_both stays (replaced stays t a) (replaced stays t b) rest
let rec (after_none @ total) (stays : bool) (tables : table option list) : {u : unit | after_all stays [] tables === []} =
  after_all_def stays [] tables; match tables with [] -> () | None :: rest -> after_none stays rest | Some t :: rest -> replaced_def stays t []; after_none stays rest
(* One line through all tables, or the lines that it becomes by one table through those after it. *)
type goal = One | Each of letters list * table_line list
let[@def transparent] goal_size (g : goal) : t = match g with One -> 0Z | Each (_, l) -> amount l + 1Z
let rec (one_through @ total) (stays : bool) (r : row) (tables : table option list) (g : goal) :
    {u : unit | match g with
      | One -> after_all stays [ r ] tables === goes_on r (ways stays r.of_key tables) []
      | Each (columns, l) -> after_all stays (one_for_each r columns l []) tables === goes_on r (each_before columns l (ways stays r.of_key tables)) []} =
  amount_is tables; amount_def tables;
  match g with
  | One ->
    ways_def stays r.of_key tables; after_all_def stays [ r ] tables; rows_and_def [] []; goes_on_def r [ [] ] []; goes_on_def r [] []; gifts_nothing r.gifts;
    (match tables with
     | [] -> ()
     | None :: rest -> amount_is rest; one_through stays r rest One
     | Some t :: rest ->
       amount_is rest; lines_are r.of_key t.lines; replaced_def stays t [ r ]; replaced_def stays t [];
       (match with_key r.of_key t.lines with [] -> if stays then one_through stays r rest One else after_none stays rest | x :: more -> amount_is (x :: more); one_through stays r rest (Each (t.columns, x :: more))))
  | Each (columns, l) ->
    let w = ways stays r.of_key tables in one_for_each_def r columns l []; each_before_def columns l w; amount_def l; goes_on_def r [] [];
    match l with
    | [] -> after_none stays tables
    | x :: rest ->
      let h = { names = columns; given = x.values } in let s = { r with gifts = with_held r.gifts h } in let later = one_for_each r columns rest [] in let more = each_before columns rest w in
      amount_is rest; one_through stays s tables One; one_through stays r tables (Each (columns, rest)); rows_and_def [ s ] later; rows_and_def [] later; after_both stays [ s ] later tables;
      before_split h w more; goes_both r (one_before h w []) more []; goes_before r h w (goes_on r more []); goes_front s w [] (goes_on r more []); rows_and_def [] (goes_on r more [])
[@@decreases (amount tables), (goal_size g)]
let rec (rows_with_is @ total) (key : letters option) (g : gift) (w : gift list list) (more : row list) : {u : unit | rows_with key g w more === goes_on { of_key = key; gifts = [ g ] } w more} =
  rows_with_def key g w more; goes_on_def { of_key = key; gifts = [ g ] } w more; match w with [] -> () | k :: rest -> rows_with_is key g rest more; gifts_and_def [ g ] k; gifts_and_def [] k
let rec (rows_are @ total) (stays : bool) (columns : letters list) (first : table_line list) (tables : table option list) : {u : unit | after_all stays (begun columns first) tables === all_rows stays columns first tables} =
  begun_def columns first; all_rows_def stays columns first tables;
  match first with [] -> after_none stays tables | x :: rest ->
    let g = { names = columns; given = x.values } in let r = { of_key = x.key; gifts = [ g ] } in let later = begun columns rest in let more = all_rows stays columns rest tables in
    rows_are stays columns rest tables; rows_and_def [ r ] later; rows_and_def [] later; after_both stays [ r ] later tables; one_through stays r tables One; let w = ways stays x.key tables in
    rows_with_is x.key g w more; goes_front r w [] more; rows_and_def [] more
let (after_told @ total) (stays : bool) (first : table) (tables : table option list) : {u : unit | lines_after stays first tables === all_rows stays first.columns first.lines tables} = lines_after_def stays first tables; rows_are stays first.columns first.lines tables

(* {1 Columns and values} *)

let rec (has_last @ total) (m : letters) (c : letters list) (n : letters) : {u : unit | has_text m (add_last c n) === (has_text m c || same_text m n)} =
  add_last_def c n; has_text_def m c; has_text_def m (add_last c n); has_text_def m []; match c with [] -> () | _ :: rest -> has_last m rest n
let rec (there_last @ total) (c : letters list) (n : letters) (l : {l : letters list | not (has_text n l)}) : {u : unit | not_there (add_last c n) l === not_there c l} =
  not_there_def (add_last c n) l; not_there_def c l; has_text_def n l; match l with [] -> () | m :: rest -> there_last c n rest; among_is m c; among_is m (add_last c n); has_last m c n; alike_swap m n
let rec (names_last @ total) (c : letters list) (n : letters) (l : letters list) : {u : unit | names_and (add_last c n) l === names_and c (n :: l)} =
  add_last_def c n; names_and_def c (n :: l); names_and_def (add_last c n) l; names_and_def [] l; match c with [] -> () | _ :: rest -> names_last rest n l
let rec (names_nothing @ total) (c : letters list) : {u : unit | names_and c [] === c} = names_and_def c []; match c with [] -> () | _ :: rest -> names_nothing rest
let rec (columns_added @ total) (c : letters list) (l : {l : letters list | all_apart l}) : {u : unit | add_columns c l === names_and c (not_there c l)} =
  add_columns_def c l; not_there_def c l; all_apart_def l; names_nothing c;
  match l with [] -> () | n :: rest -> among_is n c; if has_text n c then columns_added c rest else begin columns_added (add_last c n) rest; there_last c n rest; names_last c n (not_there c rest) end
let rec (columns_told @ total) (c : letters list) (tables : {l : table option list | tables_apart l}) : {u : unit | columns_after c tables === all_columns c tables} =
  columns_after_def c tables; all_columns_def c tables; tables_apart_def tables;
  match tables with [] -> () | None :: rest -> columns_told c rest | Some t :: rest -> columns_added c t.columns; columns_told (add_columns c t.columns) rest

let[@def transparent] placed_value (n : letters) (g : gift) : letters option = let k = place_of n g.names in if k = 0Z then None else value_at k g.given
let rec (given_is @ total) (n : letters) (names : letters list) (given : letters option list) : {u : unit | 0Z <= place_of n names && value_in n names given === (let k = place_of n names in if k = 0Z then None else value_at k given)} =
  value_in_def n names given; place_of_def n names; let k = place_of n names in value_at_def k given;
  match names, given with
  | m :: r, _ :: s -> alike_is m n; alike_swap m n; given_is n r s; value_at_def (k - 1Z) s
  | m :: r, [] -> given_is n r []; value_in_def n r []
  | [], _ -> ()
let rec (chosen_is @ total) (latest : bool) (n : letters) (l : gift list) : {u : unit | chosen latest n l === (if latest then last_one (known_values n l) else first_of_all (known_values n l))} =
  chosen_def latest n l; known_values_def n l; let k = known_values n l in last_one_def k; first_of_all_def k; match l with [] -> () | g :: rest -> chosen_is latest n rest; given_is n g.names g.given; last_one_def (known_values n rest)
let rec (unlike_is @ total) (v : letters) (n : letters) (l : gift list) : {u : unit | some_unlike v n l === one_unlike v (known_values n l)} =
  some_unlike_def v n l; known_values_def n l; one_unlike_def v (known_values n l);
  match l with [] -> () | g :: rest -> unlike_is v n rest; given_is n g.names g.given; (match value_in n g.names g.given with None -> () | Some w -> alike_is w v; alike_swap w v)
(* When none is unlike the first, no two differ. *)
let rec (none_differ @ total) (v : letters) (l : {l : letters list | not (one_unlike v l)}) : {u : unit | not (two_differ l)} =
  one_unlike_def v l; two_differ_def l; match l with [] -> () | w :: rest -> alike_is w v; same_text_is w v; none_differ v rest
let (doubt_is @ total) (n : letters) (l : gift list) : {u : unit | in_doubt n l === two_differ (known_values n l)} =
  in_doubt_def n l; chosen_is false n l; let k = known_values n l in first_of_all_def k; two_differ_def k;
  match k with [] -> () | v :: rest -> unlike_is v n l; one_unlike_def v k; alike_is v v; same_text_is v v; if one_unlike v rest then () else none_differ v rest
let rec (doubts_are @ total) (columns : letters list) (l : gift list) : {u : unit | doubtful columns l === doubts columns l} = doubtful_def columns l; doubts_def columns l; match columns with [] -> () | n :: rest -> doubts_are rest l; doubt_is n l

(* {1 What is written} *)

let (text_is @ total) (n : letters) (more : t list) : {u : unit | follow (text_said n) more === list_written n more} = text_said_def n; counted_is n more
let rec (texts_are @ total) (l : letters list) (more : t list) : {u : unit | follow (texts_said l) more === texts_written l more} =
  texts_said_def l; texts_written_def l more; follow_def [] more; match l with [] -> () | n :: rest -> texts_are rest more; follow_join (text_said n) (texts_said rest) more; text_is n (texts_written rest more)
let (name_is @ total) (n : letters option) (more : t list) : {u : unit | follow (name_said n) more === name_written n more} =
  name_said_def n; name_written_def n more; match n with None -> follow_def [ -1Z ] more; follow_def [] more | Some n -> text_is n more
let rec (cells_are @ total) (latest : bool) (columns : letters list) (l : gift list) (more : t list) : {u : unit | follow (cells_said latest columns l) more === values_written latest columns l more} =
  cells_said_def latest columns l; values_written_def latest columns l more; follow_def [] more;
  match columns with [] -> () | n :: rest -> cells_are latest rest l more; chosen_is latest n l; follow_join (name_said (chosen latest n l)) (cells_said latest rest l) more; name_is (chosen latest n l) (values_written latest rest l more)
let rec (rows_told @ total) (latest : bool) (columns : letters list) (l : row list) (more : t list) : {u : unit | follow (rows_said latest columns l) more === rows_written latest columns l more} =
  rows_said_def latest columns l; rows_written_def latest columns l more; follow_def [] more;
  match l with [] -> () | r :: rest ->
    rows_told latest columns rest more; let tail = rows_written latest columns rest more in let d = doubts columns r.gifts in row_said_def latest columns r; doubts_are columns r.gifts; amount_is d;
    let last = amount d :: texts_said d in let cells = cells_said latest columns r.gifts in
    follow_join (row_said latest columns r) (rows_said latest columns rest) more; follow_join (name_said r.of_key) (follow cells last) tail; follow_join cells last tail; follow_def last tail; texts_are d tail;
    cells_are latest columns r.gifts (follow last tail); name_is r.of_key (follow cells (follow last tail))
let rec (absent_is @ total) (i : t) (tables : table option list) : {u : unit | absent_from (i + 1Z) tables === raised (absent_from i tables)} =
  absent_from_def (i + 1Z) tables; absent_from_def i tables; raised_def (absent_from i tables); match tables with [] -> () | _ :: rest -> absent_is (i + 1Z) rest
let rec (absents_are @ total) (tables : table option list) : {u : unit | absent_ones tables === absent_from 1Z tables} = absent_ones_def tables; absent_from_def 1Z tables; match tables with [] -> () | _ :: rest -> absents_are rest; absent_is 1Z rest
let rec (follow_nothing @ total) (a : t list) : {u : unit | follow a [] === a} = follow_def a []; match a with [] -> () | _ :: rest -> follow_nothing rest
let (join_told @ total) (stays : bool) (latest : bool) (first : table) (tables : {l : table option list | tables_apart l}) : {u : unit | join_said stays latest first tables === joined_answer stays latest first tables} =
  join_said_def stays latest first tables; joined_answer_def stays latest first tables; columns_told first.columns tables; after_told stays first tables; absents_are tables;
  let columns = all_columns first.columns tables in let rows = all_rows stays first.columns first.lines tables in let a = absent_from 1Z tables in amount_is columns; amount_is rows;
  let last = counted a in counted_is a []; follow_nothing last; let next = follow (amount rows :: rows_said latest columns rows) last in
  follow_def (amount columns :: texts_said columns) next; follow_def (amount rows :: rows_said latest columns rows) last; rows_told latest columns rows last; texts_are columns next
