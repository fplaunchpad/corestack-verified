(* The code of a name and the name of a landform are those of names_plain.ml. *)
open Bigint
open Cell_spec
open Names_spec
open Question_spec
open Plain
open Names_plain
open Place_laws
open Row_laws

(* {1 A text without a cleaned text in between}  What is left of a text from its place on, when [state] is what stood before, as in [fits]. *)

let[@def] rec left (state : t) (t : t list) : t list =
  match t with
  | [] -> []
  | c :: r -> if is_gap c then left (if state = 0Z then 0Z else 2Z) r else if state = 2Z then 32Z :: plain_sign c :: left 1Z r else plain_sign c :: left 1Z r
let (sign_is @ total) (c : t) (d : t) : {u : unit | is_gap c === (plain_sign c = 32Z) && (is_gap c || is_sign c d === (plain_sign c = d))} = is_gap_def c; is_sign_def c d; plain_sign_def c
let rec (fits_is @ total) (l : word list) (i : t) (t : {t : t list | nums l i t}) (name : t list) (state : {s : t | s = 0Z || s = 1Z || s = 2Z}) : {u : unit | fits l i (i + length t) name state === (left state t === name)} =
  nums_def l i t; length_def t; Refusal_laws.length_up t; fits_def l i (i + length t) name state; left_def state t;
  match t with
  | [] -> ()
  | c :: r ->
    Refusal_laws.length_up r; sign_is c 0Z;
    if is_gap c then fits_is l (i + 1Z) r name (if state = 0Z then 0Z else 2Z)
    else (match name with [] -> () | d :: rest -> sign_is c d; if state = 2Z then (match rest with [] -> () | e :: rest -> sign_is c e; fits_is l (i + 1Z) r rest 1Z) else fits_is l (i + 1Z) r rest 1Z)
let (head_stays @ total) (c : t) (l : t list) : {u : unit | match one_space (c :: l) with [] -> false | d :: _ -> d = c} = one_space_def (c :: l)
let rec (left_is @ total) (t : t list) : {u : unit | let p = plain_signs t in end_off (one_space p) === left 1Z t && end_off (one_space (32Z :: p)) === left 2Z t && end_off (front_off (one_space p)) === left 0Z t} =
  let p = plain_signs t in
  plain_signs_def t; left_def 0Z t; left_def 1Z t; left_def 2Z t; one_space_def p; one_space_def (32Z :: p); end_off_def (one_space p); end_off_def (one_space (32Z :: p)); front_off_def (one_space p); end_off_def (front_off (one_space p)); end_off_def [];
  match t with
  | [] -> ()
  | c :: r ->
    left_is r; sign_is c 0Z; let q = plain_signs r in head_stays c q; head_stays 32Z q; one_space_def q; one_space_def (32Z :: q); plain_signs_def r; front_off_def (one_space q); end_off_def (one_space q); end_off_def (plain_sign c :: one_space q)
let (reads_is @ total) (l : word list) (t : {t : t list | nums l 3Z t && 3Z + length t = amount l}) (name : t list) : {u : unit | reads_as l name === (tidy t === name) && reads_as l name === same_list name (tidy t)} =
  reads_as_def l name; fits_is l 3Z t name 0Z; tidy_def t; left_is t; Cell_laws.same_is name (tidy t)

(* {1 The tables} *)

let[@def] tail (l : entry list) : entry list = match l with [] -> [] | _ :: r -> r
let (aquifer_told @ total) (l : word list) (text : {t : t list | nums l 3Z t && 3Z + length t = amount l}) : {u : unit | let f = code_in (aquifer ()) (tidy text) in let code = aquifer_code l in f.reason = (if code < 0Z then 6Z else 0Z) && f.v = (if code < 0Z then gone () else code)} =
  let neat = tidy text in aquifer_def (); aquifer_code_def l; none_def 6Z;
  let l0 = aquifer () in code_in_def l0 neat; tail_def l0; hard__def (32Z :: rock_ []); rock__def ([]); reads_is l text (hard_ (32Z :: rock_ []));
  let l1 = tail l0 in code_in_def l1 neat; tail_def l1; alluvium__def ([]); reads_is l text (alluvium_ []);
  let l2 = tail l1 in code_in_def l2 neat; tail_def l2; alluvial__def ([]); reads_is l text (alluvial_ []);
  code_in_def (tail l2) neat; known_def 0Z; known_def 1Z; known_def 2Z; known_def 3Z; known_def 4Z
let (groundwater_told @ total) (l : word list) (text : {t : t list | nums l 3Z t && 3Z + length t = amount l}) : {u : unit | let f = code_in (groundwater ()) (tidy text) in let code = groundwater_code l in f.reason = (if code < 0Z then 6Z else 0Z) && f.v = (if code < 0Z then gone () else code)} =
  let neat = tidy text in groundwater_def (); groundwater_code_def l; none_def 6Z;
  let l0 = groundwater () in code_in_def l0 neat; tail_def l0; safe__def ([]); reads_is l text (safe_ []);
  let l1 = tail l0 in code_in_def l1 neat; tail_def l1; semi__def (32Z :: critical_ []); critical__def ([]); reads_is l text (semi_ (32Z :: critical_ []));
  let l2 = tail l1 in code_in_def l2 neat; tail_def l2; critical__def ([]); reads_is l text (critical_ []);
  let l3 = tail l2 in code_in_def l3 neat; tail_def l3; over__def (32Z :: exploited_ []); exploited__def ([]); reads_is l text (over_ (32Z :: exploited_ []));
  let l4 = tail l3 in code_in_def l4 neat; tail_def l4; not__def (32Z :: assessed_ []); assessed__def ([]); reads_is l text (not_ (32Z :: assessed_ []));
  let l5 = tail l4 in code_in_def l5 neat; tail_def l5; not__def (32Z :: accessed_ []); accessed__def ([]); reads_is l text (not_ (32Z :: accessed_ []));
  code_in_def (tail l5) neat; known_def 0Z; known_def 1Z; known_def 2Z; known_def 3Z; known_def 4Z
let (drainage_told @ total) (l : word list) (text : {t : t list | nums l 3Z t && 3Z + length t = amount l}) : {u : unit | let f = code_in (drainage ()) (tidy text) in let code = drainage_code l in f.reason = (if code < 0Z then 6Z else 0Z) && f.v = (if code < 0Z then gone () else code)} =
  let neat = tidy text in drainage_def (); drainage_code_def l; none_def 6Z;
  let l0 = drainage () in code_in_def l0 neat; tail_def l0; excessively__def (32Z :: drained_ []); drained__def ([]); reads_is l text (excessively_ (32Z :: drained_ []));
  let l1 = tail l0 in code_in_def l1 neat; tail_def l1; somewhat__def (32Z :: excessively_ (32Z :: drained_ [])); excessively__def (32Z :: drained_ []); drained__def ([]); reads_is l text (somewhat_ (32Z :: excessively_ (32Z :: drained_ [])));
  let l2 = tail l1 in code_in_def l2 neat; tail_def l2; well__def (32Z :: drained_ []); drained__def ([]); reads_is l text (well_ (32Z :: drained_ []));
  let l3 = tail l2 in code_in_def l3 neat; tail_def l3; moderately__def (32Z :: well_ (32Z :: drained_ [])); well__def (32Z :: drained_ []); drained__def ([]); reads_is l text (moderately_ (32Z :: well_ (32Z :: drained_ [])));
  let l4 = tail l3 in code_in_def l4 neat; tail_def l4; poorly__def (32Z :: drained_ []); drained__def ([]); reads_is l text (poorly_ (32Z :: drained_ []));
  let l5 = tail l4 in code_in_def l5 neat; tail_def l5; very__def (32Z :: poorly_ (32Z :: drained_ [])); poorly__def (32Z :: drained_ []); drained__def ([]); reads_is l text (very_ (32Z :: poorly_ (32Z :: drained_ [])));
  let l6 = tail l5 in code_in_def l6 neat; tail_def l6; imperfectly__def (32Z :: drained_ []); drained__def ([]); reads_is l text (imperfectly_ (32Z :: drained_ []));
  code_in_def (tail l6) neat; known_def 0Z; known_def 1Z; known_def 2Z; known_def 3Z; known_def 4Z
let (texture_told @ total) (l : word list) (text : {t : t list | nums l 3Z t && 3Z + length t = amount l}) : {u : unit | let f = code_in (texture ()) (tidy text) in let code = texture_code l in f.reason = (if code < 0Z then 6Z else 0Z) && f.v = (if code < 0Z then gone () else code)} =
  let neat = tidy text in texture_def (); texture_code_def l; none_def 6Z;
  let l0 = texture () in code_in_def l0 neat; tail_def l0; sand__def ([]); reads_is l text (sand_ []);
  let l1 = tail l0 in code_in_def l1 neat; tail_def l1; loamy__def (32Z :: sand_ []); sand__def ([]); reads_is l text (loamy_ (32Z :: sand_ []));
  let l2 = tail l1 in code_in_def l2 neat; tail_def l2; sandy__def (32Z :: loam_ []); loam__def ([]); reads_is l text (sandy_ (32Z :: loam_ []));
  let l3 = tail l2 in code_in_def l3 neat; tail_def l3; silt__def ([]); reads_is l text (silt_ []);
  let l4 = tail l3 in code_in_def l4 neat; tail_def l4; silt__def (32Z :: loam_ []); loam__def ([]); reads_is l text (silt_ (32Z :: loam_ []));
  let l5 = tail l4 in code_in_def l5 neat; tail_def l5; loam__def ([]); reads_is l text (loam_ []);
  let l6 = tail l5 in code_in_def l6 neat; tail_def l6; sandy__def (32Z :: clay_ (32Z :: loam_ [])); clay__def (32Z :: loam_ []); loam__def ([]); reads_is l text (sandy_ (32Z :: clay_ (32Z :: loam_ [])));
  let l7 = tail l6 in code_in_def l7 neat; tail_def l7; silty__def (32Z :: clay_ (32Z :: loam_ [])); clay__def (32Z :: loam_ []); loam__def ([]); reads_is l text (silty_ (32Z :: clay_ (32Z :: loam_ [])));
  let l8 = tail l7 in code_in_def l8 neat; tail_def l8; clay__def (32Z :: loam_ []); loam__def ([]); reads_is l text (clay_ (32Z :: loam_ []));
  let l9 = tail l8 in code_in_def l9 neat; tail_def l9; clay__def (32Z :: 40Z :: heavy_ (41Z :: [])); heavy__def (41Z :: []); reads_is l text (clay_ (32Z :: 40Z :: heavy_ (41Z :: [])));
  let l10 = tail l9 in code_in_def l10 neat; tail_def l10; silty__def (32Z :: clay_ []); clay__def ([]); reads_is l text (silty_ (32Z :: clay_ []));
  let l11 = tail l10 in code_in_def l11 neat; tail_def l11; clay__def ([]); reads_is l text (clay_ []);
  let l12 = tail l11 in code_in_def l12 neat; tail_def l12; sandy__def (32Z :: clay_ []); clay__def ([]); reads_is l text (sandy_ (32Z :: clay_ []));
  code_in_def (tail l12) neat; known_def 0Z; known_def 1Z; known_def 2Z; known_def 3Z; known_def 4Z

let (name_told @ total) (l : word list) (text : {t : t list | nums l 3Z t && 3Z + length t = amount l}) (a : {a : t list | 1Z <= number_at l 1Z && number_at l 1Z <= 4Z && a === 0Z :: Rule_spec.put (code_of_name (number_at l 1Z) text) []}) :
    {u : unit | name_says l a} =
  let n = number_at l 1Z in let f = code_of_name n text in let neat = tidy text in
  name_says_def l a; code_of_name_def n text; table_def n; outs_def a 1Z []; Rule_spec.put_def f [];
  size_def a; (match a with [] -> () | _ :: r -> size_def r; (match r with [] -> () | _ :: s -> size_def s; size_def [])); out_def a 1Z; out_def a 2Z; (match a with [] -> () | _ :: r -> out_def r 0Z; out_def r 1Z; (match r with [] -> () | _ :: s -> out_def s 0Z));
  none_def 4Z; no_data_def (); data__def []; no__def (32Z :: data_ []); reads_is l text []; reads_is l text (no_ (32Z :: data_ [])); Cell_laws.same_is neat (no_data ()); Cell_laws.same_is [] neat;
  aquifer_told l text; groundwater_told l text; drainage_told l text; texture_told l text;
  is_figure_def a 1Z f.reason (if f.reason = 0Z then f.v else 0Z);
  let table = n in let code = if table = 1Z then aquifer_code l else if table = 2Z then groundwater_code l else if table = 3Z then drainage_code l else texture_code l in is_figure_def a 1Z f.reason code

(* {1 Landforms} *)

let (landform_told @ total) (l : word list) (a : {a : t list | a === 0Z :: landform_name (number_at l 1Z)}) : {u : unit | landform_says l a} =
  let code = number_at l 1Z in landform_says_def l a; landform_name_def code;
  if code = 0Z then begin hilly__def ([]); capital_def (hilly_ []); and__def (32Z :: capital (hilly_ [])); sloppy__def (32Z :: and_ (32Z :: capital (hilly_ []))); capital_def (sloppy_ (32Z :: and_ (32Z :: capital (hilly_ [])))); broad__def (32Z :: capital (sloppy_ (32Z :: and_ (32Z :: capital (hilly_ []))))); capital_def (broad_ (32Z :: capital (sloppy_ (32Z :: and_ (32Z :: capital (hilly_ [])))))) end
  else if code = 1Z then begin plains__def ([]); capital_def (plains_ []); mostly__def (32Z :: capital (plains_ [])); capital_def (mostly_ (32Z :: capital (plains_ []))) end
  else if code = 2Z then begin valleys__def ([]); capital_def (valleys_ []); and__def (32Z :: capital (valleys_ [])); hills__def (32Z :: and_ (32Z :: capital (valleys_ []))); capital_def (hills_ (32Z :: and_ (32Z :: capital (valleys_ [])))); mostly__def (32Z :: capital (hills_ (32Z :: and_ (32Z :: capital (valleys_ []))))); capital_def (mostly_ (32Z :: capital (hills_ (32Z :: and_ (32Z :: capital (valleys_ [])))))) end
  else if code = 3Z then begin slopes__def ([]); capital_def (slopes_ []); and__def (32Z :: capital (slopes_ [])); plains__def (32Z :: and_ (32Z :: capital (slopes_ []))); capital_def (plains_ (32Z :: and_ (32Z :: capital (slopes_ [])))); broad__def (32Z :: capital (plains_ (32Z :: and_ (32Z :: capital (slopes_ []))))); capital_def (broad_ (32Z :: capital (plains_ (32Z :: and_ (32Z :: capital (slopes_ [])))))) end
  else ()
