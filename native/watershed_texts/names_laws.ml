(* Section 16: the names that names_spec.ml reads stand at the places of names_plain.ml and have the same codes; the answer is right and the only one. *)
open Bigint
open Word_spec
open Cell_spec
open Names_spec
open Plain
open Names_plain
open Place_laws

(* {1 Reading} *)

let[@def] name_here (l : word list) (p : t) (n : name) : bool @ ghost = ghost_ (match n with
  | Unnamed w -> number_at l p = 0Z && w === word_at l (p + 1Z)
  | Text a -> number_at l p = 1Z && words a = number_at l (p + 1Z) && 0Z <= words a && Latest_laws.words_stand l (p + 2Z) a)
let[@def] rec names_here (l : word list) (p : t) (n : name list) : bool @ ghost = ghost_ (match n with [] -> true | x :: more -> name_here l p x && names_here l (name_end l p) more)
let[@def] rec how_many_names (n : name list) : t = match n with [] -> 0Z | _ :: more -> 1Z + how_many_names more
let rec (names_are @ total) (l : word list) (p : {p : t | 0Z <= p && p <= amount l}) (n : {n : t | 0Z <= n}) :
    {u : unit | match names_of n (rest_at l p) with
      | No_names -> not (names_fit l p n)
      | Names (x, b) -> names_fit l p n && how_many_names x = n && names_here l p x && (let e = names_end l p n in p <= e && e <= amount l && b === rest_at l e)} =
  let r = rest_at l p in names_of_def n r; names_fit_def l p n; names_end_def l p n; name_end_def l p; is_name_def l p; step l p; step l (p + 1Z); word_is l p; word_is l (p + 1Z); how_many_names_def []; names_here_def l p [];
  if n = 0Z then () else match r with
    | Word (Some there) :: w :: rest ->
      if there = 0Z then begin
        names_are l (p + 2Z) (n - 1Z); match names_of (n - 1Z) rest with Names (more, _) -> let x = Unnamed w in name_here_def l p x; how_many_names_def (x :: more); names_here_def l p (x :: more) | No_names -> () end
      else if there = 1Z then
        (match w with
         | Word (Some k) when 0Z <= k ->
           Latest_laws.split_is l (p + 2Z) k;
           (match Latest_spec.split k rest with
            | Latest_spec.Short -> ()
            | Latest_spec.Split (a, b) -> names_are l (p + 2Z + k) (n - 1Z);
              (match names_of (n - 1Z) b with Names (more, _) -> let x = Text a in name_here_def l p x; how_many_names_def (x :: more); names_here_def l p (x :: more) | No_names -> ()))
         | _ -> ())
      else ()
    | _ -> ()
[@@decreases n]

(* {1 What is spelled} *)

let (letter_is @ total) (c : t) (small : t) : {u : unit | (folded c = 32Z) === is_gap c && (is_gap c || (folded c = small) === is_letter c small)} = folded_def c; is_gap_def c; is_letter_def c small
let rec (spelled_is @ total) (l : word list) (q : t) (place : {p : t | 0Z <= p && p <= 2Z}) (a : {a : word list | Latest_laws.words_stand l q a}) (name : t list) : {u : unit | same_letters (tidy place a) name === spells l q (q + words a) place name} =
  Latest_laws.words_stand_def l q a; words_def a; amount_up a; tidy_def place a; let text = tidy place a in same_letters_def text name; spells_def l q (q + words a) place name;
  match a with
  | [] -> ()
  | w :: more ->
    amount_up more; word_is l q; let c = number w in number_def w; letter_is c 32Z;
    if is_gap c then spelled_is l (q + 1Z) (if place = 0Z then 0Z else 2Z) more name
    else match name with
      | [] -> ()
      | x :: rest ->
        if place = 2Z then begin same_letters_def (folded c :: tidy 1Z more) rest; match rest with [] -> () | d :: rest -> letter_is c d; spelled_is l (q + 1Z) 1Z more rest end
        else begin letter_is c x; spelled_is l (q + 1Z) 1Z more rest end
let (aquifer_is @ total) (l : word list) (q : t) (a : {a : word list | Latest_laws.words_stand l q a}) : {u : unit | looked_up (tidy 0Z a) (aquifers ()) = aquifer_code l q (q + words a)} =
  let text = tidy 0Z a in let stop = q + words a in aquifers_def (); aquifer_code_def l q stop;
  looked_up_def text [];
  let n0 = [ 104Z; 97Z; 114Z; 100Z; 32Z; 114Z; 111Z; 99Z; 107Z ] in spelled_is l q 0Z a n0; is_spelled_def l q stop n0;
  let n1 = [ 97Z; 108Z; 108Z; 117Z; 118Z; 105Z; 117Z; 109Z ] in spelled_is l q 0Z a n1; is_spelled_def l q stop n1;
  let n2 = [ 97Z; 108Z; 108Z; 117Z; 118Z; 105Z; 97Z; 108Z ] in spelled_is l q 0Z a n2; is_spelled_def l q stop n2;
  let t2 = { letters = n2; code = 1Z } :: [] in looked_up_def text t2;
  let t1 = { letters = n1; code = 1Z } :: t2 in looked_up_def text t1;
  let t0 = { letters = n0; code = 0Z } :: t1 in looked_up_def text t0;
  ()
let (class_is @ total) (l : word list) (q : t) (a : {a : word list | Latest_laws.words_stand l q a}) : {u : unit | looked_up (tidy 0Z a) (classes ()) = class_code l q (q + words a)} =
  let text = tidy 0Z a in let stop = q + words a in classes_def (); class_code_def l q stop;
  looked_up_def text [];
  let n0 = [ 115Z; 97Z; 102Z; 101Z ] in spelled_is l q 0Z a n0; is_spelled_def l q stop n0;
  let n1 = [ 115Z; 101Z; 109Z; 105Z; 32Z; 99Z; 114Z; 105Z; 116Z; 105Z; 99Z; 97Z; 108Z ] in spelled_is l q 0Z a n1; is_spelled_def l q stop n1;
  let n2 = [ 99Z; 114Z; 105Z; 116Z; 105Z; 99Z; 97Z; 108Z ] in spelled_is l q 0Z a n2; is_spelled_def l q stop n2;
  let n3 = [ 111Z; 118Z; 101Z; 114Z; 32Z; 101Z; 120Z; 112Z; 108Z; 111Z; 105Z; 116Z; 101Z; 100Z ] in spelled_is l q 0Z a n3; is_spelled_def l q stop n3;
  let n4 = [ 110Z; 111Z; 116Z; 32Z; 97Z; 115Z; 115Z; 101Z; 115Z; 115Z; 101Z; 100Z ] in spelled_is l q 0Z a n4; is_spelled_def l q stop n4;
  let n5 = [ 110Z; 111Z; 116Z; 32Z; 97Z; 99Z; 99Z; 101Z; 115Z; 115Z; 101Z; 100Z ] in spelled_is l q 0Z a n5; is_spelled_def l q stop n5;
  let t5 = { letters = n5; code = 4Z } :: [] in looked_up_def text t5;
  let t4 = { letters = n4; code = 4Z } :: t5 in looked_up_def text t4;
  let t3 = { letters = n3; code = 3Z } :: t4 in looked_up_def text t3;
  let t2 = { letters = n2; code = 2Z } :: t3 in looked_up_def text t2;
  let t1 = { letters = n1; code = 1Z } :: t2 in looked_up_def text t1;
  let t0 = { letters = n0; code = 0Z } :: t1 in looked_up_def text t0;
  ()
let (nothing_is @ total) (l : word list) (q : t) (a : {a : word list | Latest_laws.words_stand l q a}) : {u : unit | (same_letters (tidy 0Z a) [] || same_letters (tidy 0Z a) (no_data ())) === says_nothing l q (q + words a)} =
  let stop = q + words a in no_data_def (); says_nothing_def l q stop; spelled_is l q 0Z a []; is_spelled_def l q stop []; let n = [ 110Z; 111Z; 32Z; 100Z; 97Z; 116Z; 97Z ] in spelled_is l q 0Z a n; is_spelled_def l q stop n
(* The code of a name, and why it has none. *)
let (code_is @ total) (l : word list) (table : {k : t | 0Z <= k && k <= 1Z}) (p : t) (n : {n : name | name_here l p n && not (number_at l p = 0Z && bad_argument l (p + 1Z) 1Z 5Z)}) : {u : unit | code_of table n === over (code_reason l table p) (code_at l table p)} =
  name_here_def l p n; code_of_def table n; code_reason_def l table p; code_at_def l table p; name_end_def l p; let c = code_at l table p in no_answer_if_def (c < 0Z); let r = code_reason l table p in over_def r c; missing_def r; known_def c;
  match n with
  | Unnamed w -> word_is l (p + 1Z); bad_argument_def l (p + 1Z) 1Z 5Z; outside_def 1Z (number_at l (p + 1Z)) 5Z
  | Text a -> nothing_is l (p + 2Z) a; aquifer_is l (p + 2Z) a; class_is l (p + 2Z) a

(* {1 Refusals} *)

let rec (letters_are @ total) (l : word list) (q : t) (a : {a : word list | Latest_laws.words_stand l q a}) : {u : unit | are_letters a === not (bad_letters l q (q + words a))} =
  Latest_laws.words_stand_def l q a; words_def a; are_letters_def a; bad_letters_def l q (q + words a); amount_up a; match a with [] -> () | _ :: more -> amount_up more; argument_is l q 0Z 1_114_111Z; letters_are l (q + 1Z) more
let rec (names_wrong @ total) (l : word list) (p : t) (n : {n : name list | names_here l p n}) :
    {u : unit | let k = how_many_names n in 0Z <= k && short_names n === not (some_long_name l p k) && are_names n === not (some_bad_name l p k)} =
  let k = how_many_names n in names_here_def l p n; how_many_names_def n; short_names_def n; are_names_def n; some_long_name_def l p k; some_bad_name_def l p k; name_end_def l p;
  match n with
  | [] -> ()
  | x :: more -> names_wrong l (name_end l p) more; name_here_def l p x; (match x with Unnamed _ -> argument_is l (p + 1Z) 1Z 5Z | Text a -> letters_are l (p + 2Z) a)

(* {1 The answer} *)

let (code_told @ total) (a : t option list) (o : {o : t | 0Z <= o}) (r : t) (v : t) (more : {m : t option list | tail a o === put_code (over r v) m}) :
    {u : unit | is_figure a o r v && Rows_plain.is_fraction a (o + 2Z) r v 1Z && tail a (o + 5Z) === more && o + 5Z <= size a} =
  let c = over r v in put_code_def c more; over_def r v; missing_def r; known_def v; let later = if c.why <> 0Z then None :: None :: Some c.why :: more else c.v :: Some 1Z :: Some 0Z :: more in put_told a o c later; over_told a o r v;
  Rows_plain.is_fraction_def a (o + 2Z) r v 1Z; tail_step a (o + 2Z); tail_step a (o + 3Z); tail_step a (o + 4Z); gives_def a (o + 4Z) r; gives_def a (o + 2Z) v; gives_def a (o + 3Z) 1Z; is_none_def a (o + 2Z); is_none_def a (o + 3Z); reaches a (o + 4Z) r
let rec (codes_told @ total) (l : {l : word list | 0Z <= number_at l 1Z && number_at l 1Z <= 1Z}) (p : t) (n : {n : name list | names_here l p n && not (some_bad_name l p (how_many_names n))})
    (a : t option list) (o : {o : t | 0Z <= o && o <= size a && tail a o === codes (number_at l 1Z) n}) : {u : unit | names_say l a p (how_many_names n) o && size a = o + 5Z * how_many_names n} =
  let k = how_many_names n in let table = number_at l 1Z in names_wrong l p n; names_here_def l p n; how_many_names_def n; some_bad_name_def l p k; codes_def table n; names_say_def l a p k o; tail_size a o;
  match n with
  | [] -> ()
  | x :: more -> names_wrong l (name_end l p) more; code_is l table p x; name_says_def l a p o; code_told a o (code_reason l table p) (code_at l table p) (codes table more); codes_told l (name_end l p) more a (o + 5Z)

let (names_told @ total) (l : word list) : {u : unit | let a = names_reply l in settled (names_question l) (names_argument l) (names_size l) (names_range l) (names_says l a) a} =
  let a = names_reply l in settled_def (names_question l) (names_argument l) (names_size l) (names_range l) (names_says l a) a;
  names_reply_def l; names_question_def l; names_argument_def l; names_size_def l; names_range_def l; answer_is a; amount_up l; rest_at_def l 0Z; step l 0Z; step l 1Z; step l 2Z;
  match l with
  | _ :: _ :: _ :: rest ->
    word_is l 2Z; amount_rest l 3Z; amount_up rest; argument_is l 1Z 0Z 1Z; let n = number_at l 2Z in outside_def 1Z n 100_000Z;
    if is_number l 2Z && 0Z <= n then begin
      names_are l 3Z n;
      match names_of n rest with
      | No_names -> ()
      | Names (x, b) -> amount_def b; let e = names_end l 3Z n in amount_rest l e; (match b with [] -> () | _ :: more -> amount_up more); names_wrong l 3Z x;
        (match b with _ :: _ -> () | [] -> if names_argument l || names_size l || names_range l then () else begin names_says_def l a; size_def a; size_up (tail a 1Z); codes_told l 3Z x a 1Z end) end
    else ()
  | _ -> ()

(* {1 No other answer} *)

let rec (codes_more @ total) (l : word list) (a : t option list) (b : t option list) (p : t) (n : {n : t | 0Z <= n}) (o : {o : t | 0Z <= o && same_before a b o && names_say l a p n o && names_say l b p n o}) : {u : unit | same_before a b (o + 5Z * n)} =
  names_say_def l a p n o; names_say_def l b p n o;
  if n = 0Z then () else begin
    name_says_def l a p o; name_says_def l b p o; let r = code_reason l (number_at l 1Z) p in let c = code_at l (number_at l 1Z) p in figure_more a b o r c; Rows_laws.fraction_more a b (o + 2Z) r c 1Z; codes_more l a b (name_end l p) (n - 1Z) (o + 5Z) end
[@@decreases n]
let (names_one @ total) (l : {l : word list | names_question l}) (a : {a : t option list | gives a 0Z 0Z && names_says l a}) (b : {b : t option list | gives b 0Z 0Z && names_says l b}) : {u : unit | a === b} =
  names_question_def l; names_says_def l a; names_says_def l b; same_before_def a b 0Z; one_more a b 0Z 0Z; codes_more l a b 3Z (number_at l 2Z) 1Z; same_list a b
