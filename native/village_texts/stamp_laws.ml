(* Sections 3 and 8: the year of a stamp, the kind of a work and the classes by name, as plain_texts.ml reads them by the places of the line. *)
open Bigint
open Cell_spec
open Words_spec
open Question_spec
open Plain
open Plain_texts
open Place_laws
open Name_laws

(* The text [t] stands from place [i] up to and without [e]. *)
let[@def] is_from (l : word list) (i : t) (e : t) (t : t list) : bool = nums_at l i t && i + length t = e
let (from_step @ total) (l : word list) (i : t) (e : t) (t : {t : t list | is_from l i e t}) :
    {u : unit | match t with [] -> i = e | c :: r -> i < e && number_at l i = c && is_from l (i + 1Z) e r} =
  is_from_def l i e t; nums_at_def l i t; length_def t; match t with [] -> () | _ :: r -> length_up r; is_from_def l (i + 1Z) e r

(* {1 Spaces at the ends} *)

let rec (front_is @ total) (l : word list) (i : t) (e : t) (t : {t : t list | is_from l i e t}) :
    {u : unit | let s = front_spaces_off t in let j = past_spaces l i e in i <= j && j <= e && is_from l j e s} =
  from_step l i e t; front_spaces_off_def t; past_spaces_def l i e; match t with [] -> () | c :: r -> if c = 32Z then front_is l (i + 1Z) e r else ()
let rec (without_step @ total) (l : word list) (i : t) (e : {e : t | i < e}) :
    {u : unit | let j = without_spaces l (i + 1Z) e in i + 1Z <= j && j <= e && without_spaces l i e = (if j = i + 1Z && number_at l i = 32Z then i else j)} =
  without_spaces_def l i e; without_spaces_def l (i + 1Z) e; without_spaces_def l i i; without_spaces_def l i (i + 1Z); if i + 1Z < e then (if number_at l (e - 1Z) = 32Z then without_step l i (e - 1Z) else ()) else ()
[@@decreases if i < e then e - i else 0Z]
let rec (end_is @ total) (l : word list) (i : t) (e : t) (t : {t : t list | is_from l i e t}) : {u : unit | is_from l i (without_spaces l i e) (end_spaces_off t)} =
  from_step l i e t; end_spaces_off_def t; is_from_def l i (without_spaces l i e) (end_spaces_off t); nums_at_def l i (end_spaces_off t); length_def (end_spaces_off t); length_def []; nums_at_def l (i + 1Z) [];
  match t with
  | [] -> without_spaces_def l i e
  | c :: r -> without_step l i e; end_is l (i + 1Z) e r; let s = end_spaces_off r in is_from_def l (i + 1Z) (without_spaces l (i + 1Z) e) s; length_def s; (match s with [] -> () | _ :: q -> length_up q)

(* {1 Digits} *)

(* The number and the text behind it are those of the first [n] places, which are digits. *)
let[@def] is_front (l : word list) (i : t) (e : t) (n : t) (f : front) : bool @ ghost = ghost_ (match f with Not -> false | Front (v, r) -> v = worth_of l i n && is_from l (i + n) e r)
let rec (run_up @ total) (l : word list) (i : t) (e : t) : {u : unit | 0Z <= run l i e && (i > e || i + run l i e <= e)} = run_def l i e; if i < e then run_up l (i + 1Z) e else ()
[@@decreases if i < e then e - i else 0Z]
let (two_is @ total) (l : word list) (i : t) (e : t) (t : {t : t list | is_from l i e t}) : {u : unit | if run l i e < 2Z then two_digits t === Not else is_front l i e 2Z (two_digits t)} =
  from_step l i e t; two_digits_def t; run_def l i e; run_def l (i + 1Z) e; run_up l (i + 1Z) e; run_up l (i + 2Z) e; is_front_def l i e 2Z (two_digits t); worth_of_def l i 2Z; worth_of_def l i 1Z; worth_of_def l i 0Z;
  match t with [] -> () | c :: r -> is_figure_sign_def c; from_step l (i + 1Z) e r; (match r with [] -> () | d :: _ -> is_figure_sign_def d)
let (short_is @ total) (l : word list) (i : t) (e : t) (t : {t : t list | is_from l i e t}) :
    {u : unit | let n = run l i e in if n = 0Z then short_number t === Not else is_front l i e (if n = 1Z then 1Z else 2Z) (short_number t)} =
  from_step l i e t; short_number_def t; run_def l i e; run_def l (i + 1Z) e; run_up l (i + 1Z) e; run_up l (i + 2Z) e; is_front_def l i e 2Z (short_number t); is_front_def l i e 1Z (short_number t); worth_of_def l i 2Z; worth_of_def l i 1Z; worth_of_def l i 0Z;
  match t with [] -> () | c :: r -> is_figure_sign_def c; from_step l (i + 1Z) e r; (match r with [] -> () | d :: _ -> is_figure_sign_def d)
let (run_behind @ total) (l : word list) (i : t) (e : t) : {u : unit | run l i e < 2Z || run l (i + 2Z) e = run l i e - 2Z} =
  run_def l i e; run_def l (i + 1Z) e; run_up l (i + 1Z) e; run_up l (i + 2Z) e
let (four_is @ total) (l : word list) (i : t) (e : t) (t : {t : t list | is_from l i e t}) : {u : unit | if run l i e < 4Z then four_digits t === Not else is_front l i e 4Z (four_digits t)} =
  four_digits_def t; two_is l i e t; run_behind l i e; is_front_def l i e 2Z (two_digits t); is_front_def l i e 4Z (four_digits t);
  match two_digits t with
  | Not -> ()
  | Front (_, r) -> two_is l (i + 2Z) e r; is_front_def l (i + 2Z) e 2Z (two_digits r); worth_of_def l i 4Z; worth_of_def l i 3Z; worth_of_def l i 2Z; worth_of_def l i 1Z; worth_of_def l i 0Z; let j = i + 2Z in worth_of_def l j 2Z; worth_of_def l j 1Z; worth_of_def l j 0Z
(* Behind a run stands no digit. *)
let rec (run_ends @ total) (l : word list) (i : t) (e : t) : {u : unit | let j = i + run l i e in e <= j || outside 48Z (number_at l j) 57Z} = run_def l i e; if i < e && not (outside 48Z (number_at l i) 57Z) then run_ends l (i + 1Z) e else ()
[@@decreases if i < e then e - i else 0Z]
let (year_is @ total) (l : word list) (i : t) (e : t) (t : {t : t list | is_from l i e t}) :
    {u : unit | let n = run l i e in if n < 2Z then year_number t === Not else match year_number t with Not -> false | Front (y, r) -> let w = if n < 4Z then 2Z else 4Z in y = (if n < 4Z then 2_000Z else 0Z) + worth_of l i w && is_from l (i + w) e r} =
  year_number_def t; four_is l i e t; two_is l i e t; is_front_def l i e 4Z (four_digits t); is_front_def l i e 2Z (two_digits t)
let (sign_is_at @ total) (l : word list) (i : t) (e : t) (t : {t : t list | is_from l i e t}) (c : t) :
    {u : unit | match behind_sign c t with Not -> not (sign_at l i e c) | Front (_, r) -> sign_at l i e c && is_from l (i + 1Z) e r} = from_step l i e t; behind_sign_def c t; sign_at_def l i e c
let (follow_is @ total) (l : word list) (i : t) (e : t) (t : {t : t list | is_from l i e t}) (clock : bool) : {u : unit | may_follow clock t === (e <= i || number_at l i = 32Z || (clock && number_at l i = 84Z))} =
  from_step l i e t; may_follow_def clock t

(* {1 The month by its name} *)

let (letters_are @ total) (a : t) (n : {n : t | 1Z <= n && n <= 26Z}) : {u : unit | is_letter a n === (small_letter a = 96Z + n)} = is_letter_def a n; small_letter_def a
let (month_is @ total) (a : t) (b : t) (c : t) (m : {m : t | 1Z <= m && m <= 12Z}) (x : {x : t | 1Z <= x && x <= 26Z}) (y : {y : t | 1Z <= y && y <= 26Z}) (z : {z : t | 1Z <= z && z <= 26Z && month_name m === [ 96Z + x; 96Z + y; 96Z + z ]}) :
    {u : unit | same_list (month_name m) [ small_letter a; small_letter b; small_letter c ] === (is_letter a x && is_letter b y && is_letter c z)} =
  letters_are a x; letters_are b y; letters_are c z; same_is (month_name m) [ small_letter a; small_letter b; small_letter c ]
let (named_is @ total) (l : word list) (i : t) : {u : unit | month_from 1Z [ small_letter (number_at l i); small_letter (number_at l (i + 1Z)); small_letter (number_at l (i + 2Z)) ] = month_named l i} =
  let a = number_at l i in let b = number_at l (i + 1Z) in let c = number_at l (i + 2Z) in let s = [ small_letter a; small_letter b; small_letter c ] in
  month_named_def l i;
  let one (m : {m : t | 1Z <= m && m <= 12Z}) (x : {x : t | 1Z <= x && x <= 26Z}) (y : {y : t | 1Z <= y && y <= 26Z}) (z : {z : t | 1Z <= z && z <= 26Z && month_name m === [ 96Z + x; 96Z + y; 96Z + z ]}) :
      {u : unit | month_from m s = (if three_letters l i x y z then m else month_from (m + 1Z) s)} = month_from_def m s; month_is a b c m x y z; three_letters_def l i x y z in
  month_name_def 1Z; one 1Z 10Z 1Z 14Z; month_name_def 2Z; one 2Z 6Z 5Z 2Z; month_name_def 3Z; one 3Z 13Z 1Z 18Z; month_name_def 4Z; one 4Z 1Z 16Z 18Z; month_name_def 5Z; one 5Z 13Z 1Z 25Z; month_name_def 6Z; one 6Z 10Z 21Z 14Z;
  month_name_def 7Z; one 7Z 10Z 21Z 12Z; month_name_def 8Z; one 8Z 1Z 21Z 7Z; month_name_def 9Z; one 9Z 19Z 5Z 16Z; month_name_def 10Z; one 10Z 15Z 3Z 20Z; month_name_def 11Z; one 11Z 14Z 15Z 22Z; month_name_def 12Z; one 12Z 4Z 5Z 3Z; month_from_def 13Z s
let (word_is @ total) (l : word list) (i : t) (e : t) (t : {t : t list | is_from l i e t}) :
    {u : unit | match month_word t with Not -> e < i + 3Z || month_named l i = 0Z | Front (m, r) -> i + 3Z <= e && m = month_named l i && m <> 0Z && is_from l (i + 3Z) e r} =
  from_step l i e t; month_word_def t; named_is l i;
  match t with [] -> () | _ :: r -> from_step l (i + 1Z) e r; (match r with [] -> () | _ :: r -> from_step l (i + 2Z) e r)
(* A name of a month begins with no digit. *)
let (word_no_digit @ total) (l : word list) (i : t) (e : t) : {u : unit | run l i e = 0Z || month_named l i = 0Z} =
  run_def l i e; let c = number_at l i in month_named_def l i; three_letters_def l i 10Z 1Z 14Z; three_letters_def l i 6Z 5Z 2Z; three_letters_def l i 13Z 1Z 18Z; three_letters_def l i 1Z 16Z 18Z; three_letters_def l i 13Z 1Z 25Z; three_letters_def l i 10Z 21Z 14Z; three_letters_def l i 10Z 21Z 12Z;
  three_letters_def l i 1Z 21Z 7Z; three_letters_def l i 19Z 5Z 16Z; three_letters_def l i 15Z 3Z 20Z; three_letters_def l i 14Z 15Z 22Z; three_letters_def l i 4Z 5Z 3Z;
  is_letter_def c 10Z; is_letter_def c 6Z; is_letter_def c 13Z; is_letter_def c 1Z; is_letter_def c 19Z; is_letter_def c 15Z; is_letter_def c 14Z; is_letter_def c 4Z; run_up l (i + 1Z) e

(* {1 The forms} *)

(* The date is the day [x], and none is the day of zeros. *)
let[@def] is_said (d : date) (x : day) : bool = match d with Date (y, m, d) -> x.year = y && x.month = m && x.date = d | No_date -> x.year = 0Z && x.month = 0Z && x.date = 0Z
let (form_a_is @ total) (l : word list) (i : t) (e : t) (t : {t : t list | is_from l i e t}) (sign : {s : t | s = 45Z || s = 47Z}) :
    {u : unit | if run l i e = 4Z && sign_at l (i + 4Z) e sign then is_said (form_a sign t) (year_first l i e) else form_a sign t === No_date} =
  form_a_def sign t; year_first_def l i e; four_is l i e t; run_ends l i e; nothing_def (); is_said_def (form_a sign t) (year_first l i e); is_front_def l i e 4Z (four_digits t);
  match four_digits t with
  | Not -> ()
  | Front (_, r) ->
    run_def l i e; run_def l (i + 1Z) e; run_def l (i + 2Z) e; run_def l (i + 3Z) e; run_def l (i + 4Z) e; run_up l (i + 5Z) e; sign_at_def l (i + 4Z) e sign;
    let p = i + 4Z in sign_is_at l p e r sign; sign_at_def l p e (number_at l p);
    (match behind_sign sign r with
     | Not -> ()
     | Front (_, r) ->
       let p = p + 1Z in short_is l p e r; run_ends l p e; let m = run l p e in run_up l p e; is_front_def l p e 1Z (short_number r); is_front_def l p e 2Z (short_number r); run_def l p e; run_def l (p + 1Z) e; run_def l (p + 2Z) e; run_up l (p + 1Z) e; run_up l (p + 2Z) e; run_up l (p + 3Z) e;
       (match short_number r with
        | Not -> ()
        | Front (_, r) ->
          let p = p + (if m = 1Z then 1Z else 2Z) in sign_is_at l p e r sign; sign_at_def l p e sign;
          (match behind_sign sign r with
           | Not -> ()
           | Front (_, r) ->
             let p = p + 1Z in short_is l p e r; run_ends l p e; let d = run l p e in run_up l p e; is_front_def l p e 1Z (short_number r); is_front_def l p e 2Z (short_number r); run_def l p e; run_def l (p + 1Z) e; run_def l (p + 2Z) e; run_up l (p + 1Z) e; run_up l (p + 2Z) e; run_up l (p + 3Z) e;
             (match short_number r with Not -> () | Front (_, r) -> follow_is l (p + (if d = 1Z then 1Z else 2Z)) e r true))))
let (runs @ total) (l : word list) (p : t) (e : t) : {u : unit | let r = run l p e in 0Z <= r && (r = 0Z || (p < e && r = 1Z + run l (p + 1Z) e && not (outside 48Z (number_at l p) 57Z))) && (r < 2Z || (p + 1Z < e && r = 2Z + run l (p + 2Z) e)) && (e <= p + r || outside 48Z (number_at l (p + r)) 57Z)} =
  run_def l p e; run_def l (p + 1Z) e; run_up l p e; run_up l (p + 1Z) e; run_up l (p + 2Z) e; run_ends l p e
(* Behind the month: a minus and the year. *)
let (tail_is @ total) (l : word list) (q : t) (e : t) (t : {t : t list | is_from l q e t}) :
    {u : unit | let k = q + 1Z in let y = run l k e in let f = (match behind_sign 45Z t with Not -> Not | Front (_, r) -> year_number r) in
      match f with
      | Not -> not (sign_at l q e 45Z && (y = 2Z || y = 4Z))
      | Front (v, r) -> may_follow false r === (sign_at l q e 45Z && (y = 2Z || y = 4Z) && (e <= k + y || number_at l (k + y) = 32Z)) && (not (y = 2Z || y = 4Z) || v = (if y = 2Z then 2_000Z else 0Z) + worth_of l k y)} =
  sign_is_at l q e t 45Z; let k = q + 1Z in let y = run l k e in
  match behind_sign 45Z t with
  | Not -> ()
  | Front (_, r) -> year_is l k e r; runs l k e; runs l (k + 2Z) e; run_ends l k e; (match year_number r with Not -> () | Front (_, r) -> let p = k + (if y < 4Z then 2Z else 4Z) in follow_is l p e r false; runs l p e)
(* The month in digits, or by its name, in front of the tail. *)
let (form_b_is @ total) (l : word list) (i : t) (e : t) (t : {t : t list | is_from l i e t}) (word : bool) :
    {u : unit | let named = run l (i + run l i e + 1Z) e = 0Z in if named === word then is_said (form_b word t) (day_first l i e) else form_b word t === No_date} =
  form_b_def word t; day_first_def l i e; short_is l i e t; runs l i e; nothing_def (); is_said_def (form_b word t) (day_first l i e); is_front_def l i e 1Z (short_number t); is_front_def l i e 2Z (short_number t);
  let d = run l i e in
  match short_number t with
  | Not -> ()
  | Front (_, r) ->
    let p = i + (if d = 1Z then 1Z else 2Z) in sign_is_at l p e r 45Z; runs l p e; sign_at_def l p e 45Z;
    (match behind_sign 45Z r with
     | Not -> ()
     | Front (_, r) ->
       let j = p + 1Z in let n = run l j e in runs l j e;
       if word then begin
         word_is l j e r; word_no_digit l j e;
         match month_word r with Not -> sign_at_def l (j + 3Z) e 45Z | Front (_, r) -> tail_is l (j + 3Z) e r end
       else begin
         short_is l j e r; is_front_def l j e 1Z (short_number r); is_front_def l j e 2Z (short_number r);
         match short_number r with
         | Not -> ()
         | Front (_, r) -> let q = j + (if n = 1Z then 1Z else 2Z) in tail_is l q e r; runs l q e; sign_at_def l q e 45Z end)

(* {1 A stamp} *)

let (date_is @ total) (l : word list) (i : t) (e : t) (t : {t : t list | is_from l i e t}) : {u : unit | is_said (date_of t) (if run l i e = 4Z then year_first l i e else day_first l i e)} =
  let a = form_a 45Z t in let b = form_a 47Z t in let c = form_b false t in let d = form_b true t in
  date_of_def t; form_a_is l i e t 45Z; form_a_is l i e t 47Z; form_b_is l i e t false; form_b_is l i e t true; or_date_def c d; or_date_def b (or_date c d); or_date_def a (or_date b (or_date c d));
  let x = if run l i e = 4Z then year_first l i e else day_first l i e in is_said_def a x; is_said_def b x; is_said_def c x; is_said_def d x; is_said_def (date_of t) x;
  let p = i + 4Z in sign_at_def l p e 45Z; sign_at_def l p e 47Z; year_first_def l i e; sign_at_def l p e (number_at l p); nothing_def (); day_first_def l i e; runs l i e;
  form_b_def false t; form_b_def true t; short_is l i e t; is_front_def l i e 2Z (short_number t); is_front_def l i e 1Z (short_number t);
  match short_number t with Not -> () | Front (_, r) -> runs l (i + 2Z) e; sign_is_at l (i + (if run l i e = 1Z then 1Z else 2Z)) e r 45Z; sign_at_def l (i + 2Z) e 45Z

(* The first sign that is left in front is no space, so something is left when the end has gone too. *)
let rec (front_first @ total) (t : t list) : {u : unit | match front_spaces_off t with [] -> true | c :: _ -> c <> 32Z} = front_spaces_off_def t; match t with [] -> () | c :: r -> if c = 32Z then front_first r else ()
let (end_nothing @ total) (t : t list) : {u : unit | match t with [] -> end_spaces_off t === [] | c :: _ -> c = 32Z || (match end_spaces_off t with [] -> false | _ -> true)} = end_spaces_off_def t
let (day_is_date @ total) (x : day) : {u : unit | is_day x === is_date x.year x.month x.date} = Calendar_laws.day_is x
let (stamp_is @ total) (l : word list) (p : t) (b : {b : bag | bag_stands l p b}) :
    {u : unit | let f = year_of b in f.why = why_year l p && f.v = (if f.why = 0Z then (stamp_day l p).year else gone ())} =
  bag_stands_def l p b; year_of_def b; why_year_def l p; stamp_day_def l p; missing_def 4Z; missing_def 6Z; let e = behind_bag l p in
  match b with
  | Blank -> past_spaces_def l (p + 1Z) e
  | Full t ->
    is_from_def l (p + 1Z) e t; front_is l (p + 1Z) e t; let s = front_spaces_off t in let i = past_spaces l (p + 1Z) e in end_is l i e s; let q = end_spaces_off s in let j = without_spaces l i e in
    from_step l i e s; from_step l i j q; without_spaces_def l i e; front_first t; end_nothing s;
    (match q with
     | [] -> ()
     | _ :: _ -> date_is l i j q; let x = stamp_day l p in is_said_def (date_of q) x; day_is_date x; (match date_of q with Date (y, _, _) -> known_def y | No_date -> ()))

(* {1 The kind of a work, and the classes by name} *)

let (work_names @ total) (k : {k : t | 1Z <= k && k <= 7Z}) : {u : unit | kind_name k === work_name k} = kind_name_def k; work_name_def k
let rec (kind_is @ total) (l : word list) (p : t) (b : {b : bag | bag_stands l p b}) (k : {k : t | 1Z <= k}) : {u : unit | (match b with Blank -> 0Z | Full t -> kind_from k (tidy t)) = work_kind l p k} =
  work_kind_def l p k; if 7Z < k then (match b with Blank -> () | Full t -> kind_from_def k (tidy t)) else begin
    let name = work_name k in work_names k; work_name_def k; says_def l p name; says_is l p b name; said_of_def b; kind_is l p b (k + 1Z); match b with Blank -> () | Full t -> kind_from_def k (tidy t); same_is (kind_name k) (tidy t) end
[@@decreases if 7Z < k then 0Z else 8Z - k]
let (class_is @ total) (l : word list) (p : t) (b : {b : bag | bag_stands l p b}) :
    {u : unit | let c = class_by_name b in let n = named_class l p in c.why = (if n = 0Z then 4Z else if n = -1Z then 6Z else 0Z) && c.v = (if c.why = 0Z then n else gone ()) && -1Z <= n && n <= 3Z} =
  let t = said_of b in let high = [ 104Z; 105Z; 103Z; 104Z ] in let medium = [ 109Z; 101Z; 100Z; 105Z; 117Z; 109Z ] in let low = [ 108Z; 111Z; 119Z ] in
  class_by_name_def b; named_class_def l p; missing_def 4Z; missing_def 6Z; known_def 1Z; known_def 2Z; known_def 3Z; said_of_def b; no_data_def (); no_data__def ();
  says_is l p b high; says_is l p b medium; says_is l p b low; says_is l p b []; says_is l p b (no_data ()); same_is high t; same_is medium t; same_is low t; same_is [] t; same_is (no_data ()) t
