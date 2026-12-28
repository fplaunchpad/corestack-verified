(* The codes of a text say what the second statement asks, the refusals included. *)
open Number_spec
open Pixel_spec
open Names_spec
open Codes_spec
open Plain
open Codes_plain
open Number_laws
open Names_laws

(* A file with the length of its two texts, and the text from place [i] on. *)
let[@def] texts (b : bytes) : bool =
  4 <= count b && 0 <= number b 1 && number b 1 <= 2 && 0 <= number b 2 && 0 <= number b 3 && number b 3 <= 10_000 && number b 2 <= count b && Iarray.length b = 8 * (4 + number b 2 + number b 3)
let (texts_told @ total) (b : bytes) : {u : unit | not (texts b) || (count b = 4 + number b 2 + number b 3 && spelled b = number b 2 && letters b = number b 3 && as_int (whole b 1) = number b 1)} =
  texts_def b; count_def b; if texts b then begin number_is b 1; number_is b 2; number_is b 3; spelled_def b; letters_def b end else ()
let[@def] rest_of (b : bytes) (i : int) : int list = chars b (4 + number b 2 + i) (number b 3 - i)
(* What stands at the front of the text from [i] on. *)
let (front_told @ total) (b : {b : bytes | texts b}) (i : {i : int | 0 <= i && i <= number b 3}) :
    {u : unit | letters b = number b 3 && (match rest_of b i with
      | [] -> i = number b 3
      | c :: later -> i < number b 3 && later === rest_of b (i + 1) && is_comma b i = (c = 44) && is_blank b i = (c = 32) && (not (-2_000_000 <= c && c <= 2_000_000) || letter b i = Bigint.of_int c)
          && (not (Bigint.( <= ) (-2_000_000Z) (letter b i) && Bigint.( <= ) (letter b i) 2_000_000Z) || letter b i = Bigint.of_int c))} =
  texts_def b; texts_told b; rest_of_def b i; rest_of_def b (i + 1); let p = 4 + number b 2 + i in chars_def b p (number b 3 - i);
  if i < number b 3 then begin number_is b p; letter_def b i; is_comma_def b i; is_blank_def b i end else ()

(* {1 The piece at a place} *)

let[@def] piece (b : bytes) (i : int) : int list = match cut (rest_of b i) with [] -> [] | w :: _ -> w
let[@def] pieces (b : bytes) (i : int) : int list list = match cut (rest_of b i) with [] -> [] | _ :: more -> more
let rec (cut_some @ total) (l : int list) : {u : unit | match cut l with [] -> false | _ -> true} = cut_def l; match l with [] -> () | _ :: later -> cut_some later
let (piece_told @ total) (b : {b : bytes | texts b}) (i : {i : int | 0 <= i && i <= number b 3}) :
    {u : unit | cut (rest_of b i) === piece b i :: pieces b i && (match rest_of b i with
      | [] -> i = number b 3 && piece b i === [] && pieces b i === []
      | c :: _ -> i < number b 3 && (if c = 44 then piece b i === [] && pieces b i === piece b (i + 1) :: pieces b (i + 1) else piece b i === c :: piece b (i + 1) && pieces b i === pieces b (i + 1)))} =
  front_told b i; let l = rest_of b i in cut_some l; cut_def l; piece_def b i; pieces_def b i;
  match l with [] -> () | _ :: later -> cut_some later; piece_def b (i + 1); pieces_def b (i + 1)
let rec (over_told @ total) (b : {b : bytes | texts b}) (i : {i : int | 0 <= i && i <= number b 3}) : {u : unit | over b i = (match back (piece b i) with [] -> true | _ -> false)} =
  front_told b i; piece_told b i; over_def b i; back_def (piece b i); if i < number b 3 then over_told b (i + 1) else ()
[@@decreases let i : int = i in let n : int = number b 3 in if 0 <= i && i <= n then n - i else 0]
(* The piece without its blanks at the end is a word when the word stands at the place. *)
let rec (word_told @ total) (b : {b : bytes | texts b}) (i : {i : int | 0 <= i && i <= number b 3}) (w : {w : int list | tidy w}) : {u : unit | word_at b i w = same (back (piece b i)) w} =
  front_told b i; piece_told b i; let p = piece b i in word_at_def b i w; same_def (back p) w; tidy_def w; back_def p;
  match w with
  | [] -> over_told b i
  | _ :: later -> if i < number b 3 then begin word_told b (i + 1) later; same_def [] later; let r = back (piece b (i + 1)) in same_def r later end else ()
[@@decreases let i : int = i in let n : int = number b 3 in if 0 <= i && i <= n then n - i else 0]

(* {1 The names from a place on}  When the place is inside a name, those behind it. *)

let[@def] names_from (b : bytes) (i : int) : int list list = names (if fresh b i then piece b i :: pieces b i else pieces b i)
let (names_told @ total) (b : {b : bytes | texts b}) (i : {i : int | 0 <= i && i <= number b 3}) :
    {u : unit | if i = number b 3 then names_from b i === [] else if a_name b i then names_from b i === back (piece b i) :: names_from b (i + 1) else names_from b i === names_from b (i + 1)} =
  front_told b i; piece_told b i; names_from_def b i; a_name_def b i; let p = piece b i in
  names_def (p :: pieces b i); front_def p; back_def p; names_def []; back_def [];
  if i < number b 3 then begin fresh_def b (i + 1); names_from_def b (i + 1); names_def (piece b (i + 1) :: pieces b (i + 1)) end else ()

(* {1 The names of the table at a place} *)

let[@def] word_here (b : bytes) (i : int) : int list = back (piece b i)
let[@def transparent] spot (b : bytes) (i : int) (t : int) : bool = texts b && 0 <= i && i <= number b 3 && 1 <= t && t <= 8
let (label_here @ total) (b : bytes) (t : int) (i : {i : int | spot b i t}) (j : {j : int | 0 <= j && j < labels t}) : {u : unit | word_at b i (label t j) = same (word_here b i) (label t j)} =
  label_tidy t j; word_told b i (label t j); word_here_def b i
(* A name of the table in the word. *)
let rec (is_named @ total) (t : int) (w : int list) (j : {j : int | 0 <= j && j < labels t && same w (label t j)}) (a : {a : int | 0 <= a && a <= j}) : {u : unit | is_name t a w} = is_name_def t a w; if a = j then () else is_named t w j (a + 1)
[@@decreases let j : int = j in let a : int = a in if 0 <= a && a <= j then j - a else 0]
let rec (is_known @ total) (b : bytes) (t : {t : int | 1 <= t && t <= 7}) (i : int) (c : {c : int | 0 <= c && c <= 13 && Names_plain.has_code t (Bigint.of_int c) && word_at b i (Names_plain.code_name t (Bigint.of_int c))}) (a : {a : int | 0 <= a && a <= c}) :
    {u : unit | known_at b t i a} = known_at_def b t i a; if a = c then () else is_known b t i c (a + 1)
[@@decreases let j : int = c in let a : int = a in if 0 <= a && a <= j then j - a else 0]
let rec (name_known @ total) (b : bytes) (t : {t : int | 1 <= t && t <= 7}) (i : {i : int | spot b i t}) (a : {a : int | 0 <= a}) : {u : unit | not (is_name t a (word_here b i)) || known_at b t i 0} =
  is_name_def t a (word_here b i); labels_def t;
  if a < labels t then begin label_here b t i a; has_a_code t a; let c = code_of_name t a in named t c; if same (word_here b i) (label t a) then is_known b t i c 0 else name_known b t i (a + 1) end else ()
[@@decreases let a : int = a in if 0 <= a && a <= 13 then 14 - a else 0]
let rec (known_named @ total) (b : bytes) (t : {t : int | 1 <= t && t <= 7}) (i : {i : int | spot b i t}) (c : {c : int | 0 <= c}) : {u : unit | not (known_at b t i c) || is_name t 0 (word_here b i)} =
  known_at_def b t i c;
  if c <= 13 then begin
    if Names_plain.has_code t (Bigint.of_int c) then begin named t c; let j = name_of t c in label_here b t i j; if same (word_here b i) (label t j) then is_named t (word_here b i) j 0 else () end else ();
    known_named b t i (c + 1) end else ()
[@@decreases let a : int = c in if 0 <= a && a <= 13 then 14 - a else 0]
let rec (none_behind @ total) (b : bytes) (i : int) (c : {c : int | 8 <= c}) : {u : unit | not (known_at b 8 i c)} = known_at_def b 8 i c; if c <= 13 then none_behind b i (c + 1) else ()
[@@decreases let a : int = c in if 0 <= a && a <= 13 then 14 - a else 0]
let rec (cover_known @ total) (b : bytes) (i : {i : int | spot b i 8}) (j : {j : int | 0 <= j && j <= 7}) : {u : unit | known_at b 8 i (j + 1) = is_name 8 j (word_here b i)} =
  labels_def 8; known_at_def b 8 i (j + 1); is_name_def 8 j (word_here b i); if j < 7 then begin land_named (j + 1) 0; label_here b 8 i j; cover_known b i (j + 1) end else none_behind b i 8
[@@decreases let a : int = j in if 0 <= a && a <= 7 then 8 - a else 0]
let (known_told @ total) (b : bytes) (t : int) (i : {i : int | spot b i t}) : {u : unit | known_at b t i 0 = is_name t 0 (word_here b i)} =
  if t = 8 then begin known_at_def b t i 0; cover_known b i 0 end else begin name_known b t i 0; known_named b t i 0 end

(* A name for a code in the word. *)
let rec (means_one @ total) (t : {t : int | 1 <= t && t <= 7}) (w : int list) (c : int) (a : {a : int | 0 <= a}) :
    {u : unit | means t a w c = (Names_plain.has_code t (Bigint.of_int c) && a <= name_of t c && name_of t c < labels t && same w (label t (name_of t c)))} =
  means_def t a w c; labels_def t; if a < labels t then begin one_code t a c; means_one t w c (a + 1) end else ()
[@@decreases let a : int = a in if 0 <= a && a <= 13 then 14 - a else 0]
let rec (cover_means @ total) (b : bytes) (i : {i : int | spot b i 8}) (c : int) (j : {j : int | 0 <= j && j <= 7}) : {u : unit | (Names_plain.has_code 8 (Bigint.of_int c) && land_at b i (Bigint.of_int c) (j + 1)) = means 8 j (word_here b i) c} =
  labels_def 8; land_at_def b i (Bigint.of_int c) (j + 1); means_def 8 j (word_here b i) c; if j < 7 then begin land_named (j + 1) c; label_here b 8 i j; cover_means b i c (j + 1) end else ()
[@@decreases let a : int = j in if 0 <= a && a <= 7 then 8 - a else 0]
let (means_told @ total) (b : bytes) (t : int) (i : {i : int | spot b i t}) (c : int) : {u : unit | code_at b t i (Bigint.of_int c) = means t 0 (word_here b i) c} =
  code_at_def b t i (Bigint.of_int c);
  if t = 8 then cover_means b i c 0 else begin means_one t (word_here b i) c 0; if Names_plain.has_code t (Bigint.of_int c) then begin named t c; label_here b t i (name_of t c) end else () end

(* {1 All names} *)

let rec (nobody @ total) (b : {b : bytes | texts b}) (i : {i : int | 0 <= i && i <= number b 3}) : {u : unit | no_name b i = (match names_from b i with [] -> true | _ -> false)} =
  texts_told b; no_name_def b i; names_told b i; if i < number b 3 then nobody b (i + 1) else ()
[@@decreases let i : int = i in let n : int = number b 3 in if 0 <= i && i <= n then n - i else 0]
let rec (stranger_told @ total) (b : bytes) (t : int) (i : {i : int | spot b i t}) (k : Bigint.t) : {u : unit | stranger b t i k = unknown t (names_from b i) k} =
  texts_told b; stranger_def b t i k; names_told b i; unknown_def t (names_from b i) k; if i < number b 3 then begin known_told b t i; word_here_def b i; stranger_told b t (i + 1) k; stranger_told b t (i + 1) (Bigint.add k 1Z) end else ()
[@@decreases let i : int = i in let n : int = number b 3 in if 0 <= i && i <= n then n - i else 0]
let rec (mark_told @ total) (b : bytes) (t : int) (i : {i : int | spot b i t}) (c : int) : {u : unit | has_mark b t i (Bigint.of_int c) = marked t (names_from b i) c} =
  texts_told b; has_mark_def b t i (Bigint.of_int c); names_told b i; marked_def t (names_from b i) c; if i < number b 3 then begin means_told b t i c; word_here_def b i; mark_told b t (i + 1) c end else ()
[@@decreases let i : int = i in let n : int = number b 3 in if 0 <= i && i <= n then n - i else 0]

(* {1 The fields} *)

let (codes_of_table @ total) (t : {t : int | 1 <= t && t <= 8}) (c : int) : {u : unit | Names_plain.has_code t (Bigint.of_int c) = (first_code t <= c && c <= last_code t) && 0 <= first_code t && last_code t <= 13} =
  Names_plain.has_code_def t (Bigint.of_int c); first_code_def t; last_code_def t
let rec (marks_told @ total) (b : bytes) (t : {t : int | spot b 0 t}) (c : {c : int | first_code t <= c}) : {u : unit | flags_say b t c (marks t (names_from b 0) c)} =
  let l = names_from b 0 in let a = marks t l c in codes_of_table t c; marks_def t l c; marks_def t l (c + 1); flags_say_def b t c a;
  if c <= 13 then begin mark_told b t 0 c; marks_told b t (c + 1) end else ()
[@@decreases let a : int = c in if 0 <= a && a <= 13 then 14 - a else 0]

(* The code before the first one has no field. *)
let (skip @ total) (b : bytes) (t : {t : int | 1 <= t && t <= 8}) (a : field list) : {u : unit | not (flags_say b t (first_code t) a) || flags_say b t 0 a} =
  first_code_def t; let f (c : int) : {u : unit | c < 0 || first_code t <= c || flags_say b t c a = flags_say b t (c + 1) a} = codes_of_table t c; flags_say_def b t c a in f 0; f 1; f 2; f 3; f 4

(* {1 The variable} *)

let rec (variable_told @ total) (b : {b : bytes | texts b}) (i : {i : int | 0 <= i && i <= number b 2}) (w : {w : int list | tidy w}) : {u : unit | variable_from b i w = same (chars b (4 + i) (number b 2 - i)) w} =
  texts_told b; texts_def b; let l = chars b (4 + i) (number b 2 - i) in chars_def b (4 + i) (number b 2 - i); variable_from_def b i w; same_def l w; tidy_def w;
  match w with [] -> () | _ :: later -> if i < number b 2 then begin number_is b (4 + i); variable_told b (i + 1) later end else ()
let (word_1 @ total) (u : unit) : {r : int list | r === [ 116; 111; 112; 115; 111; 105; 108 ] && tidy r} = on 116 (on 111 (on 112 (on 115 (on 111 (on 105 (last 108))))))
let (word_2 @ total) (u : unit) : {r : int list | r === [ 115; 117; 98; 115; 111; 105; 108 ] && tidy r} = on 115 (on 117 (on 98 (on 115 (on 111 (on 105 (last 108))))))
let (word_3 @ total) (u : unit) : {r : int list | r === [ 119; 97; 116; 101; 114 ] && tidy r} = on 119 (on 97 (on 116 (on 101 (last 114))))
let (word_4 @ total) (u : unit) : {r : int list | r === [ 100; 114; 97; 105; 110; 97; 103; 101 ] && tidy r} = on 100 (on 114 (on 97 (on 105 (on 110 (on 97 (on 103 (last 101)))))))
let (word_7 @ total) (u : unit) : {r : int list | r === [ 97; 115; 112; 101; 99; 116 ] && tidy r} = on 97 (on 115 (on 112 (on 101 (on 99 (last 116)))))
let (word_8 @ total) (u : unit) : {r : int list | r === [ 108; 97; 110; 100 ] && tidy r} = on 108 (on 97 (on 110 (last 100)))
let (table_told @ total) (b : {b : bytes | texts b}) : {u : unit | let t = table_of (chars b 4 (number b 2)) (number b 1) in its_table b = t && 0 <= t && t <= 8} =
  texts_def b; texts_told b; its_table_def b; table_of_def (chars b 4 (number b 2)) (number b 1);
  Names_plain.topsoil_word_def (); Names_plain.subsoil_word_def (); Names_plain.water_word_def (); Names_plain.drainage_word_def (); Names_plain.aspect_word_def (); Names_plain.land_word_def ();
  variable_told b 0 (word_1 ()); variable_told b 0 (word_2 ()); variable_told b 0 (word_3 ()); variable_told b 0 (word_4 ()); variable_told b 0 (word_7 ()); variable_told b 0 (word_8 ())

(* {1 The answer} *)

(* The order of the first three reasons, and when none of them holds. *)
let (length_told @ total) (b : bytes) : {u : unit | let drains = number b 1 in let m = number b 2 in let n = number b 3 in
      (count b < 4 || not (within 0Z (whole b 1) 2Z) || Bigint.( < ) (whole b 2) 0Z || Bigint.( < ) (whole b 3) 0Z) = (count b < 4 || drains < 0 || 2 < drains || m < 0 || n < 0)
      && (count b < 4 || (Bigint.( < ) 10_000Z (whole b 3) = (10_000 < n)
        && (m < 0 || n < 0 || 10_000 < n || Bigint.equal (Bigint.of_int (Iarray.length b)) (Bigint.mul 8Z (Bigint.add 4Z (Bigint.add (whole b 2) (whole b 3)))) = (m <= count b && Iarray.length b = 8 * (4 + m + n)))))} =
  count_def b; if 4 <= count b then begin number_is b 1; number_is b 2; number_is b 3 end else ()
let (codes_told @ total) (b : bytes) : {u : unit | codes_say b (codes b)} =
  let a = codes b in codes_def b; length_told b; texts_def b; codes_say_def b a; alone_def a 1Z; alone_def a 30Z; alone_def a 2Z; alone_def a 31Z; alone_def a 32Z;
  if texts b then begin
    let v = chars b 4 (number b 2) in let text = chars b (4 + number b 2) (number b 3) in let drains = number b 1 in codes_of_def v text drains; table_told b; let t = table_of v drains in
    let l = names (cut text) in names_from_def b 0; fresh_def b 0; piece_told b 0; rest_of_def b 0; let _ : {u : unit | l === names_from b 0} = () in
    nobody b 0;
    if t = 0 then () else begin
      stranger_told b t 0 0Z; let c = first_code t in codes_of_table t 0; marks_told b t c; skip b t (marks t l c) end end
  else ()
