(* Section 4 a second time. Nothing of the definition is used but the types of a text, an aquifer and the choices. A word is not taken out of
   its text here: it is a place where one begins, and two words are compared letter by letter in their texts. *)
open Bigint
open Letters_spec
open Rock_spec

(* {1 Letters} *)

(* Large and small A to Z are the same letter. *)
let[@def] same_letter (c : t) (d : t) : bool = c = d || (65Z <= c && c <= 90Z && d - c = 32Z) || (65Z <= d && d <= 90Z && c - d = 32Z)
(* 40 to 42 are both brackets and the star, 44 and 45 the comma and the minus. *)
let[@def] is_gap (c : t) : bool = (40Z <= c && c <= 45Z && c <> 43Z) || c = 47Z || c = 92Z || c = 32Z || c = 38Z
let[@def] over (l : letters) : bool = match l with [] -> true | c :: _ -> is_gap c

(* {1 Words}  Of two texts, from some place on in each. *)

(* The word that goes on here is the same in both, up to its end. *)
let[@def] rec same_word (a : letters) (b : letters) : bool =
  match a, b with c :: a', d :: b' -> if over a || over b then over a && over b else same_letter c d && same_word a' b' | _ -> over a && over b
(* The word that goes on in [a] stands in [b] from here on, and [b] may go on behind it. *)
let[@def] rec along (a : letters) (b : letters) : bool = over a || (match a, b with c :: a, d :: b -> same_letter c d && along a b | _ -> false)
(* One of the words that begin in [b] is the one of [a]. A word begins at the front of a text and behind a gap; [fresh] says so of [b]. *)
let[@def] rec has_word (a : letters) (b : letters) (fresh : bool) : bool = (fresh && same_word a b) || (match b with [] -> false | d :: rest -> has_word a rest (is_gap d))
let[@def] rec has_part (a : letters) (b : letters) : bool = along a b || (match b with [] -> false | _ :: rest -> has_part a rest)

let[@def] is_little (a : letters) : bool =
  same_word a [ 119Z; 105Z; 116Z; 104Z ] || same_word a [ 111Z; 114Z ] || same_word a [ 111Z; 102Z ] || same_word a [ 116Z; 111Z ] || same_word a [ 105Z; 110Z ] || same_word a [ 97Z; 110Z; 100Z ]

(* The word that begins at the front of [l] counts. Of a word that comes again only the last one does. *)
let[@def] counts (k : choices) (l : letters) (b : letters) : bool =
  not (k.skip && is_little l) && not (k.once && (match l with [] -> false | _ :: rest -> has_word l rest false)) && (match k.how with Word -> has_word l b true | Part -> has_part l b)
let[@def] rec tally (k : choices) (l : letters) (fresh : bool) (b : letters) : t =
  match l with [] -> 0Z | c :: rest -> tally k rest (is_gap c) b + (if fresh && not (is_gap c) && counts k l b then 1Z else 0Z)
let[@def] shared (k : choices) (w : words) (v : words) : t = match w, v with Text l, Text b -> tally k l true b | _ -> 0Z

(* {1 The points of an aquifer} *)

type texts = { of_group : words; of_name : words; of_age : words }
let[@def] rec allowed (may : t list) (n : t) : bool = match may with [] -> false | v :: rest -> v - n = 0Z || allowed rest n
let[@def] match_ (k : choices) (r : texts) (a : aquifer) : t =
  shared k r.of_group a.principal + shared k r.of_group a.major + shared k r.of_name a.principal + shared k r.of_name a.major
(* 0 for one that is out or not allowed. *)
let[@def] points (k : choices) (r : texts) (may : t list) (n : t) (a : aquifer) : t =
  if 1Z <= match_ k r a && allowed may n then match_ k r a + shared k r.of_age a.age else 0Z
let[@def] is_class (factor : t) (cls : t) : bool =
  if factor = -1Z then cls = -1Z else (cls = 1Z && 1_501Z <= factor) || (cls = 2Z && 1_000Z <= factor && factor <= 1_500Z) || (cls = 3Z && factor <= 999Z)

(* {1 The answer} *)

(* From aquifer [i] on: none has more points than [best], none in front of number [n] has as many, and number [n] has them and is of this class. *)
let[@def] rec none_better (k : choices) (r : texts) (may : t list) (l : aquifer list) (i : t) (n : t) (best : t) (cls : t) : bool =
  match l with
  | [] -> true
  | a :: rest ->
    let p = points k r may i a in
    p <= best && (n <= i || p < best) && (i <> n || (p = best && is_class a.factor cls)) && none_better k r may rest (i + 1Z) n best cls
let[@def] rec another (k : choices) (r : texts) (may : t list) (l : aquifer list) (i : t) (best : t) (cls : t) : bool =
  match l with [] -> false | a :: rest -> (points k r may i a = best && not (is_class a.factor cls)) || another k r may rest (i + 1Z) best cls
let[@def] rec reaches (l : aquifer list) (n : t) : bool = match l with [] -> false | _ :: rest -> n = 1Z || (1Z < n && reaches rest (n - 1Z))
let[@def] rock_right (k : choices) (r : texts) (may : t list) (l : aquifer list) (a : t list) : bool =
  match a with
  | [ n; best; cls; open_ ] ->
    none_better k r may l 1Z n best cls && (if n = 0Z then best = 0Z && cls = -1Z else reaches l n && 1Z <= best)
    && (if open_ = 1Z then n <> 0Z && another k r may l 1Z best cls else open_ = 0Z && (n = 0Z || not (another k r may l 1Z best cls)))
  | _ -> false

(* {1 Refusals} *)

let[@def] rec some_out (low : t) (high : t) (l : t list) : bool = match l with [] -> false | v :: rest -> v < low || high < v || some_out low high rest
let[@def] rec some_factor (l : aquifer list) : bool = match l with [] -> false | a :: rest -> a.factor <= -2Z || 10_001Z <= a.factor || some_factor rest
let[@def] rec some_text (l : aquifer list) : bool = match l with [] -> false | a :: rest -> Yield_plain.some_long [ a.principal; a.major; a.age ] || some_text rest
let[@def] rec many_aquifers (l : aquifer list) (left : t) : bool = match l with [] -> left < 0Z | _ :: rest -> many_aquifers rest (left - 1Z)
let[@def] rock_long (r : texts) (l : aquifer list) (may : t list) : bool =
  many_aquifers l 1_000_000Z || Yield_plain.is_long may 1_000_000Z || Yield_plain.some_long [ r.of_group; r.of_name; r.of_age ] || some_text l
