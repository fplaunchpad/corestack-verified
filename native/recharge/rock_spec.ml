(* Section 4, the class of a rock from the aquifer that fits it best. Definition. *)
open Bigint
open Letters_spec

(* {1 Words of a text} *)

let[@def] small (c : t) : t = if 65Z <= c && c <= 90Z then c + 32Z else c
(* A blank, a comma, a slash of both kinds, both brackets, the sign for "and", a star and a minus. *)
let[@def] cuts (c : t) : bool = c = 32Z || c = 44Z || c = 47Z || c = 92Z || c = 40Z || c = 41Z || c = 38Z || c = 42Z || c = 45Z
(* The pieces between the cuts in small letters, empty ones too. *)
let[@def] rec pieces (l : letters) : letters list =
  match l with
  | [] -> [ [] ]
  | c :: rest -> (match pieces rest with [] -> [] | w :: more -> if cuts c then [] :: w :: more else (small c :: w) :: more)
let[@def] rec all_small (l : letters) : letters = match l with [] -> [] | c :: rest -> small c :: all_small rest

let[@def] rec is_among (w : letters) (l : letters list) : bool = match l with [] -> false | v :: rest -> same w v || is_among w rest
let[@def] empty (w : letters) : bool = match w with [] -> true | _ -> false
let[@def] little_words (u : unit) : letters list =
  [ [ 97Z; 110Z; 100Z ] (* and *); [ 105Z; 110Z ] (* in *); [ 111Z; 102Z ] (* of *); [ 111Z; 114Z ] (* or *); [ 116Z; 111Z ] (* to *); [ 119Z; 105Z; 116Z; 104Z ] (* with *) ]

type how = Word | Part
type choices = { how : how; skip : bool; once : bool }

(* Which of the pieces are the words of a text of the rock. Of a word that comes more than once the last one is kept. *)
let[@def] rec kept (c : choices) (l : letters list) : letters list =
  match l with
  | [] -> []
  | w :: rest -> if empty w || (c.skip && is_among w (little_words ())) || (c.once && is_among w rest) then kept c rest else w :: kept c rest
let[@def] words_of (c : choices) (w : words) : letters list = match w with Gone -> [] | Text l -> kept c (pieces l)

(* {1 Hits} *)

let[@def] rec begins (w : letters) (l : letters) : bool = match w with [] -> true | c :: w -> (match l with [] -> false | d :: l -> c = d && begins w l)
(* [w] stands somewhere in [l]. *)
let[@def] rec stands_in (w : letters) (l : letters) : bool = begins w l || (match l with [] -> false | _ :: rest -> stands_in w rest)
let[@def] is_found (how : how) (w : letters) (l : letters) : bool = match how with Word -> is_among w (pieces l) | Part -> stands_in w (all_small l)
let[@def] rec found (how : how) (ws : letters list) (l : letters) : t =
  match ws with [] -> 0Z | w :: rest -> (if is_found how w l then 1Z else 0Z) + found how rest l
let[@def] hits (how : how) (ws : letters list) (text : words) : t = match text with Gone -> 0Z | Text l -> found how ws l

(* {1 The best aquifer} *)

type aquifer = { principal : words; major : words; age : words; factor : t }
(* The words of the three texts of a rock. *)
type rock = { of_how : how; groups : letters list; names : letters list; ages : letters list }

let[@def] fit (r : rock) (a : aquifer) : t =
  hits r.of_how r.groups a.principal + hits r.of_how r.names a.major + hits r.of_how r.names a.principal + hits r.of_how r.groups a.major
let[@def] rec is_in (k : t) (may : t list) : bool = match may with [] -> false | v :: rest -> k = v || is_in k rest
(* The score of aquifer [k], and 0 for one that is out or that this rock may not get. *)
let[@def] score (r : rock) (may : t list) (k : t) (a : aquifer) : t =
  let f = fit r a in if f <> 0Z && is_in k may then f + hits r.of_how r.ages a.age else 0Z

(* -1 is a factor or a class that is missing. *)
let[@def] class_of (factor : t) : t = if factor = -1Z then -1Z else if factor < 1_000Z then 3Z else if factor <= 1_500Z then 2Z else 1Z

(* The number of the aquifer, its score and its class. *)
type chosen = { number : t; best : t; cls : t }
(* The first with the highest score of those from number [k] on. *)
let[@def] rec choose (r : rock) (may : t list) (l : aquifer list) (k : t) : chosen =
  match l with
  | [] -> { number = 0Z; best = 0Z; cls = -1Z }
  | a :: rest ->
    let later = choose r may rest (k + 1Z) in let s = score r may k a in
    if 0Z < s && later.best <= s then { number = k; best = s; cls = class_of a.factor } else later
let[@def] rec is_open (r : rock) (may : t list) (l : aquifer list) (k : t) (c : chosen) : bool =
  match l with [] -> false | a :: rest -> (0Z < c.best && class_of a.factor <> c.cls && score r may k a = c.best) || is_open r may rest (k + 1Z) c

let[@def] rock_figures (r : rock) (may : t list) (l : aquifer list) : t list =
  let c = choose r may l 1Z in [ c.number; c.best; c.cls; (if is_open r may l 1Z c then 1Z else 0Z) ]

(* {1 Refusals} *)

let[@def] rec texts_short (l : aquifer list) : bool = match l with [] -> true | a :: rest -> is_short a.principal && is_short a.major && is_short a.age && texts_short rest
let[@def] rec factors_right (l : aquifer list) : bool = match l with [] -> true | a :: rest -> -1Z <= a.factor && a.factor <= 10_000Z && factors_right rest
let[@def] rec all_between (low : t) (high : t) (l : t list) : bool = match l with [] -> true | v :: rest -> low <= v && v <= high && all_between low high rest
let[@def] rec aquifers (l : aquifer list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + aquifers rest
