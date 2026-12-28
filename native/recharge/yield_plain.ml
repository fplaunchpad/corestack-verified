(* Section 7 a second time. Nothing of the definition is used but the types of a text and of the two choices. *)
open Bigint
open Letters_spec

(* {1 The table}  Each row says how its text is spelled, sign after sign, and its lowest and highest yield, which are -1 for no yield. *)

type sign = Digit of t | Point | Blank | Minus | Percent | Upto | Up | To | Not | Explored
let[@def] spelled (s : sign) : letters =
  match s with
  | Digit d -> [ 48Z + d ]
  | Point -> [ 46Z ]
  | Blank -> [ 32Z ]
  | Minus -> [ 45Z ]
  | Percent -> [ 37Z ]
  | Upto -> [ 85Z; 112Z; 116Z; 111Z ]
  | Up -> [ 85Z; 112Z ]
  | To -> [ 116Z; 111Z ]
  | Not -> [ 78Z; 111Z; 116Z ]
  | Explored -> [ 69Z; 120Z; 112Z; 108Z; 111Z; 114Z; 101Z; 100Z ]
type entry = { text : sign list; low : t; high : t }
let[@def] without (more : entry list) : entry list =
  { text = []; low = -1Z; high = -1Z } ::
  { text = [ Minus ]; low = -1Z; high = -1Z } ::
  { text = [ Not; Blank; Explored ]; low = -1Z; high = -1Z } ::
  more
let[@def] up_to_1_5 (more : entry list) : entry list =
  let d (n : t) = Digit n in
  { text = [ Upto; Blank; d 1Z; Percent ]; low = 100Z; high = 100Z } ::
  { text = [ Upto; Blank; d 1Z; Point; d 2Z; Percent ]; low = 120Z; high = 120Z } ::
  { text = [ Upto; Blank; d 1Z; Point; d 5Z; Percent ]; low = 150Z; high = 150Z } ::
  { text = [ Up; Blank; To; Blank; d 1Z; Point; d 5Z; Percent ]; low = 150Z; high = 150Z } ::
  more
let[@def] up_to_3 (more : entry list) : entry list =
  let d (n : t) = Digit n in
  { text = [ Upto; Blank; d 2Z; Percent ]; low = 200Z; high = 200Z } ::
  { text = [ Upto; Blank; d 2Z; Point; d 5Z; Percent ]; low = 250Z; high = 250Z } ::
  { text = [ Upto; Blank; d 3Z; Percent ]; low = 300Z; high = 300Z } ::
  { text = [ Upto; Blank; d 3Z; Blank; Percent ]; low = 300Z; high = 300Z } ::
  more
let[@def] up_to_5 (more : entry list) : entry list =
  let d (n : t) = Digit n in
  { text = [ Upto; Blank; d 3Z; Point; d 5Z; Percent ]; low = 350Z; high = 350Z } ::
  { text = [ Upto; Blank; Minus; d 3Z; Point; d 5Z; Percent ]; low = 350Z; high = 350Z } ::
  { text = [ Upto; Blank; d 4Z; Percent ]; low = 400Z; high = 400Z } ::
  { text = [ Upto; Blank; d 5Z; Percent ]; low = 500Z; high = 500Z } ::
  { text = [ Upto; Blank; d 5Z; Minus; d 2Z; Percent ]; low = 500Z; high = 500Z } ::
  more
let[@def] up_to_15 (more : entry list) : entry list =
  let d (n : t) = Digit n in
  { text = [ Upto; Blank; d 6Z; Percent ]; low = 600Z; high = 600Z } ::
  { text = [ Upto; Blank; d 8Z; Percent ]; low = 800Z; high = 800Z } ::
  { text = [ d 0Z; Point; d 0Z; d 8Z ]; low = 800Z; high = 800Z } ::
  { text = [ Upto; Blank; d 9Z; Percent ]; low = 900Z; high = 900Z } ::
  { text = [ Upto; Blank; d 1Z; d 5Z; Percent ]; low = 1_500Z; high = 1_500Z } ::
  more
let[@def] from_1 (more : entry list) : entry list =
  let d (n : t) = Digit n in
  { text = [ d 1Z; Minus; d 1Z; Point; d 5Z; Percent ]; low = 100Z; high = 150Z } ::
  { text = [ d 1Z; Minus; d 2Z; Percent ]; low = 100Z; high = 200Z } ::
  { text = [ d 1Z; Minus; d 2Z; Point; d 5Z ]; low = 100Z; high = 250Z } ::
  { text = [ d 1Z; Point; d 5Z; Minus; d 2Z; Percent ]; low = 150Z; high = 200Z } ::
  { text = [ d 2Z; Minus; d 3Z; Percent ]; low = 200Z; high = 300Z } ::
  more
let[@def] from_6 (more : entry list) : entry list =
  let d (n : t) = Digit n in
  { text = [ d 6Z; Blank; Minus; Blank; d 8Z; Percent ]; low = 600Z; high = 800Z } ::
  { text = [ d 6Z; Blank; Minus; Blank; d 1Z; d 0Z; Percent ]; low = 600Z; high = 1_000Z } ::
  { text = [ d 6Z; Blank; Minus; Blank; d 1Z; d 2Z; Percent ]; low = 600Z; high = 1_200Z } ::
  { text = [ d 6Z; Blank; Minus; Blank; d 1Z; d 5Z; Percent ]; low = 600Z; high = 1_500Z } ::
  { text = [ d 6Z; Blank; Minus; Blank; d 1Z; d 6Z; Percent ]; low = 600Z; high = 1_600Z } ::
  more
let[@def] from_8 (more : entry list) : entry list =
  let d (n : t) = Digit n in
  { text = [ d 8Z; Blank; Minus; Blank; d 1Z; d 0Z; Percent ]; low = 800Z; high = 1_000Z } ::
  { text = [ d 8Z; Blank; Minus; Blank; d 1Z; d 2Z; Percent ]; low = 800Z; high = 1_200Z } ::
  { text = [ d 8Z; Blank; Minus; Blank; d 1Z; d 5Z; Percent ]; low = 800Z; high = 1_500Z } ::
  { text = [ d 8Z; Blank; Minus; Blank; d 1Z; d 6Z; Percent ]; low = 800Z; high = 1_600Z } ::
  { text = [ d 8Z; Blank; Minus; Blank; d 1Z; d 8Z; Percent ]; low = 800Z; high = 1_800Z } ::
  { text = [ d 8Z; Blank; Minus; Blank; d 2Z; d 0Z; Percent ]; low = 800Z; high = 2_000Z } ::
  more
let[@def] entries (u : unit) : entry list = without (up_to_1_5 (up_to_3 (up_to_5 (up_to_15 (from_1 (from_6 (from_8 [])))))))

(* {1 Which row a text is} *)

(* What is left of [l] behind the letters of [w]. *)
let[@def] rec behind (w : letters) (l : letters) : words = match w with [] -> Text l | c :: w -> (match l with [] -> Gone | d :: l -> if c = d then behind w l else Gone)
let[@def] rec behind_all (s : sign list) (l : letters) : words =
  match s with [] -> Text l | g :: rest -> (match behind (spelled g) l with Gone -> Gone | Text l -> behind_all rest l)
let[@def] rec only_blanks (l : letters) : bool = match l with [] -> true | c :: rest -> c = 32Z && only_blanks rest
(* The text is spelled so, with blanks in front of it and behind it, and with nothing else. *)
let[@def] rec reads (s : sign list) (l : letters) : bool =
  (match behind_all s l with Gone -> false | Text rest -> only_blanks rest) || (match l with [] -> false | c :: rest -> c = 32Z && reads s rest)
let[@def] fits (e : entry) (w : words) : bool = match w with Gone -> reads e.text [] | Text l -> reads e.text l
let[@def] rec fits_none (l : entry list) (w : words) : bool = match l with [] -> true | e :: rest -> not (fits e w) && fits_none rest w

(* {1 The answer} *)

(* The highest of a row, or a number that is as far from the lowest as from the highest. *)
let[@def] is_yield (take : Yield_spec.take) (e : entry) (v : t) : bool = match take with Yield_spec.Top -> v = e.high | Yield_spec.Middle -> v - e.low = e.high - v
(* The number is that of the first row that fits. There is one. *)
let[@def] rec some_says (take : Yield_spec.take) (l : entry list) (w : words) (v : t) : bool = match l with [] -> false | e :: rest -> if fits e w then is_yield take e v else some_says take rest w v
let[@def] rec yields_right (take : Yield_spec.take) (l : words list) (a : t list) : bool =
  match l, a with [], [] -> true | w :: l, v :: a -> some_says take (entries ()) w v && yields_right take l a | _ -> false

(* {1 Refusals} *)

let[@def] rec is_long (l : letters) (left : t) : bool = match l with [] -> left < 0Z | _ :: rest -> is_long rest (left - 1Z)
let[@def] too_long (w : words) : bool = match w with Gone -> false | Text l -> is_long l 10_000Z
let[@def] rec some_long (l : words list) : bool = match l with [] -> false | w :: rest -> too_long w || some_long rest
let[@def] rec many_texts (l : words list) (left : t) : bool = match l with [] -> left < 0Z | _ :: rest -> many_texts rest (left - 1Z)
(* Text [place] fits no row, and each before it fits one. *)
let[@def] rec is_first_unknown (l : words list) (place : t) : bool =
  match l with [] -> false | w :: rest -> if place = 1Z then fits_none (entries ()) w else not (fits_none (entries ()) w) && is_first_unknown rest (place - 1Z)
let[@def] rec none_unknown (l : words list) : bool = match l with [] -> true | w :: rest -> not (fits_none (entries ()) w) && none_unknown rest
let[@def] is_too_long (l : words list) : bool = many_texts l 1_000_000Z || some_long l
