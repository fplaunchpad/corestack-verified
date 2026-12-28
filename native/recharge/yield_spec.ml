(* Section 7, the yield of an aquifer from a text. Definition. Yields are in ten-thousandths. *)
open Bigint
open Letters_spec

(* {1 The table} *)

type yields = Nothing | One of t | Two of t * t
type row = { words : letters; yield_ : yields }
(* No yield. *)
let[@def] without (more : row list) : row list =
  { words = []; yield_ = Nothing } :: (* the empty text *)
  { words = [ 45Z ]; yield_ = Nothing } :: (* - *)
  { words = [ 78Z; 111Z; 116Z; 32Z; 69Z; 120Z; 112Z; 108Z; 111Z; 114Z; 101Z; 100Z ]; yield_ = Nothing } :: (* Not Explored *)
  more
(* One number, up to 1.5%. *)
let[@def] up_to_1_5 (more : row list) : row list =
  { words = [ 85Z; 112Z; 116Z; 111Z; 32Z; 49Z; 37Z ]; yield_ = One 100Z } :: (* Upto 1% *)
  { words = [ 85Z; 112Z; 116Z; 111Z; 32Z; 49Z; 46Z; 50Z; 37Z ]; yield_ = One 120Z } :: (* Upto 1.2% *)
  { words = [ 85Z; 112Z; 116Z; 111Z; 32Z; 49Z; 46Z; 53Z; 37Z ]; yield_ = One 150Z } :: (* Upto 1.5% *)
  { words = [ 85Z; 112Z; 32Z; 116Z; 111Z; 32Z; 49Z; 46Z; 53Z; 37Z ]; yield_ = One 150Z } :: (* Up to 1.5% *)
  more
(* One number, 2 to 3%. *)
let[@def] up_to_3 (more : row list) : row list =
  { words = [ 85Z; 112Z; 116Z; 111Z; 32Z; 50Z; 37Z ]; yield_ = One 200Z } :: (* Upto 2% *)
  { words = [ 85Z; 112Z; 116Z; 111Z; 32Z; 50Z; 46Z; 53Z; 37Z ]; yield_ = One 250Z } :: (* Upto 2.5% *)
  { words = [ 85Z; 112Z; 116Z; 111Z; 32Z; 51Z; 37Z ]; yield_ = One 300Z } :: (* Upto 3% *)
  { words = [ 85Z; 112Z; 116Z; 111Z; 32Z; 51Z; 32Z; 37Z ]; yield_ = One 300Z } :: (* Upto 3 % *)
  more
(* One number, 3.5 to 5%. *)
let[@def] up_to_5 (more : row list) : row list =
  { words = [ 85Z; 112Z; 116Z; 111Z; 32Z; 51Z; 46Z; 53Z; 37Z ]; yield_ = One 350Z } :: (* Upto 3.5% *)
  { words = [ 85Z; 112Z; 116Z; 111Z; 32Z; 45Z; 51Z; 46Z; 53Z; 37Z ]; yield_ = One 350Z } :: (* Upto -3.5% *)
  { words = [ 85Z; 112Z; 116Z; 111Z; 32Z; 52Z; 37Z ]; yield_ = One 400Z } :: (* Upto 4% *)
  { words = [ 85Z; 112Z; 116Z; 111Z; 32Z; 53Z; 37Z ]; yield_ = One 500Z } :: (* Upto 5% *)
  { words = [ 85Z; 112Z; 116Z; 111Z; 32Z; 53Z; 45Z; 50Z; 37Z ]; yield_ = One 500Z } :: (* Upto 5-2% *)
  more
(* One number, 6 to 15%. *)
let[@def] up_to_15 (more : row list) : row list =
  { words = [ 85Z; 112Z; 116Z; 111Z; 32Z; 54Z; 37Z ]; yield_ = One 600Z } :: (* Upto 6% *)
  { words = [ 85Z; 112Z; 116Z; 111Z; 32Z; 56Z; 37Z ]; yield_ = One 800Z } :: (* Upto 8% *)
  { words = [ 48Z; 46Z; 48Z; 56Z ]; yield_ = One 800Z } :: (* 0.08 *)
  { words = [ 85Z; 112Z; 116Z; 111Z; 32Z; 57Z; 37Z ]; yield_ = One 900Z } :: (* Upto 9% *)
  { words = [ 85Z; 112Z; 116Z; 111Z; 32Z; 49Z; 53Z; 37Z ]; yield_ = One 1_500Z } :: (* Upto 15% *)
  more
(* Two numbers, from 1, 1.5 and 2. *)
let[@def] from_1 (more : row list) : row list =
  { words = [ 49Z; 45Z; 49Z; 46Z; 53Z; 37Z ]; yield_ = Two (100Z, 150Z) } :: (* 1-1.5% *)
  { words = [ 49Z; 45Z; 50Z; 37Z ]; yield_ = Two (100Z, 200Z) } :: (* 1-2% *)
  { words = [ 49Z; 45Z; 50Z; 46Z; 53Z ]; yield_ = Two (100Z, 250Z) } :: (* 1-2.5 *)
  { words = [ 49Z; 46Z; 53Z; 45Z; 50Z; 37Z ]; yield_ = Two (150Z, 200Z) } :: (* 1.5-2% *)
  { words = [ 50Z; 45Z; 51Z; 37Z ]; yield_ = Two (200Z, 300Z) } :: (* 2-3% *)
  more
(* Two numbers, from 6. *)
let[@def] from_6 (more : row list) : row list =
  { words = [ 54Z; 32Z; 45Z; 32Z; 56Z; 37Z ]; yield_ = Two (600Z, 800Z) } :: (* 6 - 8% *)
  { words = [ 54Z; 32Z; 45Z; 32Z; 49Z; 48Z; 37Z ]; yield_ = Two (600Z, 1_000Z) } :: (* 6 - 10% *)
  { words = [ 54Z; 32Z; 45Z; 32Z; 49Z; 50Z; 37Z ]; yield_ = Two (600Z, 1_200Z) } :: (* 6 - 12% *)
  { words = [ 54Z; 32Z; 45Z; 32Z; 49Z; 53Z; 37Z ]; yield_ = Two (600Z, 1_500Z) } :: (* 6 - 15% *)
  { words = [ 54Z; 32Z; 45Z; 32Z; 49Z; 54Z; 37Z ]; yield_ = Two (600Z, 1_600Z) } :: (* 6 - 16% *)
  more
(* Two numbers, from 8. *)
let[@def] from_8 (more : row list) : row list =
  { words = [ 56Z; 32Z; 45Z; 32Z; 49Z; 48Z; 37Z ]; yield_ = Two (800Z, 1_000Z) } :: (* 8 - 10% *)
  { words = [ 56Z; 32Z; 45Z; 32Z; 49Z; 50Z; 37Z ]; yield_ = Two (800Z, 1_200Z) } :: (* 8 - 12% *)
  { words = [ 56Z; 32Z; 45Z; 32Z; 49Z; 53Z; 37Z ]; yield_ = Two (800Z, 1_500Z) } :: (* 8 - 15% *)
  { words = [ 56Z; 32Z; 45Z; 32Z; 49Z; 54Z; 37Z ]; yield_ = Two (800Z, 1_600Z) } :: (* 8 - 16% *)
  { words = [ 56Z; 32Z; 45Z; 32Z; 49Z; 56Z; 37Z ]; yield_ = Two (800Z, 1_800Z) } :: (* 8 - 18% *)
  { words = [ 56Z; 32Z; 45Z; 32Z; 50Z; 48Z; 37Z ]; yield_ = Two (800Z, 2_000Z) } :: (* 8 - 20% *)
  more
let[@def] table (u : unit) : row list = without (up_to_1_5 (up_to_3 (up_to_5 (up_to_15 (from_1 (from_6 (from_8 [])))))))

(* {1 The yield of a text} *)

let[@def] rec without_front (l : letters) : letters = match l with [] -> [] | c :: rest -> if is_blank c then without_front rest else l
let[@def] rec without_back (l : letters) : letters =
  match l with [] -> [] | c :: rest -> (match without_back rest with [] -> if is_blank c then [] else [ c ] | more -> c :: more)
let[@def] trimmed (w : words) : letters = without_back (without_front (letters_of w))

type found = Unknown | Known of yields
let[@def] rec look_up (l : row list) (w : letters) : found = match l with [] -> Unknown | r :: rest -> if same r.words w then Known r.yield_ else look_up rest w

type take = Top | Middle
(* The number that is given: -1 for no yield. *)
let[@def] figure (take : take) (y : yields) : t =
  match y with Nothing -> -1Z | One v -> v | Two (low, high) -> (match take with Top -> high | Middle -> (low + high) / 2Z)

(* The place of the first text that is not in the table, when the first of [l] has the place [k], and 0 when each is there. *)
let[@def] rec first_unknown (l : words list) (k : t) : t =
  match l with [] -> 0Z | w :: rest -> (match look_up (table ()) (trimmed w) with Unknown -> k | Known _ -> first_unknown rest (k + 1Z))
let[@def] rec figures (take : take) (l : words list) : t list =
  match l with [] -> [] | w :: rest -> (match look_up (table ()) (trimmed w) with Unknown -> -1Z | Known y -> figure take y) :: figures take rest
let[@def] rec how_many (l : words list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + how_many rest
let[@def] rec all_short (l : words list) : bool = match l with [] -> true | w :: rest -> is_short w && all_short rest
