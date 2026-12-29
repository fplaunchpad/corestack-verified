(* Section 10: the ranges of a profile as intervals. Definition. Characters are their numbers in Unicode: 32 is the blank, 44 the comma, 45 the minus, 46 the
   point, 60 and 62 are < and >, and 48 to 57 the digits. Values are in millionths. *)
open Bigint
open Basic_spec

(* {1 Pieces}  between the commas, also empty ones. *)

let[@def] rec pieces (l : letters) : letters list =
  match l with [] -> [ [] ] | c :: rest -> (match pieces rest with [] -> [] | p :: more -> if c = 44Z then [] :: p :: more else (c :: p) :: more)
(* Without the blanks at the beginning, and without those at the end. *)
let[@def] rec no_front (p : letters) : letters = match p with [] -> [] | c :: rest -> if c = 32Z then no_front rest else p
let[@def] rec no_back (p : letters) : letters = match p with [] -> [] | c :: rest -> (match no_back rest with [] -> if c = 32Z then [] else [ c ] | r -> c :: r)

(* {1 Numbers} *)

let[@def] is_figure (c : t) : bool = 48Z <= c && c <= 57Z
(* The digits behind the point, of which the next one counts for [unit_], and none may stand where that is 0. *)
let[@def] rec behind_point (unit_ : t) (v : t) (w : letters) : t option =
  match w with [] -> Some v | c :: rest -> if unit_ <= 0Z || not (is_figure c) then None else behind_point (unit_ / 10Z) (v + unit_ * (c - 48Z)) rest
let[@def] rec before_point (v : t) (w : letters) : t option =
  match w with
  | [] -> Some (1_000_000Z * v)
  | c :: rest ->
    if is_figure c then before_point (10Z * v + (c - 48Z)) rest
    else if c = 46Z then (match rest with [] -> None | _ -> behind_point 100_000Z (1_000_000Z * v) rest)
    else None
let[@def] unsigned (w : letters) : t option = match w with [] -> None | c :: _ -> if is_figure c then before_point 0Z w else None
let[@def] read_number (w : letters) : t option =
  match w with [] -> None | c :: rest -> if c = 45Z then (match unsigned rest with None -> None | Some v -> Some (0Z - v)) else unsigned w

(* {1 Forms} *)

type form = Below of t | From of t | Span of t * t | Alone of t | Unread
type halves = Halves of letters * letters | Whole_piece
(* What stands before and behind the first minus that comes after a digit. [seen]: a digit was there. *)
let[@def] rec halves (seen : bool) (p : letters) : halves =
  match p with
  | [] -> Whole_piece
  | c :: rest -> if seen && c = 45Z then Halves ([], rest) else (match halves (seen || is_figure c) rest with Whole_piece -> Whole_piece | Halves (a, b) -> Halves (c :: a, b))
let[@def] form_of (p : letters) : form =
  let p = no_back (no_front p) in
  match p with
  | [] -> Unread
  | c :: rest ->
    if c = 60Z then (match read_number (no_front rest) with Some a -> Below a | None -> Unread)
    else if c = 62Z then (match read_number (no_front rest) with Some a -> From a | None -> Unread)
    else match halves false p with
      | Halves (a, b) -> (match read_number (no_back a), read_number (no_front b) with Some a, Some b -> Span (a, b) | _ -> Unread)
      | Whole_piece -> (match read_number p with Some a -> Alone a | None -> Unread)
let[@def] rec forms (l : letters list) : form list = match l with [] -> [] | p :: rest -> form_of p :: forms rest

(* {1 Faults}  1 Text, 2 Number, 3 Single, 4 Order, 0 none. *)

let[@def] is_far (v : t) : bool = v < -1_000_000_000_000_000Z || 1_000_000_000_000_000Z < v
let[@def] fault (f : form) : t =
  match f with
  | Unread -> 1Z
  | Below a | From a -> if is_far a then 2Z else 0Z
  | Alone a -> if is_far a then 2Z else 3Z
  | Span (a, b) -> if is_far a || is_far b then 2Z else if b <= a then 4Z else 0Z
(* The first fault and the place of its piece, where the first of the list has place [i]. *)
type faulty = Faulty of t * t | Sound
let[@def] rec first_fault (i : t) (l : form list) : faulty = match l with [] -> Sound | f :: rest -> if fault f <> 0Z then Faulty (fault f, i) else first_fault (i + 1Z) rest

(* {1 The answer} *)

let[@def] wants (f : form) (x : t) : bool = match f with Below a -> x < a | From a -> a <= x | Span (a, b) -> a <= x && x < b | Alone _ | Unread -> false
let[@def] rec is_wanted (l : form list) (x : t) : bool = match l with [] -> false | f :: rest -> wants f x || is_wanted rest x
(* Values that are below all numbers of the text. *)
let[@def] rec wanted_below (l : form list) : bool = match l with [] -> false | f :: rest -> (match f with Below _ -> true | _ -> false) || wanted_below rest
(* [v] put in its place in a growing list, once. *)
let[@def] rec placed (v : t) (l : t list) : t list = match l with [] -> [ v ] | w :: rest -> if v < w then v :: l else if v = w then l else w :: placed v rest
let[@def] rec limits (l : form list) : t list =
  match l with [] -> [] | f :: rest -> let more = limits rest in (match f with Below a | From a -> placed a more | Span (a, b) -> placed a (placed b more) | Alone _ | Unread -> more)
(* Of the limits those where the label changes. [now] is the label before the first. *)
let[@def] rec changes (l : form list) (now : bool) (limits : t list) : t list =
  match limits with [] -> [] | v :: rest -> let next = is_wanted l v in if (if now then next else not next) then changes l now rest else v :: changes l next rest
let[@def] rec labels_of (now : bool) (cuts : t list) : t list = match cuts with [] -> [ one_if now ] | _ :: rest -> one_if now :: labels_of (not now) rest
(* The cuts as a list, and a label more. *)
let[@def] profile_answer (l : form list) : t list = let now = wanted_below l in let cuts = changes l now (limits l) in list_written cuts (labels_of now cuts)
