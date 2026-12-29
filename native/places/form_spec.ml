(* What a file holds: a question, and the numbers that stand for it. README.md has the same as a table. *)
open Bytes_spec

type corner = { x : int; y : int }
(* A ring is a list of corners, a part a list of rings, and an outline a list of parts. *)
type outline = corner list list list
type place = Nowhere | At of corner | Shape of outline
(* A row of numbers, or nothing: the letters of a text by their numbers in Unicode, or the classes of a group. *)
type row = int list option
(* A line of a list. A line of each list has only some of these; [form_of] says which. *)
type line = { number : int option; rows : row list; place : place }
(* [section] is the section of the rule. [a], [b] and [c] are its arguments:
     3   meet: 0 `share`, 1 `touch`     least
     4   pick: 0 `largest`, 1 `first`
     8   K
     9   take: 0 `far`, 1 `near`        gaps: 0 `strict`, 1 `skip`     K *)
type question = { section : int; a : int; b : int; c : int; asked : row list; one : line list; two : line list }

(* {1 The numbers of a question}  Each is written in front of [t], what comes after it. *)

let[@def] rec size : ('a : immutable_data). 'a list @ immutable total -> int = fun l -> match l with [] -> 0 | _ :: later -> 1 + size later
let[@def] rec before (l : int list) (t : int list) : int list = match l with [] -> t | v :: later -> v :: before later t

let[@def] row_out (r : row) (t : int list) : int list = match r with None -> -1 :: t | Some l -> size l :: before l t
let[@def] rec rows_out (l : row list) (t : int list) : int list = match l with [] -> t | r :: later -> row_out r (rows_out later t)
let[@def] rec corners_out (l : corner list) (t : int list) : int list = match l with [] -> t | p :: later -> p.x :: p.y :: corners_out later t
let[@def] rec rings_out (l : corner list list) (t : int list) : int list = match l with [] -> t | r :: later -> size r :: corners_out r (rings_out later t)
let[@def] rec parts_out (l : outline) (t : int list) : int list = match l with [] -> t | p :: later -> size p :: rings_out p (parts_out later t)
let[@def] number_out (n : int option) (t : int list) : int list = match n with None -> 0 :: t | Some v -> 1 :: v :: t
let[@def] place_out (p : place) (t : int list) : int list =
  match p with Nowhere -> 0 :: t | At c -> 1 :: c.x :: c.y :: t | Shape o -> 2 :: size o :: parts_out o t
let[@def] line_out (l : line) (t : int list) : int list = number_out l.number (size l.rows :: rows_out l.rows (place_out l.place t))
let[@def] rec lines_out (l : line list) (t : int list) : int list = match l with [] -> t | h :: later -> line_out h (lines_out later t)
let[@def] question_out (q : question) : int list =
  q.section :: q.a :: q.b :: q.c :: size q.asked :: rows_out q.asked (size q.one :: lines_out q.one (size q.two :: lines_out q.two []))

(* The file is this question, and has nothing else. *)
let[@def] holds (b : bytes) (q : question) : bool @ ghost = ghost_ (question_out q === numbers b 0 && Iarray.length b = 8 * count b)

(* {1 What each list has} *)

type has = Never | Always | Maybe
type where = No_place | Outline_only | Point_or_none | Any_place
(* [rows] is how many rows a line has, and with [given] none of them is missing. *)
type form = { numbered : has; rows_of : int; given : bool; where : where }
let[@def] form_of (section : int) (second : bool) : form =
  match section with
  | 3 -> if second then { numbered = Always; rows_of = 0; given = true; where = Outline_only } else { numbered = Never; rows_of = 3; given = false; where = Outline_only }
  | 4 -> if second then { numbered = Never; rows_of = 0; given = true; where = Any_place } else { numbered = Always; rows_of = 0; given = true; where = Outline_only }
  | 5 -> if second then { numbered = Never; rows_of = 0; given = true; where = Point_or_none } else { numbered = Never; rows_of = 0; given = true; where = Outline_only }
  | 6 -> if second then { numbered = Always; rows_of = 1; given = false; where = Point_or_none } else { numbered = Maybe; rows_of = 0; given = true; where = Outline_only }
  | 7 -> { numbered = Never; rows_of = 0; given = true; where = Outline_only }
  | 8 -> if second then { numbered = Always; rows_of = 0; given = true; where = Point_or_none } else { numbered = Never; rows_of = 0; given = true; where = Point_or_none }
  | _ -> if second then { numbered = Never; rows_of = 1; given = true; where = No_place } else { numbered = Maybe; rows_of = 0; given = true; where = No_place }

(* The list has [n] things. *)
let[@def] rec has_size : ('a : immutable_data). 'a list @ immutable total -> int -> bool = fun l n -> match l with [] -> n = 0 | _ :: later -> 0 < n && has_size later (n - 1)
let[@def] rec all_given (l : row list) : bool = match l with [] -> true | r :: later -> (match r with None -> false | Some _ -> true) && all_given later
let[@def] line_fits (f : form) (l : line) : bool =
  (match f.numbered, l.number with Never, Some _ -> false | Always, None -> false | _ -> true)
  && has_size l.rows f.rows_of && (not f.given || all_given l.rows)
  && (match l.place with
      | Nowhere -> (match f.where with Outline_only -> false | _ -> true)
      | At _ -> (match f.where with Point_or_none -> true | Any_place -> true | _ -> false)
      | Shape _ -> (match f.where with Outline_only -> true | Any_place -> true | _ -> false))
let[@def] rec lines_fit (f : form) (l : line list) : bool = match l with [] -> true | h :: later -> line_fits f h && lines_fit f later
(* An argument that a section does not have is 0, and only section 3 asks for texts, a state, a district and a tehsil. *)
let[@def] arguments_fit (q : question) : bool =
  match q.section with
  | 3 -> q.c = 0 && has_size q.asked 3
  | 4 -> q.b = 0 && q.c = 0 && has_size q.asked 0
  | 5 -> q.a = 0 && q.b = 0 && q.c = 0 && has_size q.asked 0
  | 6 -> q.a = 0 && q.b = 0 && q.c = 0 && has_size q.asked 0
  | 7 -> q.a = 0 && q.b = 0 && q.c = 0 && has_size q.asked 0 && has_size q.one 1 && has_size q.two 0
  | 8 -> q.b = 0 && q.c = 0 && has_size q.asked 0
  | 9 -> has_size q.asked 0
  | _ -> false
let[@def] fits (q : question) : bool = arguments_fit q && lines_fit (form_of q.section false) q.one && lines_fit (form_of q.section true) q.two
