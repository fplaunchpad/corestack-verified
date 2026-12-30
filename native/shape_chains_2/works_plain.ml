(* Section 4 of rule_2.md a second time, from the places of the answer: how many works a region has in a year and a kind, counted over the works of the question, and each work
   by the lines of the list of regions that hold its position. No region is put together and no work is settled first. The stamp and the kind are read sign by sign, by the words
   of plain_texts.ml of native/village_texts. Of the definition nothing is used but the types of the format and handed.ml. [a] are the values of the answer behind the 0. *)
open Bigint
open Land_spec
open In_places
open Handed
open Works_spec
open Villages_plain

(* {1 The regions that hold a position} *)

(* A line with the number [v] holds it; a line with a lower number does; some line does. *)
let[@def] rec holds (p : Form_spec.corner) (v : int) (l : Form_spec.line list) : bool = match l with [] -> false | h :: r -> holds p v r || (Shapes_plain.has v h && Shapes_plain.is_in p (Shapes_plain.parts_of h))
let[@def] is_lower (v : int) (h : Form_spec.line) : bool = match h.Form_spec.number with None -> false | Some n -> of_int n < of_int v
let[@def] rec lower_holds (p : Form_spec.corner) (v : int) (l : Form_spec.line list) : bool = match l with [] -> false | h :: r -> lower_holds p v r || (is_lower v h && Shapes_plain.is_in p (Shapes_plain.parts_of h))
let[@def] rec some_holds (p : Form_spec.corner) (l : Form_spec.line list) : bool = match l with [] -> false | h :: r -> some_holds p r || Shapes_plain.is_in p (Shapes_plain.parts_of h)
(* The work counts for the region [v]. *)
let[@def] is_for (shared : t) (l : Form_spec.line list) (v : int) (w : work) : bool =
  match w.where with None -> false | Some c -> holds (corner_of c) v l && (shared = 1Z || not (lower_holds (corner_of c) v l))
let[@def] is_nowhere (l : Form_spec.line list) (w : work) : bool = match w.where with None -> true | Some c -> not (some_holds (corner_of c) l)

(* {1 The year and the kind}  The words in which native/village_texts has a text: how many characters, and these. *)

let[@def] rec signs_of (l : t list) : t option list = match l with [] -> [] | c :: r -> Some c :: signs_of r
let[@def] text_words (b : In_texts.Cell_spec.bag) : t option list = match b with In_texts.Cell_spec.Blank -> [ Some (-1_000_000_000_000Z) ] | In_texts.Cell_spec.Full l -> Some (many l) :: signs_of l
let[@def] is_dated (w : work) : bool = In_texts.Plain_texts.why_year (text_words w.stamp) 0Z = 0Z
let[@def] year_said (w : work) : t = (In_texts.Plain_texts.stamp_day (text_words w.stamp) 0Z).In_texts.Plain.year
let[@def] kind_said (w : work) : t = In_texts.Plain_texts.work_kind (text_words w.sort) 0Z 1Z
(* A work of the kind [k] stands in column [c]. A work without a kind stands in 0, in 7 or in none. *)
let[@def] stands_in (unknown : t) (k : t) (c : t) : bool = if k = 0Z then (unknown = 0Z && c = 0Z) || (unknown = 1Z && c = 7Z) else c = k

(* {1 How many works} *)

let[@def] rec works_of (q : jobs) (l : Form_spec.line list) (v : int) (year : t) (c : t) (m : work list) : t =
  match m with [] -> 0Z | w :: r -> works_of q l v year c r + (if is_dated w && year_said w = year && stands_in q.unknown (kind_said w) c && is_for q.shared l v w then 1Z else 0Z)
let[@def] in_time (q : jobs) (w : work) : bool = is_dated w && q.from <= year_said w && year_said w <= q.upto
let[@def] is_dropped (q : jobs) (w : work) : bool = kind_said w = 0Z && q.unknown = 2Z
(* 0 undated, 1 of another year, 2 left out for its kind, 3 in no region and 4 counted: exactly one holds of a work. *)
let[@def] is_case (q : jobs) (l : Form_spec.line list) (f : t) (w : work) : bool =
  if f = 0Z then not (is_dated w) else if f = 1Z then is_dated w && not (in_time q w) else if f = 2Z then in_time q w && is_dropped q w
  else in_time q w && not (is_dropped q w) && (if f = 3Z then is_nowhere l w else not (is_nowhere l w))
let[@def] rec how_many (q : jobs) (l : Form_spec.line list) (f : t) (m : work list) : t = match m with [] -> 0Z | w :: r -> how_many q l f r + (if is_case q l f w then 1Z else 0Z)
let[@def] rec without_place (m : work list) : t = match m with [] -> 0Z | w :: r -> without_place r + (match w.where with None -> 1Z | Some _ -> 0Z)

(* {1 The parts of an answer} *)

(* What the values read so far add up to, and the values behind them; or that one of them is wrong. *)
type told = Wrong | Fine of t * t option list
let[@def] rec kinds_told (q : jobs) (l : Form_spec.line list) (v : int) (year : t) (c : t) (sum : t) (a : t option list) : told =
  if 8Z <= c then Fine (sum, a) else match a with [] -> Wrong | x :: a -> (match x with None -> Wrong | Some n -> if n = works_of q l v year c q.works then kinds_told q l v year (c + 1Z) (sum + n) a else Wrong)
[@@decreases if 8Z <= c then 0Z else 8Z - c]
let[@def] rec years_told (q : jobs) (l : Form_spec.line list) (v : int) (year : t) (sum : t) (a : t option list) : told =
  if q.upto < year then Fine (sum, a) else match kinds_told q l v year 0Z sum a with Wrong -> Wrong | Fine (sum, a) -> years_told q l v (year + 1Z) sum a
[@@decreases if q.upto < year then 0Z else q.upto + 1Z - year]
let[@def] ends_told (q : jobs) (l : Form_spec.line list) (a : t option list) : bool =
  match a with
  | u :: o :: d :: n :: c :: p :: [] -> is_value u (how_many q l 0Z q.works) && is_value o (how_many q l 1Z q.works) && is_value d (how_many q l 2Z q.works)
      && is_value n (how_many q l 3Z q.works) && is_value c (how_many q l 4Z q.works) && is_value p (without_place q.works)
  | _ -> false
(* The regions with a number above [low], [k] of them, by growing number. The total is what the counts in front of it add up to. *)
let[@def] rec areas_told (q : jobs) (l : Form_spec.line list) (low : int) (k : t) (a : t option list) : bool =
  ghost_ (Shapes_plain.fewer low l);
  match Shapes_plain.after low l with
  | None -> k = 0Z && ends_told q l a
  | Some v ->
    ghost_ (Shapes_plain.fewer v l);
    (match a with [] -> false | n :: a ->
      is_value n (of_int v)
      && (match years_told q l v q.from 0Z a with
          | Wrong -> false
          | Fine (sum, a) -> (match a with total :: few :: a -> is_value total sum && is_value few (if q.enough <= sum then 0Z else 1Z) && areas_told q l v (k - 1Z) a | _ -> false)))
[@@decreases Shapes_plain.lines_after low l]
let[@def] works_told (q : jobs) (a : t option list) : bool = match a with [] -> false | k :: a -> (match k with None -> false | Some k -> areas_told q (lines_of q.areas) 0 k a)

(* {1 Refusals} *)

let[@def] bad_words (q : jobs) : bool =
  Plain.outside 1_900Z q.from q.upto || Plain.outside q.from q.upto 2_200Z || 100Z < q.upto - q.from + 1Z || Plain.outside 0Z q.unknown 2Z || Plain.outside 0Z q.shared 1Z || Plain.outside 0Z q.enough 1_000_000Z
let[@def] rec how_many_works (m : work list) : t = match m with [] -> 0Z | _ :: r -> how_many_works r + 1Z
let[@def] rec signs_in (l : t list) : t = match l with [] -> 0Z | _ :: r -> signs_in r + 1Z
let[@def] is_long (b : In_texts.Cell_spec.bag) : bool = match b with In_texts.Cell_spec.Blank -> false | In_texts.Cell_spec.Full l -> 1_000Z < signs_in l
let[@def] rec some_long (m : work list) : bool = match m with [] -> false | w :: r -> some_long r || is_long w.stamp || is_long w.sort
let[@def] too_much (q : jobs) : bool = 10_000_000Z < how_many_sheds q.areas || 1_000_000Z < how_many_works q.works || 100_000_000Z < things_of_sheds q.areas || some_long q.works
let[@def] rec work_outside (m : work list) : bool = match m with [] -> false | w :: r -> work_outside r || (match w.where with None -> false | Some c -> Land_plain.is_far c)
let[@def] out_of_range (q : jobs) : bool = shed_outside q.areas || work_outside q.works
