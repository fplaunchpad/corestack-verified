(* Section 6: the mark of each village, how many have which, and the watersheds without a list, by the places of the lines. *)
open Bigint
open Cell_spec
open Rule_spec
open Question_spec
open Plain
open Plain_answers
open Place_laws
open Refusal_laws
open Cell_laws

let[@def] has_lists (l : word list) (layer : layer) : bool @ ghost = ghost_ (layer_stands l (second l) 1Z 1Z layer)
(* The marks stand behind the lists, and each is 1, 0 or M. *)
let[@def] has_marks (l : word list) (layer : layer) : bool @ ghost = ghost_ (layer_stands l (third l) 2Z 0Z layer && lines_right 6Z 3Z (number_at l 1Z) (lines_in layer))

let[@def] rec are_marks (l : t list) : bool = match l with [] -> true | v :: r -> (v = m () || v = 0Z || v = 1Z) && are_marks r
let rec (marks_right @ total) (last : t) (xs : {xs : line list | lines_right 6Z 3Z last xs}) (l : word list) (p : {p : t | lines_stand l p 2Z 0Z xs}) (w : t) : {u : unit | are_marks (found w 1Z xs)} =
  first_line l p 2Z 0Z xs; lines_right_def 6Z 3Z last xs; found_def w 1Z xs; are_marks_def (found w 1Z xs);
  match xs with
  | [] -> ()
  | x :: r ->
    marks_right last r l (behind_line l p 2Z 0Z) w; let a = x.nums in length_def a; field_def a 1Z; numbers_right_def 6Z 3Z 0Z a;
    (match a with [] -> () | _ :: a -> length_def a; field_def a 0Z; numbers_right_def 6Z 3Z 1Z a; (match a with [] -> () | v :: _ -> range_of_def 6Z 3Z 1Z; fits_def (range_of 6Z 3Z 1Z) v; from_to_def 0Z v 1Z))
let (mark_is @ total) (l : word list) (marks : {x : layer | has_marks l x}) (w : t) :
    {u : unit | let v = mark_of l w in let c = cell marks w 1Z in c.why = why v 1Z && (c.why <> 0Z || (c.v = seen v 1Z && (c.v = 0Z || c.v = 1Z)))} =
  let v = mark_of l w in mark_of_def l w; has_marks_def l marks; kept_at_def v marks; cell_told v marks 1Z; let c = cell marks w 1Z in is_cell_def v 1Z c; layer_stands_def l (third l) 2Z 0Z marks; lines_in_def marks;
  cell_def marks w 1Z; missing_def 1Z; missing_def 2Z; missing_def 3Z; missing_def 4Z;
  match marks with Absent -> () | Lines xs -> marks_right (number_at l 1Z) xs l (third l + 2Z) w; are_marks_def (found w 1Z xs); (match found w 1Z xs with [] -> () | v :: _ -> known_def v)

let rec (marks_told @ total) (l : word list) (lists : {x : layer | has_lists l x}) (marks : {x : layer | has_marks l x}) (x : t) (w : t) (last : t) :
    {u : unit | let c = marks_of lists marks x w last in let k = told l x 3Z w last in count c = told l x 1Z w last && knowns c = told l x 2Z w last && first_missing c = first_unmarked l x w last && 0Z <= k && k <= knowns c
      && largest c = (if knowns c = 0Z then gone () else if 1Z <= k then 1Z else 0Z)} =
  let c = marks_of lists marks x w last in marks_of_def lists marks x w last; told_def l x 1Z w last; told_def l x 2Z w last; told_def l x 3Z w last; first_unmarked_def l x w last;
  count_def c; knowns_def c; first_missing_def c; largest_def c; count_up c;
  if w <= last then begin
    marks_told l lists marks x (w + 1Z) last; let v = list_of l w in list_of_def l w; has_lists_def l lists; kept_at_def v lists; bag_told v lists x; mark_is l marks w; tells_def l x 1Z w; tells_def l x 2Z w; tells_def l x 3Z w;
    let r = marks_of lists marks x (w + 1Z) last in count_up r; one_if_def ((cell marks w 1Z).why = 0Z) end
  else ()
[@@decreases if w <= last then last - w + 1Z else 0Z]

type tables = { of_lists : layer; of_marks : layer }
let[@def] has_tables (l : word list) (t : tables) : bool @ ghost = ghost_ (has_lists l t.of_lists && has_marks l t.of_marks)
let[@def transparent] mark_at (l : word list) (t : tables) (x : t) : mark = mark (number_at l 2Z) (marks_of t.of_lists t.of_marks x 1Z (number_at l 1Z))
let (one_mark @ total) (l : word list) (t : {t : tables | has_tables l t}) (x : t) :
    {u : unit | let r = mark_at l t x in let last = number_at l 1Z in r.of_.v = mark_said l x && r.of_.why = why_mark l x && r.k = told l x 2Z 1Z last && r.n = told l x 1Z 1Z last} =
  has_tables_def l t; let last = number_at l 1Z in let gaps = number_at l 2Z in let c = marks_of t.of_lists t.of_marks x 1Z last in marks_told l t.of_lists t.of_marks x 1Z last; mark_def gaps c; gaps_are gaps c; count_up c;
  let why = gap_reason gaps c in over_is why (largest c); why_mark_def l x; mark_said_def l x

let rec (often_told @ total) (l : word list) (t : {t : tables | has_tables l t}) (i : t) (xs : {xs : t list | nums_at l i xs}) (v : t) :
    {u : unit | how_often v (all_marks (number_at l 2Z) t.of_lists t.of_marks (number_at l 1Z) xs) = how_many_say l v i (i + length xs)} =
  let ms = all_marks (number_at l 2Z) t.of_lists t.of_marks (number_at l 1Z) xs in nums_at_def l i xs; length_def xs; length_up xs; all_marks_def (number_at l 2Z) t.of_lists t.of_marks (number_at l 1Z) xs; how_often_def v ms; how_many_say_def l v i (i + length xs);
  match xs with [] -> () | x :: r -> length_up r; one_mark l t x; one_if_def ((mark_at l t x).of_.v = v); often_told l t (i + 1Z) r v
let rec (each_told @ total) (l : word list) (t : {t : tables | has_tables l t}) (i : t) (xs : {xs : t list | nums_at l i xs}) (a : t list) (o : {o : t | is_tail a o (each_mark (all_marks (number_at l 2Z) t.of_lists t.of_marks (number_at l 1Z) xs))}) :
    {u : unit | each_says l i (i + length xs) a o} =
  let ms = all_marks (number_at l 2Z) t.of_lists t.of_marks (number_at l 1Z) xs in nums_at_def l i xs; length_def xs; length_up xs; all_marks_def (number_at l 2Z) t.of_lists t.of_marks (number_at l 1Z) xs; each_mark_def ms; each_says_def l i (i + length xs) a o;
  is_tail_def a o [];
  match xs with
  | [] -> ()
  | x :: r ->
    length_up r; one_mark l t x; let y = mark_at l t x in let more = each_mark (all_marks (number_at l 2Z) t.of_lists t.of_marks (number_at l 1Z) r) in put_def y.of_ (y.k :: y.n :: more);
    one_told a o y.of_.v (y.of_.why :: y.k :: y.n :: more); one_told a (o + 1Z) y.of_.why (y.k :: y.n :: more); one_told a (o + 2Z) y.k (y.n :: more); one_told a (o + 3Z) y.n more; each_told l t (i + 1Z) r a (o + 4Z)
let rec (unlisted_told @ total) (l : word list) (lists : {x : layer | has_lists l x}) (w : t) (last : t) : {u : unit | without_list lists w last = not_listed l w last} =
  without_list_def lists w last; not_listed_def l w last;
  if w <= last then begin
    unlisted_told l lists (w + 1Z) last; let v = list_of l w in list_of_def l w; has_lists_def l lists; kept_at_def v lists; bag_told v lists 0Z; one_if_def (match bag_cell lists w with Blank -> true | Full _ -> false) end
  else ()
[@@decreases if w <= last then last - w + 1Z else 0Z]

let (marks_said @ total) (l : word list) (t : {t : tables | has_tables l t}) (xs : {xs : t list | nums_at l 8Z xs && number_at l 7Z = length xs})
    (a : t list) (o : {o : t | o = 1Z && is_tail a o (marks_answer (without_list t.of_lists 1Z (number_at l 1Z)) (all_marks (number_at l 2Z) t.of_lists t.of_marks (number_at l 1Z) xs))}) : {u : unit | marks_say l a} =
  let ms = all_marks (number_at l 2Z) t.of_lists t.of_marks (number_at l 1Z) xs in let n = without_list t.of_lists 1Z (number_at l 1Z) in has_tables_def l t; marks_answer_def n ms; marks_say_def l a;
  often_told l t 8Z xs 1Z; often_told l t 8Z xs 0Z; often_told l t 8Z xs (m ()); unlisted_told l t.of_lists 1Z (number_at l 1Z); let rest = each_mark ms in
  one_told a 1Z (how_often 1Z ms) (how_often 0Z ms :: how_often (m ()) ms :: n :: rest); one_told a 2Z (how_often 0Z ms) (how_often (m ()) ms :: n :: rest); one_told a 3Z (how_often (m ()) ms) (n :: rest); one_told a 4Z n rest; each_told l t 8Z xs a 5Z
