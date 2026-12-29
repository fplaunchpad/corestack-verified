(* The two statements about regions say the same: from one number to the next is the growing list of the numbers. *)
open Form_spec
open Shapes_plain
module R = Region_spec
module L = Region_laws

let rec (onto_told @ total) (a : outline) (b : outline) : {u : unit | onto a b === R.joined a b} = onto_def a b; R.joined_def a b; match a with [] -> () | _ :: later -> onto_told later b
let (parts_told @ total) (h : line) : {u : unit | parts_of h === R.shape_of h} = parts_of_def h; R.shape_of_def h
let (has_told @ total) (v : int) (h : line) : {u : unit | has v h = R.is_numbered v h} = has_def v h; R.is_numbered_def v h
let rec (land_told @ total) (v : int) (l : line list) : {u : unit | land_of v l === R.all_parts v l} =
  land_of_def v l; R.all_parts_def v l; match l with [] -> () | h :: later -> land_told v later; has_told v h; parts_told h; onto_told (if has v h then parts_of h else []) (land_of v later); R.joined_def [] (land_of v later)
let rec (in_onto @ total) (p : corner) (a : outline) (b : outline) : {u : unit | is_in p (onto a b) = (is_in p a || is_in p b)} =
  onto_def a b; is_in_def p a; is_in_def p (onto a b); match a with [] -> () | _ :: later -> in_onto p later b

(* What [after] gives, seen from any other number [v]. *)
let rec (after_told @ total) (low : int) (l : line list) (v : {v : int | low < v}) :
    {u : unit | match after low l with None -> not (R.has_number v l) | Some m -> low < m && R.has_number m l && (not (R.has_number v l) || m <= v)} =
  after_def low l; R.has_number_def v l; (match after low l with None -> () | Some m -> R.has_number_def m l);
  match l with [] -> () | h :: later -> after_told low later v; R.is_numbered_def v h; (match after low l with None -> () | Some m -> R.is_numbered_def m h)
(* [s] are the numbers of the list above [low], in growing order. *)
let (head_told @ total) (low : int) (l : line list) (s : {s : int list | L.grows low s}) (fact : ((v : {v : int | low < v}) -> {u : unit | L.member v s = R.has_number v l})) :
    {u : unit | match s with [] -> after low l === None | x :: _ -> after low l === Some x && low < x && R.has_number x l} =
  L.grows_def low s;
  match s with
  | [] -> (match after low l with None -> () | Some m -> fewer low l; after_told low l m; fact m; L.member_def m s)
  | x :: more -> fact x; L.member_def x s; after_told low l x; (match after low l with None -> () | Some m -> after_told low l m; fact m; L.member_def m s; if m < x then L.above x more m else ())
let (rest_told @ total) (x : int) (more : {m : int list | L.grows x m}) (v : {v : int | x < v}) : {u : unit | L.member v more = L.member v (x :: more)} = L.member_def v (x :: more)
(* All of them: from below the smallest number that a question has. *)
let (all_told @ total) (low : int) (l : line list) (fact : ((v : {v : int | v <= low}) -> {u : unit | not (R.has_number v l)})) : {u : unit | L.grows low (R.numbers_of l)} =
  L.numbers_told l low; let n = R.numbers_of l in L.growing_def n; L.grows_def low n; match n with [] -> () | x :: _ -> L.member_def x n; L.numbers_told l x; if x <= low then fact x else ()
