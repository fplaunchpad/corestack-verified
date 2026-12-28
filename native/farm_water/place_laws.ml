(* [read] of question_spec.ml takes a line exactly when [is_question] of plain.ml holds, and each number of the question is the one at the
   place that is said here. The numbers from place [i] on are [rest_at l i]. *)
open Bigint
open Rule_spec
open Question_spec
open Plain

let[@def] rec rest_at (l : t list) (i : t) : t list = if i <= 0Z then l else match l with [] -> [] | _ :: r -> rest_at r (i - 1Z)
let rec (amount_up @ total) (l : t list) : {u : unit | 0Z <= amount l && length l = amount l} = amount_def l; length_def l; match l with [] -> () | _ :: r -> amount_up r
let rec (step @ total) (l : t list) (i : {i : t | 0Z <= i}) :
    {u : unit | match rest_at l i with [] -> amount l <= i && rest_at l (i + 1Z) === [] && number_at l i = 0Z | v :: r -> i < amount l && number_at l i = v && rest_at l (i + 1Z) === r} =
  rest_at_def l i; rest_at_def l (i + 1Z); number_at_def l i; amount_def l; amount_up l;
  match l with [] -> () | _ :: r -> amount_up r; if i = 0Z then rest_at_def r 0Z else step r (i - 1Z)
let (start @ total) (l : t list) : {u : unit | rest_at l 0Z === l} = rest_at_def l 0Z
let rec (amount_rest @ total) (l : t list) (i : {i : t | 0Z <= i && i <= amount l}) : {u : unit | amount (rest_at l i) = amount l - i} =
  rest_at_def l i; amount_def l; match l with [] -> () | _ :: r -> amount_up r; if i = 0Z then () else amount_rest r (i - 1Z)

(* How many numbers stand from place [i] on. *)
let[@def transparent] below (l : t list) (i : t) : t = if i < amount l then amount l - i else 0Z

(* {1 A line} *)

let[@def] stands (l : t list) (q : question) : bool @ ghost = ghost_ (
  let v (i : t) = number_at l i in
  match q with
  | Correct (gaps, y, x, aets) -> v 0Z = 3Z && gaps === gaps_of (v 1Z) && within 0Z (v 1Z) 2Z && v 2Z = y && v 3Z = x && rest_at l 4Z === aets && amount l = 4Z + amount aets
  | Adequacy (water, decide, annual, aet_year, pet_year, w, months) ->
    v 0Z = 4Z && water === water_named (v 1Z) && decide === decide_of (v 2Z) && annual === annual_of (v 3Z) && within 0Z (v 1Z) 2Z && within 0Z (v 2Z) 1Z && within 0Z (v 3Z) 1Z
    && v 4Z = aet_year && v 5Z = pet_year && v 6Z = w.over && v 7Z = w.under && 1Z <= w.under && rest_at l 8Z === months && amount l = 8Z + amount months
  | Droughts (need, dry, n, years) -> v 0Z = 5Z && v 1Z = need && v 2Z = dry && v 3Z = n && rest_at l 4Z === years && amount l = 4Z + amount years
  | Types (need, kind, n, years) -> v 0Z = 6Z && v 1Z = need && kind === kind_of (v 2Z) && within 0Z (v 2Z) 1Z && v 3Z = n && rest_at l 4Z === years && amount l = 4Z + amount years)

let (read_stands @ total) (l : t list) : {u : unit | match read l with None -> not (is_question l) | Some q -> is_question l && stands l q} =
  let q = read l in
  read_def l; is_question_def l; start l; amount_def l; amount_up l;
  step l 0Z; step l 1Z; step l 2Z; step l 3Z; step l 4Z; step l 5Z; step l 6Z; step l 7Z;
  match l with
  | [] -> ()
  | _ :: r ->
    amount_def r; amount_up r;
    (if 4Z <= amount l then begin amount_rest l 4Z; amount_up (rest_at l 4Z) end else ());
    (if 8Z <= amount l then begin amount_rest l 8Z; amount_up (rest_at l 8Z) end else ());
    three_def (number_at l 1Z); two_def (number_at l 1Z); two_def (number_at l 2Z); two_def (number_at l 3Z);
    (match q with None -> () | Some q -> stands_def l q)
