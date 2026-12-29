(* Section 3 of the rule a second time: what the lines of the answer have to say. *)
open Form_spec
open Shapes_plain

let[@def] rec nameless (l : row list) : bool = match l with [] -> false | r :: later -> nameless later || Names_plain.is_blank r
let[@def] rec all_same (l : row list) (m : row list) : bool = match l with [] -> (match m with [] -> true | _ -> false) | r :: l -> (match m with [] -> false | s :: m -> all_same l m && Names_plain.is_same r s)
let[@def] is_asked (asked : row list) (h : line) : bool = all_same h.rows asked && not (nameless h.rows)
type which = Asked of row list | Nameless
let[@def] rec lines_that (w : which) (l : line list) : Bigint.t =
  match l with [] -> 0Z | h :: later -> Bigint.add (lines_that w later) (if (match w with Asked t -> is_asked t h | Nameless -> nameless h.rows) then 1Z else 0Z)
let[@def] rec asked_land (asked : row list) (l : line list) : outline = match l with [] -> [] | h :: later -> onto (if is_asked asked h then parts_of h else []) (asked_land asked later)

(* The watershed [v] is one of the answer. [least] is in millionths of its own area. *)
let[@def] belongs (q : question) (v : int) : bool =
  let g = land_of v q.two in let t = asked_land q.asked q.one in
  if q.a = 1 then touching g t
  else begin
    let s = both g t in let own = size_of g in
    is_some s && Bigint.( <= ) (Bigint.mul (big q.b) (Bigint.mul own.Area_spec.n s.Area_spec.d)) (Bigint.mul 1_000_000Z (Bigint.mul s.Area_spec.n own.Area_spec.d)) end
let[@def] row_says (q : question) (v : int) (r : cell list) : bool =
  match r with
  | n :: more -> (match more with [] -> false | c :: rest -> (match rest with [] -> says n (big v) && is_share c (both (land_of v q.two) (asked_land q.asked q.one)) (size_of (land_of v q.two)) | _ -> false))
  | [] -> false
(* One line for each watershed that belongs, by growing number, from those above [low] on. *)
let[@def] rec rows_say (q : question) (low : int) (a : cell list list) : bool =
  ghost_ (fewer low q.two);
  match after low q.two with
  | None -> (match a with [] -> true | _ -> false)
  | Some v -> ghost_ (fewer v q.two); if belongs q v then (match a with [] -> false | r :: rest -> row_says q v r && rows_say q v rest) else rows_say q v a
[@@decreases lines_after low q.two]
let[@def] rec without_area (q : question) (low : int) : Bigint.t =
  ghost_ (fewer low q.two);
  match after low q.two with None -> 0Z | Some v -> ghost_ (fewer v q.two); Bigint.add (without_area q v) (if is_some (size_of (land_of v q.two)) then 0Z else 1Z)
[@@decreases lines_after low q.two]

let[@def] answers (q : question) (a : cell list list) : bool =
  match a with
  | [] -> false
  | first :: rest ->
    (match first with
     | [] -> false
     | f :: more ->
       (match more with
        | [] -> false
        | b :: more ->
          (match more with
           | [] -> false
           | e :: more -> (match more with [] -> says f (lines_that (Asked q.asked) q.one) && says b (lines_that Nameless q.one) && says e (without_area q 0) && rows_say q 0 rest | _ -> false))))
