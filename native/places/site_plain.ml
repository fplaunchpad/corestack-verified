(* Section 4 of the rule a second time: which watershed a line of the answer may name, seen from all others. [l] are the watersheds, [f] is a feature
   and [v] a number. *)
open Form_spec
open Shapes_plain

let[@def] rec some_corner (l : corner list list) : bool = match l with [] -> false | r :: later -> some_corner later || (match r with [] -> false | _ :: _ -> true)
let[@def] rec somewhere (o : outline) : bool = match o with [] -> false | p :: later -> somewhere later || some_corner p
let[@def] has_place (f : place) : bool = match f with At _ -> true | Shape o -> somewhere o | Nowhere -> false

let[@def] one (u : unit) : Area_spec.fraction = { Area_spec.n = 1Z; d = 1Z }
let[@def] none (u : unit) : Area_spec.fraction = { Area_spec.n = 0Z; d = 1Z }
(* What lies in the watershed: the area that the two have in common, or for a position all of it or nothing. *)
let[@def] lies (f : place) (l : line list) (v : int) : Area_spec.fraction = match f with Shape o -> both o (land_of v l) | At p -> if is_in p (land_of v l) then one () else none () | Nowhere -> none ()
let[@def] all_of (f : place) : Area_spec.fraction = match f with Shape o -> size_of o | At _ -> one () | Nowhere -> none ()
let[@def] meets (f : place) (l : line list) (v : int) : bool = match f with Shape o -> touching o (land_of v l) | At p -> point_touching p (land_of v l) | Nowhere -> false
(* A line with the number [v] comes before each line with the number [w]. *)
let[@def] rec earlier (v : int) (w : int) (l : line list) : bool = match l with [] -> false | h :: later -> has v h || (not (has w h) && earlier v w later)

let[@def] can (pick : int) (f : place) (l : line list) (v : int) : bool = if pick = 1 then meets f l v else is_some (lies f l v)
(* [v] is given and not [w], when both can be. *)
let[@def] first_of (pick : int) (f : place) (l : line list) (v : int) (w : int) : bool =
  if pick = 1 then earlier v w l else if is_more (lies f l v) (lies f l w) then true else v < w && not (is_more (lies f l w) (lies f l v))
(* No watershed with a number above [low] can be given. *)
let[@def] rec no_one (pick : int) (f : place) (l : line list) (low : int) : bool =
  ghost_ (fewer low l); match after low l with None -> true | Some w -> ghost_ (fewer w l); not (can pick f l w) && no_one pick f l w
[@@decreases lines_after low l]
(* None of them has to be given and not [v]. *)
let[@def] rec no_better (pick : int) (f : place) (l : line list) (v : int) (low : int) : bool =
  ghost_ (fewer low l); match after low l with None -> true | Some w -> ghost_ (fewer w l); (w = v || not (can pick f l w) || not (first_of pick f l w v)) && no_better pick f l v w
[@@decreases lines_after low l]
(* How many of them but [v] share an area with the feature, or hold the position. *)
let[@def] rec besides (f : place) (l : line list) (v : int) (low : int) : Bigint.t =
  ghost_ (fewer low l); match after low l with None -> 0Z | Some w -> ghost_ (fewer w l); Bigint.add (besides f l v w) (if w <> v && is_some (lies f l w) then 1Z else 0Z)
[@@decreases lines_after low l]
let[@def] rec some_line (v : int) (l : line list) : bool = match l with [] -> false | h :: later -> some_line v later || has v h
let[@def] number_in (c : cell) : int = match c with Shape_spec.M -> 0 | Shape_spec.N v -> (match Bigint.to_int_opt v with Some n -> n | None -> 0)

let[@def] row_says (pick : int) (l : line list) (f : place) (r : cell list) : bool =
  match r with
  | [] -> false
  | state :: more ->
    (match more with
     | [] -> false
     | n :: more ->
       (match more with
        | [] -> false
        | share :: more ->
          (match more with
           | [] -> false
           | others :: more ->
             (match more with
              | [] ->
                if not (has_place f) then says state 3Z && says n 0Z && is_missing share && says others 0Z
                else if no_one pick f l 0 then says state 2Z && says n 0Z && is_missing share && says others 0Z
                else begin
                  let v = number_in n in
                  says state 1Z && says n (big v) && some_line v l && can pick f l v && no_better pick f l v 0 && is_share share (lies f l v) (all_of f) && says others (besides f l v 0) end
              | _ -> false))))
let[@def] rec answers (pick : int) (l : line list) (m : line list) (a : cell list list) : bool =
  match m with [] -> (match a with [] -> true | _ -> false) | h :: later -> (match a with [] -> false | r :: rest -> row_says pick l h.place r && answers pick l later rest)
