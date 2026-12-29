(* What a question is, and why it is refused, a second time: each reason by what has to be there for it. *)
open Form_spec
open Shapes_plain

(* {1 What each list has} *)

let[@def] rec count_of : ('a : immutable_data). 'a list @ immutable total -> Bigint.t = fun l -> match l with [] -> 0Z | _ :: later -> Bigint.add (count_of later) 1Z
let[@def] has_number (h : line) : bool = match h.number with Some _ -> true | None -> false
let[@def] is_outline (h : line) : bool = match h.place with Shape _ -> true | _ -> false
let[@def] is_nowhere (h : line) : bool = match h.place with Nowhere -> true | _ -> false
let[@def] one_row (h : line) : bool = match h.rows with [] -> false | _ :: more -> (match more with [] -> true | _ -> false)
let[@def] no_row (h : line) : bool = match h.rows with [] -> true | _ -> false
let[@def] line_is (section : int) (second : bool) (h : line) : bool =
  if section = 3 && not second then Bigint.equal (count_of h.rows) 3Z && not (has_number h) && is_outline h
  else if section = 6 && second then one_row h && has_number h && not (is_outline h)
  else if section = 9 && second then (match h.rows with [] -> false | r :: _ -> (match r with None -> false | Some _ -> one_row h)) && not (has_number h) && is_nowhere h
  else no_row h
    && (if section = 9 then is_nowhere h
        else if section = 6 then is_outline h
        else if section = 3 || (section = 4 && not second) then has_number h && is_outline h
        else if section = 4 then not (has_number h)
        else if section = 8 then has_number h = second && not (is_outline h)
        else not (has_number h) && is_outline h = not (section = 5 && second))
let[@def] rec lines_are (section : int) (second : bool) (l : line list) : bool = match l with [] -> true | h :: later -> lines_are section second later && line_is section second h
(* The choices that a section does not have are 0. *)
let[@def] is_question (q : question) : bool =
  let s = q.section in
  3 <= s && s <= 9 && lines_are s false q.one && lines_are s true q.two
  && Bigint.equal (count_of q.asked) (if s = 3 then 3Z else 0Z)
  && (s = 3 || s = 4 || s = 8 || s = 9 || q.a = 0) && (s = 3 || s = 9 || q.b = 0) && (s = 9 || q.c = 0)
  && (s <> 7 || (Bigint.equal (count_of q.one) 1Z && Bigint.equal (count_of q.two) 0Z))

(* {1 Argument} *)

let[@def] rec some_blank (l : row list) : bool = match l with [] -> false | r :: later -> some_blank later || Names_plain.is_blank r
let[@def] beyond (low : int) (v : int) (high : int) : bool = v < low || high < v
let[@def] bad_argument (q : question) : bool =
  let s = q.section in
  (s = 3 && (beyond 0 q.a 1 || beyond 0 q.b 1_000_000 || some_blank q.asked)) || (s = 4 && beyond 0 q.a 1) || (s = 8 && beyond 1 q.a 1_000)
  || (s = 9 && (beyond 0 q.a 1 || beyond 0 q.b 1 || beyond 1 q.c 1_000))

(* {1 Size} *)

let[@def] rec rings_and_corners (l : corner list list) : Bigint.t = match l with [] -> 0Z | r :: later -> Bigint.add (rings_and_corners later) (Bigint.add 1Z (count_of r))
let[@def] rec all_things (o : outline) : Bigint.t = match o with [] -> 0Z | p :: later -> Bigint.add (all_things later) (Bigint.add 1Z (rings_and_corners p))
let[@def] rec things_of (l : line list) : Bigint.t = match l with [] -> 0Z | h :: later -> Bigint.add (things_of later) (all_things (parts_of h))
let[@def] rec long_row (l : row list) : bool = match l with [] -> false | r :: later -> long_row later || (match r with None -> false | Some t -> Bigint.( < ) 1_000Z (count_of t))
let[@def] rec long_line (l : line list) : bool = match l with [] -> false | h :: later -> long_line later || long_row h.rows
let[@def] rec is_there (v : int) (l : int list) : bool = match l with [] -> false | w :: later -> is_there v later || w = v
let[@def] rec twice_there (l : int list) : bool = match l with [] -> false | v :: later -> twice_there later || is_there v later
let[@def] rec twice_in_row (l : row list) : bool = match l with [] -> false | r :: later -> twice_in_row later || (match r with None -> false | Some t -> twice_there t)
let[@def] rec twice_in_line (l : line list) : bool = match l with [] -> false | h :: later -> twice_in_line later || twice_in_row h.rows
let[@def] bad_size (q : question) : bool =
  Bigint.( < ) 10_000_000Z (count_of q.one) || Bigint.( < ) 10_000_000Z (count_of q.two) || Bigint.( < ) 100_000_000Z (Bigint.add (things_of q.one) (things_of q.two))
  || (if q.section = 9 then Bigint.( < ) 1_000Z (count_of q.two) || not (Bigint.equal (count_of q.one) (big q.c)) || twice_in_line q.two else long_row q.asked || long_line q.one || long_line q.two)

(* {1 Range} *)

let[@def] far_corner (p : corner) : bool = beyond (-180_000_000_000_000_000) p.x 180_000_000_000_000_000 || beyond (-60_000_000_000_000_000) p.y 60_000_000_000_000_000
let[@def] rec far_in_ring (l : corner list) : bool = match l with [] -> false | p :: later -> far_in_ring later || far_corner p
let[@def] rec far_in_part (l : corner list list) : bool = match l with [] -> false | r :: later -> far_in_part later || far_in_ring r
let[@def] rec far_in_outline (o : outline) : bool = match o with [] -> false | p :: later -> far_in_outline later || far_in_part p
let[@def] far_place (h : line) : bool = match h.place with At p -> far_corner p | _ -> far_in_outline (parts_of h)
let[@def] bad_number (q : question) (second : bool) (v : int) : bool =
  let s = q.section in
  if s = 3 || s = 4 then beyond 1 v 1_000_000_000 else if s = 6 && second then beyond 1 v 1_000_000_000_000 else if s = 6 then beyond (-1_000_000_000) v 1_000_000_000
  else if s = 8 then beyond 1 v q.a else beyond 0 v 20_015_114
let[@def] rec bad_class (l : int list) (high : int) : bool = match l with [] -> false | k :: later -> bad_class later high || beyond 1 k high
let[@def] rec bad_row (l : row list) (high : int) : bool = match l with [] -> false | r :: later -> bad_row later high || (match r with None -> false | Some t -> bad_class t high)
let[@def] rec bad_line (q : question) (second : bool) (l : line list) : bool =
  match l with [] -> false | h :: later -> bad_line q second later || far_place h || (match h.number with None -> false | Some v -> bad_number q second v) || (q.section = 9 && bad_row h.rows q.c)

(* The first reason that holds, and 0 when there is none. *)
let[@def] reason (q : question) : Bigint.t = if bad_argument q then 10Z else if bad_size q then 11Z else if bad_line q false q.one || bad_line q true q.two then 12Z else 0Z
