(* Growing lists of numbers, and what the regions of a list are. *)
open Form_spec
open Region_spec

let[@def] rec member (v : int) (l : int list) : bool = match l with [] -> false | w :: later -> v = w || member v later
(* The numbers grow from above [low] on. *)
let[@def] rec grows (low : int) (l : int list) : bool = match l with [] -> true | v :: later -> low < v && grows v later
let[@def] growing (l : int list) : bool = match l with [] -> true | v :: later -> grows v later
let rec (above @ total) (low : int) (l : {l : int list | grows low l}) (v : {v : int | v <= low}) : {u : unit | not (member v l)} =
  grows_def low l; member_def v l; match l with [] -> () | w :: later -> above w later v
let rec (put_told @ total) (v : int) (l : {l : int list | growing l}) (w : int) : {u : unit | growing (put_in v l) && member w (put_in v l) = (w = v || member w l) && (match put_in v l with [] -> false | x :: _ -> x = v || (match l with [] -> false | y :: _ -> x = y && x < v))} =
  put_in_def v l; growing_def l; growing_def (put_in v l); member_def w l; member_def w (put_in v l); grows_def v l; grows_def v [];
  match l with [] -> member_def w [] | x :: later -> growing_def later; grows_def x later; if x < v then begin put_told v later w; growing_def (put_in v later); grows_def x (put_in v later) end else ()
(* Two growing lists with the same members are the same. *)
let rec (same_growing @ total) (a : {l : int list | growing l}) (b : {l : int list | growing l}) (fact : ((v : int) -> {u : unit | member v a = member v b})) : {u : unit | a === b} =
  growing_def a; growing_def b;
  match a with
  | [] -> (match b with [] -> () | y :: _ -> fact y; member_def y a; member_def y b)
  | x :: later ->
    (match b with
     | [] -> fact x; member_def x a; member_def x b
     | y :: rest ->
       fact x; fact y; member_def x a; member_def x b; member_def y a; member_def y b; (if x < y then above y rest x else if y < x then above x later y else ());
       growing_def later; growing_def rest; grows_def x later; grows_def y rest;
       same_growing later rest (fun v -> fact v; member_def v a; member_def v b; above x later x; above y rest y))

let rec (numbers_told @ total) (l : line list) (v : int) : {u : unit | growing (numbers_of l) && member v (numbers_of l) = has_number v l} =
  numbers_of_def l; has_number_def v l; growing_def []; member_def v [];
  match l with [] -> () | h :: later -> numbers_told later v; is_numbered_def v h; (match h.number with None -> () | Some n -> put_told n (numbers_of later) v)
let rec (joined_none @ total) (a : outline) : {u : unit | joined a [] === a} = joined_def a []; match a with [] -> () | _ :: later -> joined_none later
let rec (joined_joined @ total) (a : outline) (b : outline) (c : outline) : {u : unit | joined (joined a b) c === joined a (joined b c)} =
  joined_def a b; joined_def (joined a b) c; joined_def a (joined b c); match a with [] -> () | _ :: later -> joined_joined later b c
(* How long a list is, as a number without a bound. *)
let[@def] rec long : ('a : immutable_data). 'a list @ immutable total -> Bigint.t = fun l -> match l with [] -> 0Z | _ :: later -> Bigint.add 1Z (long later)
let rec (long_told @ total) : ('a : immutable_data). (l : 'a list) @ immutable total -> {u : unit | Bigint.( <= ) 0Z (long l)} = fun l -> long_def l; match l with [] -> () | _ :: later -> long_told later
