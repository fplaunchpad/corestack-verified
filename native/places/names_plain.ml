(* Cleaning a text a second time: not step by step, but by its words. A word is a longest row of signs that are no space and stand for none. Two names
   are the same when they have the same words in the same order, and a text without a word is blank. *)

let[@def] in_word (c : int) : bool = not (c = 32 || c = 45 || c = 95 || (9 <= c && c <= 10) || c = 13)
(* The 26 letters A to Z have the numbers from 65 on, and a to z those from 97 on. *)
let[@def] low (c : int) : int = if 64 < c && c < 91 then c + 97 - 65 else c
let[@def] begins_word (l : int list) : bool = match l with [] -> false | c :: _ -> in_word c
let[@def] rec words (l : int list) : int list list =
  match l with
  | [] -> []
  | c :: later ->
    if not (in_word c) then words later
    else if begins_word later then (match words later with [] -> [ [ low c ] ] | w :: more -> (low c :: w) :: more)
    else [ low c ] :: words later
let[@def] rec same_word (v : int list) (w : int list) : bool = match v with [] -> (match w with [] -> true | _ -> false) | c :: v -> (match w with [] -> false | d :: w -> c = d && same_word v w)
let[@def] rec same_words (v : int list list) (w : int list list) : bool = match v with [] -> (match w with [] -> true | _ -> false) | c :: v -> (match w with [] -> false | d :: w -> same_word c d && same_words v w)
let[@def] is_blank (r : int list option) : bool = match r with None -> true | Some l -> (match words l with [] -> true | _ -> false)
let[@def] is_same (r : int list option) (s : int list option) : bool = match r with None -> false | Some a -> (match s with None -> false | Some b -> same_words (words a) (words b))
