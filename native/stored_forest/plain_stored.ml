(* "The trees as text" in section 3 of rule_8.md in other words: the text is written for a tree that is drawn, from its first line on, and the list of nodes is made
   from the drawing. stored_spec.ml goes the other way, from the last line of a text. *)
open Text_spec
open Stored_spec

(* {1 Words} *)

(* The words [l] with the character [c] between two of them. *)
let[@def] rec with_between (c : int) (l : signs list) : signs = match l with [] -> [] | w :: r -> (match r with [] -> w | _ :: _ -> Text_laws.append w (c :: with_between c r))
(* The lines [l], each ended by a newline. *)
let[@def] rec with_newlines (l : signs list) : signs = match l with [] -> [] | w :: r -> Text_laws.append w (10 :: with_newlines r)

(* {1 The drawing}  An end is a leaf, and a fork has two trees below it, first the one for a pixel at most at the limit. The words are as they
   are written. *)

type unused = { size : signs; error : signs }
type ending = { end_unused : unused; leaf : signs }
type fork = { unused : unused; mean : signs; asks : signs; at_limit : signs }
type drawn = End of ending | Fork of fork * drawn * drawn [@@inductive]

open Bigint

let[@def] rec size_of (d : drawn) : t = match d with End _ -> 1Z | Fork (f, low, high) -> 1Z + size_of low + size_of high
(* The list of nodes, of which the first has the place [i], and behind it [later]. The nodes below a limit come first. *)
let[@def] rec list_of (i : t) (d : drawn) (later : Asked_spec.node list) : Asked_spec.node list =
  match d with
  | End e -> (match decimal 6Z e.leaf with Some v -> Asked_spec.Leaf v :: later | None -> later)
  | Fork (f, low, high) ->
    (match feature_of f.asks, decimal 9Z f.at_limit with
      | Some feature, Some limit ->
        let second = i + 1Z + size_of low in
        Asked_spec.Split { Asked_spec.feature; limit; at_most = i + 1Z; beyond = second } :: list_of (i + 1Z) low (list_of second high later)
      | _ -> later)

(* {1 The writing} *)

(* [n] empty words. Each gives one blank in front of the word behind them. *)
let[@def] rec gaps (n : t) (l : signs list) : signs list = if n <= 0Z then l else [] :: gaps (n - 1Z) l
[@@decreases if n <= 0Z then 0Z else n]
(* The words behind the number of a node: the question, or the word root, then N, E and V, the number in brackets at the root, and a star at a leaf. The word root
   is 114 111 111 116, <= is 60 61, > is 62, and a star is 42. *)
let[@def] star_word (star : bool) : signs list = if star then [ [ 42 ] ] else []
let[@def] words_from (side : side) (u : unused) (value : signs) (star : bool) : signs list =
  match side with
  | Root image -> [ 114; 111; 111; 116 ] :: u.size :: u.error :: value :: image :: star_word star
  | Upto a -> a.name :: [ 60; 61 ] :: a.bound :: u.size :: u.error :: value :: star_word star
  | Above a -> a.name :: [ 62 ] :: a.bound :: u.size :: u.error :: value :: star_word star
(* The line of the node [k] with [n] blanks in front. Behind k is a bracket, 41. *)
let[@def] line_of (k : t) (n : t) (side : side) (u : unused) (value : signs) (star : bool) : signs = with_between 32 (gaps n (digits k [ 41 ] :: words_from side u value star))
(* The lines of [d], which has the number [k] at its top, and behind them [later]. The children have the numbers 2k and 2k + 1, and two blanks more. *)
let[@def] rec lines_of (k : t) (n : t) (side : side) (d : drawn) (later : signs list) : signs list =
  match d with
  | End e -> line_of k n side e.end_unused e.leaf true :: later
  | Fork (f, low, high) ->
    line_of k n side f.unused f.mean false
    :: lines_of (2Z * k) (n + 2Z) (Upto { name = f.asks; bound = f.at_limit }) low (lines_of (2Z * k + 1Z) (n + 2Z) (Above { name = f.asks; bound = f.at_limit }) high later)

(* A drawing of a whole tree, with the number in brackets that stands at its root. *)
type picture = { image : signs; tree : drawn }
let[@def] text_of (p : picture) : signs = with_newlines (lines_of 1Z 0Z (Root p.image) p.tree [])

(* {1 What can be drawn} *)

let[@def] is_unused (u : unused) : bool = is_loose u.size && is_loose u.error
let[@def] rec is_drawn (d : drawn) : bool =
  match d with
  | End e -> is_unused e.end_unused && (match decimal 6Z e.leaf with Some _ -> true | None -> false)
  | Fork (f, low, high) ->
    is_unused f.unused && is_loose_signed f.mean && (match feature_of f.asks with Some _ -> true | None -> false)
    && (match decimal 9Z f.at_limit with Some _ -> true | None -> false)
    && is_drawn low && is_drawn high
let[@def] is_picture (p : picture) : bool = is_bracketed p.image && is_drawn p.tree

(* {1 The words in other words}  A number counts by its places, from the last digit on, and the point says how many of its digits are behind it. *)

(* What stands in [w] before the first [c], and what stands behind it, or none when there is no [c]. *)
let[@def] rec until (c : int) (w : signs) : signs = match w with [] -> [] | d :: r -> if is d c then [] else d :: until c r
let[@def] rec beyond (c : int) (w : signs) : signs option = match w with [] -> None | d :: r -> if is d c then Some r else beyond c r
let[@def] has_some (w : signs) : bool = match w with [] -> false | _ :: _ -> true
(* The digits [w] as a number that is [tens p] times as large. *)
let[@def] times_tens (p : t) (w : signs) : t option = match Text_laws.value w with Some v -> Some (v * tens p) | None -> None
let[@def] plain_unsigned (p : t) (w : signs) : t option =
  let whole = until 46 w in
  match beyond 46 w with
  | None -> if has_some whole then times_tens p whole else None
  | Some part ->
    let n = Asked_spec.many part in
    if has_some whole && has_some part && n <= p then times_tens (p - n) (Text_laws.append whole part) else None
let[@def] plain_decimal (p : t) (w : signs) : t option =
  match w with [] -> None | c :: r -> if is c 45 then (match plain_unsigned p r with Some v -> Some (0Z - v) | None -> None) else plain_unsigned p w
(* The number of the characters [c] in [w]. *)
let[@def] rec how_many (c : int) (w : signs) : t = match w with [] -> 0Z | d :: r -> (if is d c then 1Z else 0Z) + how_many c r
let[@def] rec digits_and_points (w : signs) : bool = match w with [] -> true | c :: r -> (is_numeral c || is c 46) && digits_and_points r
let[@def] plain_loose (w : signs) : bool = digits_and_points w && how_many 46 w <= 1Z && how_many 46 w < Asked_spec.many w
(* The name at the place [k] of a list. *)
let[@def] rec name_at (k : t) (l : signs list) : signs option = match l with [] -> None | w :: r -> if k = 0Z then Some w else name_at (k - 1Z) r
