(* From the characters of a line of JSON to the words of question_spec.ml, and from the values of the answer to a line of JSON. Definition.

     {"question": "gaps", "cells": [[0, null, 9], [4, -1, null]], "low": 0, "reach": "size", "tie": "mean", "a": 10, "b": 1}
     {"values": [[0, 44, 90], [40, 61, 90]], "marks": [[0, 1, 0], [0, 1, 1]]}

   The members of a question can stand in any order, each once. *)
open Bigint
open Word_spec
open Token_spec

(* {1 Members}  What a question says, one member after the other, as they stand in the line. [Ties] has 0 for mean, 1 for column and 2 for row, and [Reaches None]
   is the word "size". *)

type member = Kind | Raster of t option list list | Lowest of t | Reaches of t option | Ties of t | Up of t | Down of t

(* The pile [front], from its last to its first, and then [l]. *)
let[@def] rec onto (front : ('a : immutable_data) list) (l : ('a : immutable_data) list) : 'a list = match front with [] -> l | v :: r -> onto r (v :: l)
let[@def] value_in (k : token) : t option option = match k with Null -> Some None | Number v -> Some (Some v) | _ -> None
(* The rows of a raster, and the tokens behind it. Either no row has a cell, or each has one at least. *)
type got_rows = { rows : t option list list; after : token list }
let[@def] rec empty_rows (front : t option list list) (l : token list) : got_rows option =
  match l with
  | Bracket :: Bracket_end :: s :: r -> (match s with Comma -> empty_rows ([] :: front) r | Bracket_end -> Some { rows = onto front [ [] ]; after = r } | _ -> None)
  | _ -> None
(* Behind a bracket or a comma of a row. [row] is a pile of the values in front, and [front] one of the rows in front. *)
let[@def] rec full_rows (row : t option list) (front : t option list list) (l : token list) : got_rows option =
  match l with
  | k :: s :: r ->
    (match value_in k with
      | None -> None
      | Some v ->
        (match s with
          | Comma -> full_rows (v :: row) front r
          | Bracket_end ->
            let row = onto row [ v ] in
            (match r with Bracket_end :: r -> Some { rows = onto front [ row ]; after = r } | Comma :: Bracket :: r -> full_rows [] (row :: front) r | _ -> None)
          | _ -> None))
  | _ -> None
let[@def] rows_in (l : token list) : got_rows option =
  match l with
  | Bracket :: r -> (match r with Bracket_end :: r -> Some { rows = []; after = r } | Bracket :: Bracket_end :: _ -> empty_rows [] r | Bracket :: r -> full_rows [] [] r | _ -> None)
  | _ -> None
type got_member = { member : member; behind : token list }
let[@def] member_in (l : token list) : got_member option =
  match l with
  | Name k :: Colon :: r ->
    (match k with
      | Cells -> (match rows_in r with Some g -> Some { member = Raster g.rows; behind = g.after } | None -> None)
      | Question -> (match r with Name Gaps :: r -> Some { member = Kind; behind = r } | _ -> None)
      | Low -> (match r with Number v :: r -> Some { member = Lowest v; behind = r } | _ -> None)
      | Reach -> (match r with Number v :: r -> Some { member = Reaches (Some v); behind = r } | Name Size :: r -> Some { member = Reaches None; behind = r } | _ -> None)
      | Tie -> (match r with Name Mean :: r -> Some { member = Ties 0Z; behind = r } | Name Column :: r -> Some { member = Ties 1Z; behind = r } | Name Row :: r -> Some { member = Ties 2Z; behind = r } | _ -> None)
      | Scale_a -> (match r with Number v :: r -> Some { member = Up v; behind = r } | _ -> None)
      | Scale_b -> (match r with Number v :: r -> Some { member = Down v; behind = r } | _ -> None)
      | Gaps | Size | Mean | Column | Row | Values | Marks | Refused | Refusal _ -> None)
  | _ -> None
(* At most [n] members, with a comma between two of them, and nothing behind the brace that ends them. *)
let[@def] rec members_from (n : t) (l : token list) : member list option =
  if n <= 0Z then None
  else match member_in l with
    | None -> None
    | Some g ->
      (match g.behind with
        | [ Brace_end ] -> Some [ g.member ]
        | Comma :: r -> (match members_from (n - 1Z) r with Some m -> Some (g.member :: m) | None -> None)
        | _ -> None)
[@@decreases if n <= 0Z then 0Z else n]
let[@def] members_in (l : token list) : member list option = match l with Brace :: r -> members_from 7Z r | _ -> None

(* {2 The same the other way}  The tokens of some members, in front of [l]. *)

let[@def] value_token (v : t option) : token = match v with None -> Null | Some v -> Number v
let[@def] rec put_row (row : t option list) (l : token list) : token list =
  match row with [] -> Bracket_end :: l | v :: r -> (match r with [] -> value_token v :: Bracket_end :: l | _ :: _ -> value_token v :: Comma :: put_row r l)
let[@def] rec put_rows (rows : t option list list) (l : token list) : token list =
  match rows with [] -> Bracket_end :: l | w :: r -> (match r with [] -> Bracket :: put_row w (Bracket_end :: l) | _ :: _ -> Bracket :: put_row w (Comma :: put_rows r l))
let[@def] put_member (m : member) (l : token list) : token list =
  match m with
  | Kind -> Name Question :: Colon :: Name Gaps :: l
  | Raster rows -> Name Cells :: Colon :: Bracket :: put_rows rows l
  | Lowest v -> Name Low :: Colon :: Number v :: l
  | Reaches v -> Name Reach :: Colon :: (match v with Some v -> Number v | None -> Name Size) :: l
  | Ties v -> Name Tie :: Colon :: Name (if v = 0Z then Mean else if v = 1Z then Column else Row) :: l
  | Up v -> Name Scale_a :: Colon :: Number v :: l
  | Down v -> Name Scale_b :: Colon :: Number v :: l
let[@def] rec put_members (l : member list) : token list = match l with [] -> [ Brace_end ] | m :: r -> (match r with [] -> put_member m [ Brace_end ] | _ :: _ -> put_member m (Comma :: put_members r))

(* {1 The words}  Those of question_spec.ml. *)

let[@def] rec length_from (k : t) (l : ('a : immutable_data) list) : t = match l with [] -> k | _ :: r -> length_from (k + 1Z) r
let[@def] length (l : ('a : immutable_data) list) : t = length_from 0Z l
(* What the members say, whatever their order. *)
type sorted = { kind : bool; raster : t option list list option; lowest : t option; how_far : t option option; ties : t option; up : t option; down : t option }
let[@def] rec sorted_out (l : member list) : sorted =
  match l with
  | [] -> { kind = false; raster = None; lowest = None; how_far = None; ties = None; up = None; down = None }
  | m :: r ->
    let s = sorted_out r in
    (match m with
      | Kind -> { s with kind = true } | Raster v -> { s with raster = Some v } | Lowest v -> { s with lowest = Some v } | Reaches v -> { s with how_far = Some v } | Ties v -> { s with ties = Some v }
      | Up v -> { s with up = Some v } | Down v -> { s with down = Some v })
let[@def] rec all_long (n : t) (rows : t option list list) : bool = match rows with [] -> true | w :: r -> length w = n && all_long n r
let[@def] width_of (rows : t option list list) : t = match rows with [] -> 0Z | w :: _ -> length w
let[@def] rec row_words (row : t option list) (l : word list) : word list = match row with [] -> l | v :: r -> Word v :: row_words r l
let[@def] rec cell_words (rows : t option list list) : word list = match rows with [] -> [] | w :: r -> row_words w (cell_words r)
(* There are seven members, one of each kind, and all rows have one length. No words when this is not so. *)
let[@def] gathered (l : member list) : word list =
  let s = sorted_out l in
  if not (length l = 7Z && s.kind) then []
  else match s.raster, s.lowest, s.how_far, s.ties with
    | Some rows, Some low, Some reach, Some tie ->
      (match s.up, s.down with
        | Some a, Some b ->
          if all_long (width_of rows) rows then Word (Some low) :: Word reach :: Word (Some tie) :: Word (Some a) :: Word (Some b) :: Word (Some (width_of rows)) :: Word (Some (length rows)) :: cell_words rows else []
        | _ -> [])
    | _ -> []
let[@def] words_said (l : token list) : word list = match members_in l with Some m -> gathered m | None -> []

(* {1 The answer}  Its texts have a blank behind each comma and colon. *)

let[@def] cell_text (v : t option) (l : text) : text = match v with None -> 110 :: 117 :: 108 :: 108 :: l | Some v -> Text_spec.written v l
(* Without its first two. *)
let[@def] pair_off (a : t option list) : t option list = match a with _ :: _ :: r -> r | _ -> []
(* [n] values, the first of [a] and each second one after it, up to the bracket that ends the row, and then [l]. *)
let[@def] rec row_text (n : t) (a : t option list) (l : text) : text =
  if n <= 0Z then 93 :: l else match a with [] -> 93 :: l | v :: _ -> cell_text v (if n = 1Z then 93 :: l else 44 :: 32 :: row_text (n - 1Z) (pair_off a) l)
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec pairs_off (n : t) (a : t option list) : t option list = if n <= 0Z then a else pairs_off (n - 1Z) (pair_off a)
[@@decreases if n <= 0Z then 0Z else n]
(* [h] rows of [w] values each. *)
let[@def] rec rows_text (w : t) (h : t) (a : t option list) (l : text) : text =
  if h <= 0Z then 93 :: l else 91 :: row_text w a (if h = 1Z then 93 :: l else 44 :: 32 :: rows_text w (h - 1Z) (pairs_off w a) l)
[@@decreases if h <= 0Z then 0Z else h]
(* {"values": [ and then the rows, , "marks": [ and the rows, and } *)
let[@def] raster_text (w : t) (h : t) (a : t option list) : text =
  123 :: 34 :: 118 :: 97 :: 108 :: 117 :: 101 :: 115 :: 34 :: 58 :: 32 :: 91
  :: rows_text w h a (44 :: 32 :: 34 :: 109 :: 97 :: 114 :: 107 :: 115 :: 34 :: 58 :: 32 :: 91 :: rows_text w h (match a with [] -> [] | _ :: r -> r) [ 125; 10 ])
(* {"refused": "Size"} and so on, and null for a line that is no question. *)
let[@def] refused_text (why : t) : text =
  if why = 2Z then [ 110; 117; 108; 108; 10 ]
  else
    123 :: 34 :: 114 :: 101 :: 102 :: 117 :: 115 :: 101 :: 100 :: 34 :: 58 :: 32 :: 34
    :: (if why = 11Z then [ 83; 105; 122; 101; 34; 125; 10 ] else if why = 12Z then [ 82; 101; 97; 99; 104; 34; 125; 10 ] else if why = 13Z then [ 76; 111; 119; 34; 125; 10 ]
        else if why = 14Z then [ 86; 97; 108; 117; 101; 34; 125; 10 ] else [ 83; 99; 97; 108; 101; 34; 125; 10 ])
(* [l] are the words of the question, and [a] the values of its answer. *)
let[@def] answer_text (l : word list) (a : t option list) : text =
  match a with
  | [ Some why ] -> refused_text why
  | _ :: a -> (match l with _ :: _ :: _ :: _ :: _ :: Word (Some w) :: Word (Some h) :: _ -> raster_text w h a | _ -> [ 10 ])
  | [] -> [ 10 ]

(* {1 A line, and all of the input} *)

let[@def] words_in (t : text) : word list = words_said (tokens t)
let[@def] line_answer (t : text) : text = let l = words_in t in answer_text l (Question_spec.reply l)
let[@def] rec line_answers (l : text list) : text list = match l with [] -> [] | t :: r -> line_answer t :: line_answers r
