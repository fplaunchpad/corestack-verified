(* The words of a text and what each one says, apart from the reader of [text.ml], and numbers written as words. *)
open Text

(* {1 Cutting}  A text is cut at every blank, and what is empty between two cuts is no word. *)

let[@def] rec cut (l : text) : text list =
  match l with
  | [] -> [[]]
  | c :: later -> (match cut later with [] -> [] | w :: more -> if c = 32 || (9 <= c && c <= 10) || c = 13 then [] :: w :: more else (c :: w) :: more)
let[@def] rec filled (l : text list) : text list = match l with [] -> [] | w :: later -> (match w with [] -> filled later | _ -> w :: filled later)
let[@def] words (l : text) : text list = filled (cut l)

(* Nothing but the blanks is lost: the letters of the words and the blanks are all characters of the text. *)
let[@def] rec size (l : text) : int = match l with [] -> 0 | _ :: later -> 1 + size later
let[@def] rec sizes (l : text list) : int = match l with [] -> 0 | w :: later -> size w + sizes later
let[@def] rec blanks (l : text) : int = match l with [] -> 0 | c :: later -> (if c = 32 || (9 <= c && c <= 10) || c = 13 then 1 else 0) + blanks later
let rec (filled_size @ total) (l : text list) : {u : unit | sizes (filled l) = sizes l} =
  filled_def l; sizes_def l; size_def []; sizes_def (filled l); match l with [] -> () | _ :: later -> filled_size later
let rec (cut_size @ total) (l : text) : {u : unit | sizes (cut l) + blanks l = size l && (match cut l with [] -> false | _ -> true)} =
  cut_def l; blanks_def l; size_def l; sizes_def (cut l); size_def [];
  match l with
  | [] -> sizes_def []
  | c :: later -> cut_size later; (match cut later with [] -> () | w :: more -> sizes_def (w :: more); size_def (c :: w); sizes_def ([] :: w :: more))
let (words_size @ total) (l : text) : {u : unit | sizes (words l) + blanks l = size l} = words_def l; cut_size l; filled_size (cut l)

(* The blanks are the space, the tab, the line feed and the return: a text of one of these characters has no word, and a
   text of any other character is a word. *)
let (blanks_are @ total) (c : int) : {u : unit | words [c] === (if c = 0x20 || c = 0x09 || c = 0x0a || c = 0x0d then [] else [[c]])} =
  words_def [c]; cut_def [c]; cut_def []; filled_def [[]; []]; filled_def [[]]; filled_def [[c]]; filled_def []

(* {1 What a word says} *)

(* The ten digits, one by one, and -1 for every other character. *)
let[@def] digit (c : int) : Bigint.t =
  if c = 48 then 0Z else if c = 49 then 1Z else if c = 50 then 2Z else if c = 51 then 3Z else if c = 52 then 4Z
  else if c = 53 then 5Z else if c = 54 then 6Z else if c = 55 then 7Z else if c = 56 then 8Z else if c = 57 then 9Z else -1Z
let[@def] rec only_digits (w : text) : bool = match w with [] -> true | c :: later -> digit c <> -1Z && only_digits later

(* The first of n digits counts 10^(n - 1) times. *)
let[@def] rec ten_to (w : text) : Bigint.t = match w with [] -> 1Z | _ :: later -> Bigint.mul 10Z (ten_to later)
let[@def] rec worth (w : text) : Bigint.t = match w with [] -> 0Z | c :: later -> Bigint.add (Bigint.mul (digit c) (ten_to later)) (worth later)

(* A number is a minus or nothing, and then one or more digits and nothing else. *)
let[@def] is_numeral (w : text) (v : Bigint.t) : bool =
  match w with
  | [] -> false
  | c :: later ->
    if c = 45 then (match later with [] -> false | _ -> true) && only_digits later && v = Bigint.neg (worth later) else only_digits w && v = worth w

let[@def] spells (w : text) (t : word) : bool = match t with Unknown -> false | Number v -> is_numeral w v | _ -> same_text w (letters t)

(* The words of the text are these, one by one. *)
let[@def] rec say (l : text list) (t : word list) : bool = match l, t with [], [] -> true | w :: l, x :: t -> spells w x && say l t | _ -> false

(* {1 Writing} *)

(* The digits of [v], which is not below 0, and then [rest]. *)
let[@def] rec digits (v : Bigint.t) (rest : text) : text =
  let c = 48 + (match Bigint.to_int_opt (Bigint.modulo v 10Z) with Some d -> d | None -> 0) in
  if Bigint.( < ) v 10Z then c :: rest else digits (Bigint.div v 10Z) (c :: rest)
[@@decreases if Bigint.( < ) v 0Z then 0Z else v]
let[@def] written (v : Bigint.t) : text = if Bigint.( < ) v 0Z then 45 :: digits (Bigint.neg v) [] else digits v []

(* {1 Names} *)

let[@def] rec dense (w : text) : bool = match w with [] -> true | c :: later -> 33 <= c && dense later
let rec (same_self @ total) (a : text) : {u : unit | same_text a a} = same_text_def a a; match a with [] -> () | _ :: later -> same_self later
let rec (same_is @ total) (a : text) (b : text) : {u : unit | not (same_text a b) || a === b} =
  same_text_def a b; match a, b with x :: a, y :: b -> same_is a b | _ -> ()
let[@def] is_named (w : word) : bool = match w with Number _ | Unknown -> false | _ -> true

(* No text is two names, and none is a number. *)
let (not_name @ total) (w : text) (n : {n : word | not (letters n === w)}) : {u : unit | not (is_name w n)} = is_name_def w n; same_is w (letters n)
let (is_shares_ @ total) () : {u : unit | word_of (letters Shares_) === Shares_} =
  let w = letters Shares_ in letters_def Shares_; word_of_def w;  is_name_def w Shares_; same_self w
let (is_largest_ @ total) () : {u : unit | word_of (letters Largest_) === Largest_} =
  let w = letters Largest_ in letters_def Largest_; word_of_def w; letters_def Shares_; not_name w Shares_; is_name_def w Largest_; same_self w
let (is_list_ @ total) () : {u : unit | word_of (letters List_) === List_} =
  let w = letters List_ in letters_def List_; word_of_def w; letters_def Shares_; not_name w Shares_; letters_def Largest_; not_name w Largest_; is_name_def w List_; same_self w
let (is_yield_ @ total) () : {u : unit | word_of (letters Yield_) === Yield_} =
  let w = letters Yield_ in letters_def Yield_; word_of_def w; letters_def Shares_; not_name w Shares_; letters_def Largest_; not_name w Largest_; letters_def List_; not_name w List_; is_name_def w Yield_; same_self w
let (is_rocks_ @ total) () : {u : unit | word_of (letters Rocks_) === Rocks_} =
  let w = letters Rocks_ in letters_def Rocks_; word_of_def w; letters_def Shares_; not_name w Shares_; letters_def Largest_; not_name w Largest_; letters_def List_; not_name w List_; letters_def Yield_; not_name w Yield_; is_name_def w Rocks_; same_self w
let (is_stage_ @ total) () : {u : unit | word_of (letters Stage_) === Stage_} =
  let w = letters Stage_ in letters_def Stage_; word_of_def w; letters_def Shares_; not_name w Shares_; letters_def Largest_; not_name w Largest_; letters_def List_; not_name w List_; letters_def Yield_; not_name w Yield_; letters_def Rocks_; not_name w Rocks_; is_name_def w Stage_; same_self w
let (is_villages_ @ total) () : {u : unit | word_of (letters Villages_) === Villages_} =
  let w = letters Villages_ in letters_def Villages_; word_of_def w; letters_def Shares_; not_name w Shares_; letters_def Largest_; not_name w Largest_; letters_def List_; not_name w List_; letters_def Yield_; not_name w Yield_; letters_def Rocks_; not_name w Rocks_; letters_def Stage_; not_name w Stage_; is_name_def w Villages_; same_self w
let (is_mean_ @ total) () : {u : unit | word_of (letters Mean_) === Mean_} =
  let w = letters Mean_ in letters_def Mean_; word_of_def w; letters_def Shares_; not_name w Shares_; letters_def Largest_; not_name w Largest_; letters_def List_; not_name w List_; letters_def Yield_; not_name w Yield_; letters_def Rocks_; not_name w Rocks_; letters_def Stage_; not_name w Stage_; letters_def Villages_; not_name w Villages_; is_name_def w Mean_; same_self w
let (is_intensity_ @ total) () : {u : unit | word_of (letters Intensity_) === Intensity_} =
  let w = letters Intensity_ in letters_def Intensity_; word_of_def w; letters_def Shares_; not_name w Shares_; letters_def Largest_; not_name w Largest_; letters_def List_; not_name w List_; letters_def Yield_; not_name w Yield_; letters_def Rocks_; not_name w Rocks_; letters_def Stage_; not_name w Stage_; letters_def Villages_; not_name w Villages_; letters_def Mean_; not_name w Mean_; is_name_def w Intensity_; same_self w
let (is_by_rock @ total) () : {u : unit | word_of (letters By_rock) === By_rock} =
  let w = letters By_rock in letters_def By_rock; word_of_def w; letters_def Shares_; not_name w Shares_; letters_def Largest_; not_name w Largest_; letters_def List_; not_name w List_; letters_def Yield_; not_name w Yield_; letters_def Rocks_; not_name w Rocks_; letters_def Stage_; not_name w Stage_; letters_def Villages_; not_name w Villages_; letters_def Mean_; not_name w Mean_; letters_def Intensity_; not_name w Intensity_; is_name_def w By_rock; same_self w
let (is_by_polygon @ total) () : {u : unit | word_of (letters By_polygon) === By_polygon} =
  let w = letters By_polygon in letters_def By_polygon; word_of_def w; letters_def Shares_; not_name w Shares_; letters_def Largest_; not_name w Largest_; letters_def List_; not_name w List_; letters_def Yield_; not_name w Yield_; letters_def Rocks_; not_name w Rocks_; letters_def Stage_; not_name w Stage_; letters_def Villages_; not_name w Villages_; letters_def Mean_; not_name w Mean_; letters_def Intensity_; not_name w Intensity_; letters_def By_rock; not_name w By_rock; is_name_def w By_polygon; same_self w
let (is_gap_known @ total) () : {u : unit | word_of (letters Gap_known) === Gap_known} =
  let w = letters Gap_known in letters_def Gap_known; word_of_def w; letters_def Shares_; not_name w Shares_; letters_def Largest_; not_name w Largest_; letters_def List_; not_name w List_; letters_def Yield_; not_name w Yield_; letters_def Rocks_; not_name w Rocks_; letters_def Stage_; not_name w Stage_; letters_def Villages_; not_name w Villages_; letters_def Mean_; not_name w Mean_; letters_def Intensity_; not_name w Intensity_; letters_def By_rock; not_name w By_rock; letters_def By_polygon; not_name w By_polygon; is_name_def w Gap_known; same_self w
let (is_gap_zero @ total) () : {u : unit | word_of (letters Gap_zero) === Gap_zero} =
  let w = letters Gap_zero in letters_def Gap_zero; word_of_def w; letters_def Shares_; not_name w Shares_; letters_def Largest_; not_name w Largest_; letters_def List_; not_name w List_; letters_def Yield_; not_name w Yield_; letters_def Rocks_; not_name w Rocks_; letters_def Stage_; not_name w Stage_; letters_def Villages_; not_name w Villages_; letters_def Mean_; not_name w Mean_; letters_def Intensity_; not_name w Intensity_; letters_def By_rock; not_name w By_rock; letters_def By_polygon; not_name w By_polygon; letters_def Gap_known; not_name w Gap_known; is_name_def w Gap_zero; same_self w
let (is_steps_ @ total) () : {u : unit | word_of (letters Steps_) === Steps_} =
  let w = letters Steps_ in letters_def Steps_; word_of_def w; letters_def Shares_; not_name w Shares_; letters_def Largest_; not_name w Largest_; letters_def List_; not_name w List_; letters_def Yield_; not_name w Yield_; letters_def Rocks_; not_name w Rocks_; letters_def Stage_; not_name w Stage_; letters_def Villages_; not_name w Villages_; letters_def Mean_; not_name w Mean_; letters_def Intensity_; not_name w Intensity_; letters_def By_rock; not_name w By_rock; letters_def By_polygon; not_name w By_polygon; letters_def Gap_known; not_name w Gap_known; letters_def Gap_zero; not_name w Gap_zero; is_name_def w Steps_; same_self w
let (is_degrees_ @ total) () : {u : unit | word_of (letters Degrees_) === Degrees_} =
  let w = letters Degrees_ in letters_def Degrees_; word_of_def w; letters_def Shares_; not_name w Shares_; letters_def Largest_; not_name w Largest_; letters_def List_; not_name w List_; letters_def Yield_; not_name w Yield_; letters_def Rocks_; not_name w Rocks_; letters_def Stage_; not_name w Stage_; letters_def Villages_; not_name w Villages_; letters_def Mean_; not_name w Mean_; letters_def Intensity_; not_name w Intensity_; letters_def By_rock; not_name w By_rock; letters_def By_polygon; not_name w By_polygon; letters_def Gap_known; not_name w Gap_known; letters_def Gap_zero; not_name w Gap_zero; letters_def Steps_; not_name w Steps_; is_name_def w Degrees_; same_self w
let (is_ring @ total) () : {u : unit | word_of (letters Ring) === Ring} =
  let w = letters Ring in letters_def Ring; word_of_def w; letters_def Shares_; not_name w Shares_; letters_def Largest_; not_name w Largest_; letters_def List_; not_name w List_; letters_def Yield_; not_name w Yield_; letters_def Rocks_; not_name w Rocks_; letters_def Stage_; not_name w Stage_; letters_def Villages_; not_name w Villages_; letters_def Mean_; not_name w Mean_; letters_def Intensity_; not_name w Intensity_; letters_def By_rock; not_name w By_rock; letters_def By_polygon; not_name w By_polygon; letters_def Gap_known; not_name w Gap_known; letters_def Gap_zero; not_name w Gap_zero; letters_def Steps_; not_name w Steps_; letters_def Degrees_; not_name w Degrees_; is_name_def w Ring; same_self w
let (is_part @ total) () : {u : unit | word_of (letters Part) === Part} =
  let w = letters Part in letters_def Part; word_of_def w; letters_def Shares_; not_name w Shares_; letters_def Largest_; not_name w Largest_; letters_def List_; not_name w List_; letters_def Yield_; not_name w Yield_; letters_def Rocks_; not_name w Rocks_; letters_def Stage_; not_name w Stage_; letters_def Villages_; not_name w Villages_; letters_def Mean_; not_name w Mean_; letters_def Intensity_; not_name w Intensity_; letters_def By_rock; not_name w By_rock; letters_def By_polygon; not_name w By_polygon; letters_def Gap_known; not_name w Gap_known; letters_def Gap_zero; not_name w Gap_zero; letters_def Steps_; not_name w Steps_; letters_def Degrees_; not_name w Degrees_; letters_def Ring; not_name w Ring; is_name_def w Part; same_self w
let (is_polygon_ @ total) () : {u : unit | word_of (letters Polygon_) === Polygon_} =
  let w = letters Polygon_ in letters_def Polygon_; word_of_def w; letters_def Shares_; not_name w Shares_; letters_def Largest_; not_name w Largest_; letters_def List_; not_name w List_; letters_def Yield_; not_name w Yield_; letters_def Rocks_; not_name w Rocks_; letters_def Stage_; not_name w Stage_; letters_def Villages_; not_name w Villages_; letters_def Mean_; not_name w Mean_; letters_def Intensity_; not_name w Intensity_; letters_def By_rock; not_name w By_rock; letters_def By_polygon; not_name w By_polygon; letters_def Gap_known; not_name w Gap_known; letters_def Gap_zero; not_name w Gap_zero; letters_def Steps_; not_name w Steps_; letters_def Degrees_; not_name w Degrees_; letters_def Ring; not_name w Ring; letters_def Part; not_name w Part; is_name_def w Polygon_; same_self w
let (is_shape @ total) () : {u : unit | word_of (letters Shape) === Shape} =
  let w = letters Shape in letters_def Shape; word_of_def w; letters_def Shares_; not_name w Shares_; letters_def Largest_; not_name w Largest_; letters_def List_; not_name w List_; letters_def Yield_; not_name w Yield_; letters_def Rocks_; not_name w Rocks_; letters_def Stage_; not_name w Stage_; letters_def Villages_; not_name w Villages_; letters_def Mean_; not_name w Mean_; letters_def Intensity_; not_name w Intensity_; letters_def By_rock; not_name w By_rock; letters_def By_polygon; not_name w By_polygon; letters_def Gap_known; not_name w Gap_known; letters_def Gap_zero; not_name w Gap_zero; letters_def Steps_; not_name w Steps_; letters_def Degrees_; not_name w Degrees_; letters_def Ring; not_name w Ring; letters_def Part; not_name w Part; letters_def Polygon_; not_name w Polygon_; is_name_def w Shape; same_self w
let (is_row @ total) () : {u : unit | word_of (letters Row) === Row} =
  let w = letters Row in letters_def Row; word_of_def w; letters_def Shares_; not_name w Shares_; letters_def Largest_; not_name w Largest_; letters_def List_; not_name w List_; letters_def Yield_; not_name w Yield_; letters_def Rocks_; not_name w Rocks_; letters_def Stage_; not_name w Stage_; letters_def Villages_; not_name w Villages_; letters_def Mean_; not_name w Mean_; letters_def Intensity_; not_name w Intensity_; letters_def By_rock; not_name w By_rock; letters_def By_polygon; not_name w By_polygon; letters_def Gap_known; not_name w Gap_known; letters_def Gap_zero; not_name w Gap_zero; letters_def Steps_; not_name w Steps_; letters_def Degrees_; not_name w Degrees_; letters_def Ring; not_name w Ring; letters_def Part; not_name w Part; letters_def Polygon_; not_name w Polygon_; letters_def Shape; not_name w Shape; is_name_def w Row; same_self w
let (is_map @ total) () : {u : unit | word_of (letters Map) === Map} =
  let w = letters Map in letters_def Map; word_of_def w; letters_def Shares_; not_name w Shares_; letters_def Largest_; not_name w Largest_; letters_def List_; not_name w List_; letters_def Yield_; not_name w Yield_; letters_def Rocks_; not_name w Rocks_; letters_def Stage_; not_name w Stage_; letters_def Villages_; not_name w Villages_; letters_def Mean_; not_name w Mean_; letters_def Intensity_; not_name w Intensity_; letters_def By_rock; not_name w By_rock; letters_def By_polygon; not_name w By_polygon; letters_def Gap_known; not_name w Gap_known; letters_def Gap_zero; not_name w Gap_zero; letters_def Steps_; not_name w Steps_; letters_def Degrees_; not_name w Degrees_; letters_def Ring; not_name w Ring; letters_def Part; not_name w Part; letters_def Polygon_; not_name w Polygon_; letters_def Shape; not_name w Shape; letters_def Row; not_name w Row; is_name_def w Map; same_self w

let (named @ total) (w : {w : word | is_named w}) : {u : unit | word_of (letters w) === w} =
  is_named_def w;
  match w with
  | Shares_ -> is_shares_ ()
  | Largest_ -> is_largest_ ()
  | List_ -> is_list_ ()
  | Yield_ -> is_yield_ ()
  | Rocks_ -> is_rocks_ ()
  | Stage_ -> is_stage_ ()
  | Villages_ -> is_villages_ ()
  | Mean_ -> is_mean_ ()
  | Intensity_ -> is_intensity_ ()
  | By_rock -> is_by_rock ()
  | By_polygon -> is_by_polygon ()
  | Gap_known -> is_gap_known ()
  | Gap_zero -> is_gap_zero ()
  | Steps_ -> is_steps_ ()
  | Degrees_ -> is_degrees_ ()
  | Ring -> is_ring ()
  | Part -> is_part ()
  | Polygon_ -> is_polygon_ ()
  | Shape -> is_shape ()
  | Row -> is_row ()
  | Map -> is_map ()
  | Number _ | Unknown -> ()

(* {1 A number is read as itself} *)

type natural = {v : Bigint.t | Bigint.( <= ) 0Z v}

let rec (digits_say @ total) (v : natural) (rest : text) :
    {u : unit | value 0Z (digits v rest) = value v rest && (match digits v rest with c :: _ -> 48 <= c && c <= 57 | [] -> false) && (not (dense rest) || dense (digits v rest))} =
  digits_def v rest;
  let last = Bigint.modulo v 10Z in
  let c = 48 + (match Bigint.to_int_opt last with Some d -> d | None -> 0) in
  is_digit_def c; dense_def (c :: rest);
  if Bigint.( < ) v 10Z then value_def 0Z (c :: rest)
  else begin
    let q = Bigint.div v 10Z in
    digits_say q (c :: rest); value_def q (c :: rest)
  end
[@@decreases if Bigint.( < ) v 0Z then 0Z else v]

(* A text that begins with a digit or a minus is no name. *)
let (no_name @ total) (w : {w : text | match w with [] -> false | c :: _ -> c < 58}) : {u : unit | word_of w === number w} =
  word_of_def w; letters_def Shares_; not_name w Shares_; letters_def Largest_; not_name w Largest_; letters_def List_; not_name w List_; letters_def Yield_; not_name w Yield_; letters_def Rocks_; not_name w Rocks_; letters_def Stage_; not_name w Stage_; letters_def Villages_; not_name w Villages_; letters_def Mean_; not_name w Mean_; letters_def Intensity_; not_name w Intensity_; letters_def By_rock; not_name w By_rock; letters_def By_polygon; not_name w By_polygon; letters_def Gap_known; not_name w Gap_known; letters_def Gap_zero; not_name w Gap_zero; letters_def Steps_; not_name w Steps_; letters_def Degrees_; not_name w Degrees_; letters_def Ring; not_name w Ring; letters_def Part; not_name w Part; letters_def Polygon_; not_name w Polygon_; letters_def Shape; not_name w Shape; letters_def Row; not_name w Row; letters_def Map; not_name w Map; ()

let (number_word @ total) (v : Bigint.t) : {u : unit | word_of (written v) === Number v && dense (written v) && (match written v with [] -> false | _ -> true)} =
  written_def v; let w = written v in dense_def []; number_def w;
  let size = if Bigint.( < ) v 0Z then Bigint.neg v else v in
  digits_say size []; value_def size []; no_name w; dense_def (45 :: digits size [])


(* {1 The reader reads what the word says} *)

let rec (value_worth @ total) (size : {v : Bigint.t | Bigint.( <= ) 0Z v}) (w : text) :
    {u : unit | if only_digits w then value size w = Bigint.add (Bigint.mul size (ten_to w)) (worth w) && Bigint.( <= ) 0Z (value size w) else value size w = -1Z} =
  value_def size w; only_digits_def w; worth_def w; ten_to_def w;
  match w with
  | [] -> ()
  | c :: later ->
    is_digit_def c; digit_def c;
    if is_digit c then begin
      let d = Bigint.of_int (c - 48) in
      value_worth (Bigint.add (Bigint.mul 10Z size) d) later;
      let _ : {u : unit | digit c = d} = () in
      let p = ghost_ (ten_to later) in
      let _ : {u : unit | Bigint.mul (Bigint.add (Bigint.mul 10Z size) d) p = Bigint.add (Bigint.mul size (Bigint.mul 10Z p)) (Bigint.mul d p)} = () in ()
    end else ()

let (number_says @ total) (w : text) (v : Bigint.t) :
    {u : unit | (match number w with Number x -> is_numeral w x | Unknown -> true | _ -> false) && (not (is_numeral w v) || number w === Number v)} =
  number_def w; is_numeral_def w v; value_worth 0Z w;
  (match number w with Number x -> is_numeral_def w x | _ -> ());
  match w with [] -> () | c :: later -> value_worth 0Z later; only_digits_def w; digit_def 45

(* A numeral begins with a digit or a minus, and so it is no name. *)
let (numeral_start @ total) (w : text) (v : {v : Bigint.t | is_numeral w v}) : {u : unit | match w with [] -> false | c :: _ -> c < 58} =
  is_numeral_def w v; only_digits_def w; match w with [] -> () | c :: _ -> digit_def c

(* The reader finds a word exactly when the text spells it. *)
let (word_right @ total) (w : text) (t : word) : {u : unit | (word_of w === Unknown || spells w (word_of w)) && (not (spells w t) || (word_of w === t && not (t === Unknown)))} =
  spells_def w t; let r = word_of w in spells_def w r;
  (match t with
   | Unknown -> ()
   | Number v -> if is_numeral w v then begin numeral_start w v; no_name w; number_says w v end else ()
   | _ -> is_named_def t; same_is w (letters t); named t);
  (word_of_def w; is_name_def w Shares_; is_name_def w Largest_; is_name_def w List_; is_name_def w Yield_; is_name_def w Rocks_; is_name_def w Stage_; is_name_def w Villages_; is_name_def w Mean_; is_name_def w Intensity_; is_name_def w By_rock; is_name_def w By_polygon; is_name_def w Gap_known; is_name_def w Gap_zero; is_name_def w Steps_; is_name_def w Degrees_; is_name_def w Ring; is_name_def w Part; is_name_def w Polygon_; is_name_def w Shape; is_name_def w Row; is_name_def w Map; number_says w 0Z;
   match number w with Number x -> number_says w x | _ -> ())
