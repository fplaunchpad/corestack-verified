(* Which number each word of a line is, said a second time: its digits by ten, one after another, with a minus
   in front or not, also with zeros in front and beyond 63 bits. *)
open Words

let[@def] is_gap (c : int) = match c with 9 | 10 | 13 | 32 -> true | _ -> false

(* [size] and then the digits with which [text] begins. *)
let[@def] rec amount (size : Bigint.t) (text : Digits.text) : Bigint.t =
  match text with
  | (48 | 49 | 50 | 51 | 52 | 53 | 54 | 55 | 56 | 57) as c :: rest -> amount (Bigint.add (Bigint.mul 10Z size) (Bigint.of_int (c - 48))) rest
  | _ -> size

(* The number itself, or the nearest one of 63 bits. *)
let[@def] within (v : Bigint.t) : int =
  match Bigint.to_int_opt v with Some i -> i | None -> if Bigint.( < ) v 0Z then -4_611_686_018_427_387_904 else 4_611_686_018_427_387_903

let[@def] worth (text : Digits.text) = match text with 45 :: rest -> within (Bigint.neg (amount 0Z rest)) | _ -> within (amount 0Z text)

(* One number for each word that begins in [text], after the character [before]. *)
let[@def] rec worths (before : int) (text : Digits.text) : int list =
  match text with [] -> [] | c :: rest -> if is_gap before && not (is_gap c) then worth text :: worths c rest else worths c rest

(* The number that is open where the text is cut, and then the others. *)
let[@def] with_rest (at : Digits.at) (text : Digits.text) (l : int list) : int list =
  match at with
  | Digits.Between -> l
  | Digits.Minus -> within (Bigint.neg (amount 0Z text)) :: l
  | Digits.Digits (negative, size) -> within (if negative then Bigint.neg (amount size text) else amount size text) :: l

let (near @ total) (negative : bool) (size : Bigint.t) : {u : unit | Digits.Size.nearest negative size = within (if negative then Bigint.neg size else size)} =
  Digits.Size.nearest_def negative size; within_def (if negative then Bigint.neg size else size)

let rec (told @ total) (before : int) (at : {at : Digits.at | Line_laws.stands before at}) (text : Digits.text) :
    {u : unit | match all_numbers (Digits.numbers at text) with None -> true | Some w -> w === with_rest at text (worths before text)} =
  Line_laws.stands_def before at; Digits.numbers_def at text; all_numbers_def Digits.Wrong; all_numbers_def Digits.End;
  worths_def before text; with_rest_def at text (worths before text); is_gap_def before;
  match text with
  | [] ->
    (match at with Digits.Digits (negative, size) -> near negative size; amount_def size []; all_numbers_def (Digits.Number (Digits.Size.nearest negative size, Digits.End)) | _ -> ())
  | c :: rest ->
    Digits.blank_def c; Digits.is_digit_def c; Digits.is_minus_def c; is_gap_def c; worth_def text; amount_def 0Z text;
    let more = worths c rest in
    let go (next : {n : Digits.at | Line_laws.stands c n}) : {u : unit | match all_numbers (Digits.numbers next rest) with None -> true | Some w -> w === with_rest next rest more} =
      told c next rest; with_rest_def next rest more in
    if Digits.blank c then begin
      Line_laws.stands_def c Digits.Between; go Digits.Between; with_rest_def Digits.Between rest more;
      match at with
      | Digits.Digits (negative, size) -> near negative size; amount_def size text; all_numbers_def (Digits.Number (Digits.Size.nearest negative size, Digits.numbers Digits.Between rest))
      | _ -> ()
    end
    else if Digits.is_digit c then begin
      let next = (match at with
        | Digits.Between -> Digits.Size.longer_def 0Z c; Digits.Digits (false, Digits.Size.longer 0Z c)
        | Digits.Minus -> Digits.Size.longer_def 0Z c; Digits.Digits (true, Digits.Size.longer 0Z c)
        | Digits.Digits (negative, size) -> Digits.Size.longer_def size c; amount_def size text; Digits.Digits (negative, Digits.Size.longer size c)) in
      Line_laws.stands_def c next; go next; with_rest_def next rest more
    end
    else if Digits.is_minus c then
      (match at with Digits.Between -> Line_laws.stands_def c Digits.Minus; go Digits.Minus; with_rest_def Digits.Minus rest more | _ -> ())
    else ()

(* For a whole line: these are its numbers. *)
let (numbers_told @ total) (text : Digits.text) (w : {w : int list | all_numbers (Digits.numbers Digits.Between text) === Some w}) : {u : unit | w === worths 32 text} =
  Line_laws.stands_def 32 Digits.Between; told 32 Digits.Between text; with_rest_def Digits.Between text (worths 32 text)
