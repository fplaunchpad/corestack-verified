(* The whole way of a line, from its characters to those of the answer, said a second time: which characters
   are a line of numbers, how the numbers of the answer stand in it, and what the answer is for each kind of
   line. The words are those of [plain.ml], [plain_three.ml] and the second half of [merge.ml]. *)
open Years_spec
open Words

(* {1 Lines of numbers} *)

(* [text] can follow the character [before] in a line of numbers. A blank is a space, a tab or the end of a
   line, a minus stands after a blank and before a digit, and there is nothing else but digits. *)
let[@def] rec clean (before : int) (text : Digits.text) =
  match text with
  | [] -> before <> 45
  | c :: rest ->
    (match c with
     | 9 | 10 | 13 | 32 -> before <> 45
     | 45 -> (match before with 9 | 10 | 13 | 32 -> true | _ -> false)
     | 48 | 49 | 50 | 51 | 52 | 53 | 54 | 55 | 56 | 57 -> true
     | _ -> false)
    && clean c rest

(* How many numbers begin in [text]: characters after a blank that are none. *)
let[@def] rec begun (before : int) (text : Digits.text) : int list =
  match text with
  | [] -> []
  | c :: rest ->
    let gap (v : int) = match v with 9 | 10 | 13 | 32 -> true | _ -> false in
    if gap before && not (gap c) then c :: begun c rest else begun c rest

let[@def] rec as_many (a : int list) (b : int list) = match a, b with [], [] -> true | _ :: a, _ :: b -> as_many a b | _ -> false

let[@def] stands (before : int) (at : Digits.at) =
  match at with
  | Digits.Between -> (match before with 9 | 10 | 13 | 32 -> true | _ -> false)
  | Digits.Minus -> before = 45
  | Digits.Digits _ -> 48 <= before && before <= 57

(* The numbers of a text that begin in it, and the one that is open where the text is cut. *)
let[@def] with_open (at : Digits.at) (l : int list) : int list = match at with Digits.Between -> l | _ -> 0 :: l

(* The first number only counts, whatever it is. *)
let (same_count @ total) (c : int) (more : int list) (w : int list option) :
    {u : unit | match w with None -> true | Some w -> as_many w (0 :: more) = as_many w (c :: more)} =
  match w with None -> () | Some w -> as_many_def w (0 :: more); as_many_def w (c :: more)

(* A text gives numbers when it is a line of numbers and only then, one for each that begins. *)
let rec (clean_is @ total) (before : int) (at : {at : Digits.at | stands before at}) (text : Digits.text) :
    {u : unit | match all_numbers (Digits.numbers at text) with None -> not (clean before text) | Some w -> clean before text && as_many w (with_open at (begun before text))} =
  stands_def before at; clean_def before text; begun_def before text; Digits.numbers_def at text; all_numbers_def Digits.Wrong; all_numbers_def Digits.End;
  as_many_def [] [];
  match text with
  | [] ->
    with_open_def at [];
    (match at with Digits.Digits (negative, size) -> let v = Digits.Size.nearest negative size in all_numbers_def (Digits.Number (v, Digits.End)); as_many_def [v] [0] | _ -> ())
  | c :: rest ->
    Digits.blank_def c; Digits.is_digit_def c; Digits.is_minus_def c;
    let more = begun c rest in
    let go (next : {n : Digits.at | stands c n}) : {u : unit | match all_numbers (Digits.numbers next rest) with None -> not (clean c rest) | Some w -> clean c rest && as_many w (with_open next (begun c rest))} = clean_is c next rest in
    with_open_def at (begun before text); with_open_def at more; with_open_def Digits.Between more; with_open_def Digits.Minus more;
    if Digits.blank c then begin
      stands_def c Digits.Between;
      match at with
      | Digits.Between -> go Digits.Between
      | Digits.Minus -> ()
      | Digits.Digits (negative, size) ->
        go Digits.Between; let v = Digits.Size.nearest negative size in let later = Digits.numbers Digits.Between rest in
        all_numbers_def (Digits.Number (v, later));
        (match all_numbers later with None -> () | Some w -> as_many_def (v :: w) (0 :: more))
    end
    else if Digits.is_digit c then begin
      let next = (match at with
        | Digits.Between -> Digits.Digits (false, Digits.Size.longer 0Z c)
        | Digits.Minus -> Digits.Digits (true, Digits.Size.longer 0Z c)
        | Digits.Digits (negative, size) -> Digits.Digits (negative, Digits.Size.longer size c)) in
      stands_def c next; go next; with_open_def next more; same_count c more (all_numbers (Digits.numbers at text))
    end
    else if Digits.is_minus c then
      (match at with Digits.Between -> stands_def c Digits.Minus; go Digits.Minus; same_count c more (all_numbers (Digits.numbers at text)) | _ -> ())
    else ()

(* {1 How the answer stands in its line} *)

(* What stands before the next character: 0 a blank or nothing, 1 a minus, 2 a digit, 3 a digit 0 that begins
   its number. One space stands between two numbers, none before the first and after the last, a minus only in
   front of a digit from 1 to 9, and a number of two digits or more does not begin with 0. *)
let[@def] rec neat (place : int) (text : Digits.text) =
  match text with
  | [] -> 2 <= place
  | 32 :: rest -> 2 <= place && neat 0 rest
  | 45 :: rest -> place = 0 && neat 1 rest
  | 48 :: rest -> place <> 1 && place <> 3 && neat (if place = 0 then 3 else 2) rest
  | (49 | 50 | 51 | 52 | 53 | 54 | 55 | 56 | 57) :: rest -> place <> 3 && neat 2 rest
  | _ -> false

let rec (neat_digits @ total) (place : {p : int | 0 <= p && p <= 1}) (v : {v : Bigint.t | Bigint.( <= ) (if place = 1 then 1Z else 0Z) v}) (rest : Digits.text) :
    {u : unit | neat place (Digits.digits v rest) = neat (if Bigint.equal v 0Z then 3 else 2) rest} =
  Digits.digits_def v rest;
  let last = Bigint.modulo v 10Z in
  let c = 48 + (match Bigint.to_int_opt last with Some d -> d | None -> 0) in
  neat_def place (c :: rest); neat_def 2 (c :: rest);
  if Bigint.( < ) v 10Z then () else neat_digits place (Bigint.div v 10Z) (c :: rest)
[@@decreases if Bigint.( < ) v 0Z then 0Z else v]

let (neat_number @ total) (v : int) (rest : Digits.text) : {u : unit | neat 0 (Digits.written (Bigint.of_int v) rest) = neat (if v = 0 then 3 else 2) rest} =
  let b = Bigint.of_int v in
  Digits.written_def b rest;
  if v < 0 then begin let l = Digits.digits (Bigint.neg b) rest in neat_def 0 (45 :: l); neat_digits 1 (Bigint.neg b) rest end else neat_digits 0 b rest

let rec (neat_numbers @ total) (l : int list) : {u : unit | match l with [] -> joined l === [] | _ -> neat 0 (joined l)} =
  joined_def l;
  match l with
  | [] -> ()
  | v :: later ->
    neat_def 2 []; neat_def 3 []; neat_number v []; neat_number v (32 :: joined later); neat_def 2 (32 :: joined later); neat_def 3 (32 :: joined later); neat_numbers later

(* {1 The answer to each kind of line} *)

(* What is wrong with a case that is refused. *)
type because = Value | Three of Plain_three.reason | Four of Plain.reason

let[@def] is_because (c : case) (w : because) =
  match c, w with
  | Merge (m, crop), Value -> not (Merge.value_good m crop)
  | Extended (year, a, b, crop), Value -> not (Merge.value_good (if year <= 2016 then a else b) crop)
  | Old (last, crop), Value -> not (Merge.three_fine last crop)
  | Version_3 (g, h), Three why -> Plain_three.is_wrong g h why
  | Version_4 (r, h), Four why -> Plain.is_reason r h why
  | _ -> false

(* The numbers of the answer. For version 4 there are n classes and then n statuses, here for year [t]. *)
let (right @ total) (c : case) (l : {l : int list | answer_to c === Numbers l}) (t : int) :
    {u : unit | match c, l with
      | Merge (m, crop), [v] -> Merge.merge_says m crop v
      | Extended (year, a, b, crop), [v] -> Merge.merge_says (if year <= 2016 then a else b) crop v
      | Old (last, crop), [v] -> Merge.three_say (Values.item last 0) (Values.item last 1) (Values.item last 2) crop v
      | Version_3 (g, h), _ -> l === Plain_three.version_3_says g h.y h.crop (size h.y) && Plain.has_length l (size h.y)
      | Version_4 (r, h), _ ->
        (match Corrected.answer r h with
         | Some o -> let n = size h.y in Plain.says r h o n t && Plain.has_length l (n + n)
             && (t < 1 || n < t || (Plain.nth l (t - 1) = Plain.nth o.classes (t - 1) && Plain.nth l (n + t - 1) = Plain.nth o.status (t - 1)))
         | None -> false)
      | _ -> false} =
  answer_to_def c;
  match c with
  | Merge (m, crop) -> let o = Merge_spec.merge m crop in one_number_def o; Merge.merge_told m crop o
  | Extended (year, a, b, crop) -> let o = Merge_spec.extended year a b crop in one_number_def o; Merge.extended_told year a b crop o
  | Old (last, crop) -> let o = Merge_spec.old_variant last crop in one_number_def o; Merge.old_told last crop o
  | Version_3 (g, h) -> Told_three.says g h l
  | Version_4 (r, h) -> Places.version_4_says r h t l

(* A refused case has something wrong, *)
let (why @ total) (c : {c : case | answer_to c === Refused}) : {w : because | is_because c w} =
  answer_to_def c; is_because_def c Value;
  match c with
  | Merge (m, crop) -> let o = Merge_spec.merge m crop in one_number_def o; Merge.merge_told m crop o; Value
  | Extended (year, a, b, crop) -> let o = Merge_spec.extended year a b crop in one_number_def o; Merge.extended_told year a b crop o; Value
  | Old (last, crop) -> let o = Merge_spec.old_variant last crop in one_number_def o; Merge.old_told last crop o; Value
  | Version_3 (g, h) -> let w = Told_three.why g h in is_because_def c (Three w); Three w
  | Version_4 (r, h) -> let w = Told.why r h in is_because_def c (Four w); Four w

(* and a case that is not refused has nothing wrong. *)
let (nothing_wrong @ total) (c : case) (l : {l : int list | answer_to c === Numbers l}) (w : because) : {u : unit | not (is_because c w)} =
  answer_to_def c; is_because_def c w;
  match c with
  | Merge (m, crop) -> let o = Merge_spec.merge m crop in one_number_def o; Merge.merge_told m crop o
  | Extended (year, a, b, crop) -> let o = Merge_spec.extended year a b crop in one_number_def o; Merge.extended_told year a b crop o
  | Old (last, crop) -> let o = Merge_spec.old_variant last crop in one_number_def o; Merge.old_told last crop o
  | Version_3 (g, h) -> (match w with Three why -> Told_three.no_reason g h l why | _ -> ())
  | Version_4 (r, h) -> (match w, Corrected.answer r h with Four why, Some o -> Told.no_reason r h o why | _ -> ())

(* Every answer has a number. *)
let (not_empty @ total) (c : case) (l : {l : int list | answer_to c === Numbers l}) : {u : unit | match l with [] -> false | _ -> true} =
  right c l 1; answer_to_def c;
  match c with
  | Version_3 (g, h) -> Told_three.says g h l; Plain.has_length_def l (size h.y)
  | Version_4 (r, h) -> Corrected.answer_def r h; Corrected.history_good_def h; Plain.has_length_def l (size h.y + size h.y)
  | _ -> ()

(* A case that is read has an answer or is refused. *)
let (settled @ total) (c : case) : {u : unit | not (answer_to c === Unread)} =
  answer_to_def c;
  match c with
  | Merge (m, crop) -> one_number_def (Merge_spec.merge m crop)
  | Extended (year, a, b, crop) -> one_number_def (Merge_spec.extended year a b crop)
  | Old (last, crop) -> one_number_def (Merge_spec.old_variant last crop)
  | _ -> ()

(* {1 The whole way} *)

(* [out] is what [Program.line] returns for [text]. Its numbers stand in it as [neat] says, [right] says which
   they are, and [why] and [nothing_wrong] when it is refused. [k] is any place in a list of the line. *)
let (says @ total) (text : Digits.text) (out : {o : Digits.text | o === Words.line text}) (k : int) :
    {u : unit | match all_numbers (Digits.numbers Digits.Between text) with
      | None -> not (clean 32 text) && out === [117; 110; 114; 101; 97; 100]
      | Some w -> clean 32 text && as_many w (begun 32 text)
          && (match read w with
              | None -> out === [117; 110; 114; 101; 97; 100]
              | Some c -> Words_laws.words_of c === w && (not (Places.short_case c) || Places.places w c k)
                  && (match answer_to c with
                      | Refused -> out === [114; 101; 102; 117; 115; 101; 100]
                      | Numbers l -> all_numbers (Digits.numbers Digits.Between out) === Some l && neat 0 out
                      | Unread -> false))} =
  line_def text; stands_def 32 Digits.Between; clean_is 32 Digits.Between text;
  let w = all_numbers (Digits.numbers Digits.Between text) in
  said_def w; as_text_def (said w); with_open_def Digits.Between (begun 32 text);
  match w with
  | None -> ()
  | Some w ->
    match read w with
    | None -> ()
    | Some c ->
      Words_laws.read_is w;
      (if Places.short_case c then Places.read_places w c k else ());
      settled c;
      match answer_to c with
      | Numbers l -> as_text_def (Numbers l); Words_laws.numbers_back l; neat_numbers l; not_empty c l
      | s -> as_text_def s

(* A line is unread only when no case is written like it. *)
let (no_case @ total) (w : {w : int list | read w === None}) (c : {c : case | Words_laws.in_format c}) : {u : unit | not (Words_laws.words_of c === w)} =
  Words_laws.read_back c
