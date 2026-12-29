(* What the words of the contract in build.sh for characters, lines and numbers of the machine mean, as words.ml does for the others. Nothing is opened. *)

(* {1 Characters, lines and words} *)

let (append_means @ total) (a : Text_spec.text) (b : Text_spec.text) : {u_ : unit | Text_spec.append a b ===
    (match a with [] -> b | c :: later -> c :: Text_spec.append later b)} = Text_spec.append_def a b
let (at_means @ total) (b : Text_spec.characters) (i : int) : {u_ : unit | Text_spec.at b i ===
    (match Vox_iarray.at b i with Some c -> Maps_spec.code_of c | None -> -1)} = Text_spec.at_def b i
let (line_end_means @ total) (b : Text_spec.characters) (i : int) : {u_ : unit | Text_spec.line_end b i ===
    (if 0 <= i && i < Iarray.length b && Text_spec.at b i <> 10 then Text_spec.line_end b (i + 1) else i)} = Text_spec.line_end_def b i
let (chars_means @ total) (b : Text_spec.characters) (i : int) (stop : int) : {u_ : unit | Text_spec.chars b i stop ===
    (if 0 <= i && i < stop then Text_spec.at b i :: Text_spec.chars b (i + 1) stop else [])} = Text_spec.chars_def b i stop
let (lines_from_means @ total) (b : Text_spec.characters) (i : int) : {u_ : unit | Text_spec.lines_from b i ===
    (if 0 <= i && i < Iarray.length b then begin let e : int = Text_spec.line_end b i in Text_spec.chars b i e :: (if i <= e && e < Iarray.length b then
    Text_spec.lines_from b (e + 1) else []) end else [])} = Text_spec.lines_from_def b i
let (blank_means @ total) (c : int) : {u_ : unit | Text_spec.blank c ===
    (c = 32 || c = 9 || c = 13)} = Text_spec.blank_def c
let (cut_means @ total) (t : Text_spec.text) : {u_ : unit | Text_spec.cut t ===
    (match t with [] -> [ [] ] | c :: later -> (match Text_spec.cut later with [] -> [] | w :: more -> if Text_spec.blank c then [] :: w :: more else (c :: w)
    :: more))} = Text_spec.cut_def t
let (is_digit_means @ total) (c : int) : {u_ : unit | Text_spec.is_digit c ===
    (48 <= c && c <= 57)} = Text_spec.is_digit_def c
let (digit_means @ total) (c : int) : {u_ : unit | Text_spec.digit c ===
    (Bigint.of_int (c - 48))} = Text_spec.digit_def c
let (digits_from_means @ total) (v : Bigint.t) (w : Text_spec.text) : {u_ : unit | Text_spec.digits_from v w ===
    (match w with [] -> Some v | c :: later -> if Text_spec.is_digit c then Text_spec.digits_from (Bigint.add (Bigint.mul 10Z v) (Text_spec.digit c)) later else
    None)} = Text_spec.digits_from_def v w
let (number_means @ total) (w : Text_spec.text) : {u_ : unit | Text_spec.number w ===
    (match w with | [] -> None | c :: later -> if c = 45 then (match later with [] -> None | _ -> (match Text_spec.digits_from 0Z later with Some v -> Some
    (Bigint.sub 0Z v) | None -> None)) else Text_spec.digits_from 0Z w)} = Text_spec.number_def w
let (numbers_of_means @ total) (l : Text_spec.text list) : {u_ : unit | Text_spec.numbers_of l ===
    (match l with | [] -> Some [] | w :: later -> (match w with | [] -> Text_spec.numbers_of later | _ -> (match Text_spec.number w, Text_spec.numbers_of later
    with Some v, Some l -> Some (v :: l) | _ -> None)))} = Text_spec.numbers_of_def l
let (last_digit_means @ total) (v : Bigint.t) : {u_ : unit | Text_spec.last_digit v ===
    (48 + (match Bigint.to_int_opt (Bigint.modulo v 10Z) with Some d -> d | None -> 0))} = Text_spec.last_digit_def v
let (digits_means @ total) (v : Bigint.t) (rest : Text_spec.text) : {u_ : unit | Text_spec.digits v rest ===
    (if Bigint.( < ) v 10Z then Text_spec.last_digit v :: rest else Text_spec.digits (Bigint.div v 10Z) (Text_spec.last_digit v :: rest))} =
    Text_spec.digits_def v rest
let (written_means @ total) (v : Bigint.t) (rest : Text_spec.text) : {u_ : unit | Text_spec.written v rest ===
    (if Bigint.( < ) v 0Z then 45 :: Text_spec.digits (Bigint.neg v) rest else Text_spec.digits v rest)} = Text_spec.written_def v rest
let (line_of_means @ total) (l : Bigint.t list) : {u_ : unit | Text_spec.line_of l ===
    (match l with [] -> [ 10 ] | v :: later -> (match later with [] -> Text_spec.written v [ 10 ] | _ -> Text_spec.written v (32 :: Text_spec.line_of
    later)))} = Text_spec.line_of_def l
let (answer_line_means @ total) (t : Text_spec.text) : {u_ : unit | Text_spec.answer_line t ===
    (Text_spec.line_of (Reading.reply (Text_spec.numbers_of (Text_spec.cut t))))} = Text_spec.answer_line_def t
let (answers_means @ total) (l : Text_spec.text list) : {u_ : unit | Text_spec.answers l ===
    (match l with [] -> [] | t :: later -> Text_spec.answer_line t :: Text_spec.answers later)} = Text_spec.answers_def l
let (output_means @ total) (b : Text_spec.characters) : {u_ : unit | Text_spec.output b ===
    (Text_spec.answers (Text_spec.lines_from b 0))} = Text_spec.output_def b
let (together_means @ total) (l : Text_spec.text list) : {u_ : unit | Text_spec.together l ===
    (match l with [] -> [] | t :: later -> Text_spec.append t (Text_spec.together later))} = Text_spec.together_def l
let (sort_of_means @ total) (c : int) : {u_ : unit | Text_laws.sort_of c ===
    (match c with | 32 | 9 | 13 -> Text_laws.Between | 10 -> Text_laws.Feed | 45 -> Text_laws.Minus | 48 -> Text_laws.Digit 0Z | 49 -> Text_laws.Digit 1Z | 50
    -> Text_laws.Digit 2Z | 51 -> Text_laws.Digit 3Z | 52 -> Text_laws.Digit 4Z | 53 -> Text_laws.Digit 5Z | 54 -> Text_laws.Digit 6Z | 55 ->
    Text_laws.Digit 7Z | 56 -> Text_laws.Digit 8Z | 57 -> Text_laws.Digit 9Z | _ -> Text_laws.Other)} = Text_laws.sort_of_def c
let (bytes_means @ total) (b : Text_spec.characters) (i : int) (stop : int) : {u_ : unit | Text_laws.bytes b i stop ===
    (if i < 0 || i >= stop then [] else (match Vox_iarray.at b i with Some c -> Maps_spec.code_of c | None -> -1) :: Text_laws.bytes b (i + 1) stop)} =
    Text_laws.bytes_def b i stop
let (glued_means @ total) (l : Text_spec.text list) : {u_ : unit | Text_laws.glued l ===
    (match l with [] -> [] | [ w ] -> w | w :: later -> Text_spec.append w (10 :: Text_laws.glued later))} = Text_laws.glued_def l
let (no_feed_means @ total) (w : Text_spec.text) : {u_ : unit | Text_laws.no_feed w ===
    (match w with [] -> true | c :: later -> c <> 10 && Text_laws.no_feed later)} = Text_laws.no_feed_def w
let (no_feeds_means @ total) (l : Text_spec.text list) : {u_ : unit | Text_laws.no_feeds l ===
    (match l with [] -> true | w :: later -> Text_laws.no_feed w && Text_laws.no_feeds later)} = Text_laws.no_feeds_def l
let (stop_of_means @ total) (b : Text_spec.characters) : {u_ : unit | Text_laws.stop_of b ===
    (let n : int = Iarray.length b in if 0 < n && Text_spec.at b (n - 1) = 10 then n - 1 else n)} = Text_laws.stop_of_def b
let (cut_into_means @ total) (b : Text_spec.characters) (l : Text_spec.text list) : {u_ : unit | Text_laws.cut_into b l ===
    (Text_laws.no_feeds l && Text_laws.glued l === Text_laws.bytes b 0 (Text_laws.stop_of b) && (match l with [] -> Iarray.length b = 0 | _ -> 0 < Iarray.length
    b))} = Text_laws.cut_into_def b l
let (solid_means @ total) (w : Text_spec.text) : {u_ : unit | Text_laws.solid w ===
    (match w with [] -> true | c :: later -> (match Text_laws.sort_of c with Text_laws.Between -> false | _ -> true) && Text_laws.solid later)} =
    Text_laws.solid_def w
let (after_means @ total) (t : Text_spec.text) (w : Text_spec.text) : {u_ : unit | Text_laws.after t w ===
    (match w with [] -> Some t | c :: more -> (match t with [] -> None | d :: later -> if c = d then Text_laws.after later more else None))} =
    Text_laws.after_def t w
let (is_cut_means @ total) (t : Text_spec.text) (l : Text_spec.text list) : {u_ : unit | Text_laws.is_cut t l ===
    (match l with | [] -> false | w :: more -> Text_laws.solid w && (match Text_laws.after t w with | None -> false | Some [] -> (match more with [] -> true | _
    -> false) | Some (c :: later) -> (match Text_laws.sort_of c with Text_laws.Between -> true | _ -> false) && Text_laws.is_cut later more))} =
    Text_laws.is_cut_def t l
let (places_means @ total) (w : Text_spec.text) : {u_ : unit | Text_laws.places w ===
    (match w with [] -> 1Z | _ :: later -> Bigint.mul (Text_laws.places later) 10Z)} = Text_laws.places_def w
let (value_means @ total) (w : Text_spec.text) : {u_ : unit | Text_laws.value w ===
    (match w with | [] -> Some 0Z | c :: later -> (match Text_laws.sort_of c, Text_laws.value later with Text_laws.Digit d, Some v -> Some (Bigint.add v
    (Bigint.mul (Text_laws.places later) d)) | _ -> None))} = Text_laws.value_def w
let (stands_for_means @ total) (w : Text_spec.text) : {u_ : unit | Text_laws.stands_for w ===
    (match w with | [] -> None | [ _ ] -> Text_laws.value w | c :: later -> (match Text_laws.sort_of c, Text_laws.value later with Text_laws.Minus, Some v ->
    Some (Bigint.neg v) | _ -> Text_laws.value w))} = Text_laws.stands_for_def w
let (some_bad_means @ total) (l : Text_spec.text list) : {u_ : unit | Text_laws.some_bad l ===
    (match l with [] -> false | w :: later -> (match w with [] -> false | _ -> (match Text_laws.stands_for w with None -> true | Some _ -> false)) ||
    Text_laws.some_bad later)} = Text_laws.some_bad_def l
let (values_means @ total) (l : Text_spec.text list) : {u_ : unit | Text_laws.values l ===
    (match l with [] -> [] | w :: later -> (match Text_laws.stands_for w with Some v -> v :: Text_laws.values later | None -> Text_laws.values later))} =
    Text_laws.values_def l
let (spoken_means @ total) (l : Bigint.t list) : {u_ : unit | Text_laws.spoken l ===
    (match l with [] -> [] | v :: later -> (match later with [] -> Text_spec.written v [] | _ -> Text_spec.written v (32 :: Text_laws.spoken later)))} =
    Text_laws.spoken_def l
let (neat_means @ total) (place : int) (t : Text_spec.text) : {u_ : unit | Text_laws.neat place t ===
    (match t with | [ 10 ] -> 2 <= place | 32 :: rest -> 2 <= place && Text_laws.neat 0 rest | 45 :: rest -> place = 0 && Text_laws.neat 1 rest | 48 :: rest ->
    place <> 1 && place <> 3 && Text_laws.neat (if place = 0 then 3 else 2) rest | (49 | 50 | 51 | 52 | 53 | 54 | 55 | 56 | 57) :: rest -> place <> 3 &&
    Text_laws.neat 2 rest | _ -> false)} = Text_laws.neat_def place t
let (bare_means @ total) (t : Text_spec.text) : {u_ : unit | Text_laws.bare t ===
    (match t with [] -> [] | c :: later -> (match later with [] -> [] | _ -> c :: Text_laws.bare later))} = Text_laws.bare_def t
let (one_line_means @ total) (t : Text_spec.text) : {u_ : unit | Text_laws.one_line t ===
    (match t with [] -> false | c :: later -> (match later with [] -> c = 10 | _ -> c <> 10 && Text_laws.one_line later))} = Text_laws.one_line_def t
let (is_line_of_means @ total) (l : Bigint.t list) (out : Text_spec.text) : {u_ : unit | Text_laws.is_line_of l out ===
    (Text_laws.neat 0 out && Text_laws.one_line out && not (Text_laws.some_bad (Text_spec.cut (Text_laws.bare out))) && Text_laws.values (Text_spec.cut
    (Text_laws.bare out)) === l)} = Text_laws.is_line_of_def l out
let (is_place_means @ total) (b : Text_spec.characters) (p : Program.standing) : {u_ : unit | Program.is_place b p ===
    (0 <= p.from && p.from <= Iarray.length b)} = ()
let (to_come_means @ total) (b : Text_spec.characters) (p : Program.standing) : {u_ : unit | Program.to_come b p ===
    (let later = Text_spec.together (Text_spec.answers (Text_spec.lines_from b p.from)) in match p.todo with [] -> later | l -> Text_spec.append
    (Text_spec.line_of l) later)} = Program.to_come_def b p
