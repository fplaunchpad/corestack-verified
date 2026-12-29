(* From the characters of a line to its tokens. Definition. A text is a list of characters, each as its number, as in native/watershed_texts. *)

type text = Text_spec.text

(* {1 Tokens}  The texts in double quotes that have a meaning here: those of a question, and then those of an answer. [Refusal] has the number of the reason.
   [Bad] is anything that is no token of these. *)

type name = Question | Gaps | Cells | Low | Reach | Size | Tie | Mean | Column | Row | Scale_a | Scale_b | Values | Marks | Refused | Refusal of Bigint.t
type token = Brace | Brace_end | Bracket | Bracket_end | Comma | Colon | Null | Number of Bigint.t | Name of name | Bad

(* What a text between double quotes means. The characters are those of "question" and so on. *)
let[@def] name_in (w : text) : token =
  match w with
  | [ 113; 117; 101; 115; 116; 105; 111; 110 ] -> Name Question
  | [ 103; 97; 112; 115 ] -> Name Gaps
  | [ 99; 101; 108; 108; 115 ] -> Name Cells
  | [ 108; 111; 119 ] -> Name Low
  | [ 114; 101; 97; 99; 104 ] -> Name Reach
  | [ 115; 105; 122; 101 ] -> Name Size
  | [ 116; 105; 101 ] -> Name Tie
  | [ 109; 101; 97; 110 ] -> Name Mean
  | [ 99; 111; 108; 117; 109; 110 ] -> Name Column
  | [ 114; 111; 119 ] -> Name Row
  | [ 97 ] -> Name Scale_a
  | [ 98 ] -> Name Scale_b
  | [ 118; 97; 108; 117; 101; 115 ] -> Name Values
  | [ 109; 97; 114; 107; 115 ] -> Name Marks
  | [ 114; 101; 102; 117; 115; 101; 100 ] -> Name Refused
  | [ 83; 105; 122; 101 ] -> Name (Refusal 11Z)
  | [ 82; 101; 97; 99; 104 ] -> Name (Refusal 12Z)
  | [ 76; 111; 119 ] -> Name (Refusal 13Z)
  | [ 86; 97; 108; 117; 101 ] -> Name (Refusal 14Z)
  | [ 83; 99; 97; 108; 101 ] -> Name (Refusal 15Z)
  | _ -> Bad

(* Where the reader is: between two tokens, behind a minus, behind a first digit 0, in a number that began with another digit, in a text, or in a word
   without quotes. The last two have their characters so far, the latest in front. *)
type mode = Between | Minus | Zero | Digits of bool * Bigint.t | Inside of text | Unquoted of text
let[@def] rec turned (front : text) (w : text) : text = match front with [] -> w | c :: r -> turned r (c :: w)
let[@def] is_blank (c : int) : bool = c = 32 || c = 9 || c = 10 || c = 13
let[@def] is_letter (c : int) : bool = 97 <= c && c <= 122
(* The token that ends here, if there is one, in front of [l]. *)
let[@def] ended (m : mode) (l : token list) : token list =
  match m with
  | Between -> l
  | Zero -> Number 0Z :: l
  | Digits (minus, v) -> Number (if minus then Bigint.sub 0Z v else v) :: l
  | Unquoted w -> (match w with [ 108; 108; 117; 110 ] -> Null | _ -> Bad) :: l
  | Minus | Inside _ -> Bad :: l
(* A character that is a token by itself, or none. *)
let[@def] sign_in (c : int) : token =
  if c = 123 then Brace else if c = 125 then Brace_end else if c = 91 then Bracket else if c = 93 then Bracket_end else if c = 44 then Comma else if c = 58 then Colon else Bad
(* Where the reader is behind the character [c], which belongs to a token that has begun. None when [c] begins something new. *)
let[@def] goes_on (m : mode) (c : int) : mode option =
  match m with
  | Minus -> if c = 48 then Some Zero else if Text_spec.is_digit c then Some (Digits (true, Text_spec.digit c)) else None
  | Digits (minus, v) -> if Text_spec.is_digit c then Some (Digits (minus, Bigint.add (Bigint.mul 10Z v) (Text_spec.digit c))) else None
  | Unquoted w -> if is_letter c then Some (Unquoted (c :: w)) else None
  | Inside w -> if c = 34 then None else Some (Inside (c :: w))
  | Between | Zero -> None
(* Where it is behind a character that begins something. None for a token of one character. *)
let[@def] begins (c : int) : mode option =
  if is_blank c then Some Between else if c = 45 then Some Minus else if c = 48 then Some Zero else if Text_spec.is_digit c then Some (Digits (false, Text_spec.digit c)) else if c = 34 then Some (Inside [])
  else if is_letter c then Some (Unquoted [ c ]) else None
let[@def] rec tokens_from (m : mode) (t : text) : token list =
  match t with
  | [] -> ended m []
  | c :: later ->
    (match goes_on m c with
      | Some m -> tokens_from m later
      | None ->
        (match m with
          | Inside w -> name_in (turned w []) :: tokens_from Between later
          | _ -> ended m (match begins c with Some n -> tokens_from n later | None -> sign_in c :: tokens_from Between later)))
let[@def] tokens (t : text) : token list = tokens_from Between t
