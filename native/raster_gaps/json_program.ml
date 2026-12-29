(* The whole program: from the characters of the input to those of the output, one line after the other. It gives what json_spec.ml says. The tokens of a line
   are laid on a pile, so a long line needs no stack for them. *)
open Token_spec
module View = Vox_string_view

(* {1 The tokens of a line} *)

let (ended_on @ total) (m : mode) (pile : token list) (l : token list @ ghost) : {o : token list | Json_spec.onto o l === Json_spec.onto pile (ended m l)} =
  ghost_ (ended_def m l);
  match m with
  | Between -> pile
  | Zero -> let k = Number 0Z in ghost_ (Json_spec.onto_def (k :: pile) l); k :: pile
  | Digits (minus, v) -> let k = Number (if minus then Bigint.sub 0Z v else v) in ghost_ (Json_spec.onto_def (k :: pile) l); k :: pile
  | Unquoted w -> let k = (match w with [ 108; 108; 117; 110 ] -> Null | _ -> Bad) in ghost_ (Json_spec.onto_def (k :: pile) l); k :: pile
  | Minus | Inside _ -> ghost_ (Json_spec.onto_def (Bad :: pile) l); Bad :: pile
let rec (read @ total) (s : string) (i : {i : int | 0 <= i}) (e : {e : int | i <= e && e <= Iarray.length (View.contents s)}) (m : mode) (pile : token list) :
    {o : token list | o === Json_spec.onto pile (tokens_from m (Text_spec.chars (View.contents s) i e))} =
  let b = ghost_ (View.contents s) in
  ghost_ (Text_spec.chars_def b i e; tokens_from_def m (Text_spec.chars b i e); Text_spec.at_def b i);
  if i = e then (let p = ended_on m pile (ghost_ []) in Json_spec.onto p [])
  else begin
    let c = Maps_spec.code_of (View.get s i) in let later = ghost_ (tokens_from Between (Text_spec.chars b (i + 1) e)) in
    match goes_on m c with
    | Some n -> read s (i + 1) e n pile
    | None ->
      (match m with
        | Inside w -> let k = name_in (turned w []) in ghost_ (Json_spec.onto_def (k :: pile) later); read s (i + 1) e Between (k :: pile)
        | _ ->
          (match begins c with
            | Some n -> let p = ended_on m pile (ghost_ (tokens_from n (Text_spec.chars b (i + 1) e))) in read s (i + 1) e n p
            | None -> let k = sign_in c in let p = ended_on m pile (ghost_ (k :: later)) in ghost_ (Json_spec.onto_def (k :: p) later); read s (i + 1) e Between (k :: p)))
  end
[@@decreases let i : int = i in let e : int = e in e - i]

(* {1 The lines} *)

let rec (end_of @ total) (s : string) (i : {i : int | 0 <= i && i <= Iarray.length (View.contents s)}) : {e : int | e = Text_spec.line_end (View.contents s) i && i <= e && e <= Iarray.length (View.contents s)} =
  ghost_ (Text_spec.line_end_def (View.contents s) i; Text_spec.at_def (View.contents s) i);
  if i < View.length s && Maps_spec.code_of (View.get s i) <> 10 then end_of s (i + 1) else i
[@@decreases let i : int = i in View.length s - i]

(* A place is used up by asking for its line, and the answer comes with the next place. *)
type place = { from : int }
type step = Done | Line of text @@ aliased * place

let[@def transparent] is_place (b : Text_spec.characters) (i : int) = 0 <= i && i <= Iarray.length b

(* The place in front of the first line. *)
let (first @ total) (s : string) : {p : place | is_place (View.contents s) p.from && p.from = 0} @ unique = { from = 0 }

(* What was to come is the line that is given out and then what is to come after it, and nothing is lost at the end. *)
let (next @ total) (s : string) (p : {p : place | is_place (View.contents s) p.from} @ unique) :
    {r : step | let b = View.contents s in match r with
      | Done -> Json_spec.line_answers (Text_spec.lines_from b p.from) === []
      | Line (t, later) -> Json_spec.line_answers (Text_spec.lines_from b p.from) === t :: Json_spec.line_answers (Text_spec.lines_from b later.from) && is_place b later.from && p.from < later.from} @ unique =
  let b = ghost_ (View.contents s) in
  let i = p.from in
  ghost_ (Text_spec.lines_from_def b i; Json_spec.line_answers_def (Text_spec.lines_from b i); Json_spec.line_answers_def []);
  if i < View.length s then begin
    let e = end_of s i in
    let k = read s i e Between [] in
    ghost_ (let t = Text_spec.chars b i e in Json_spec.onto_def [] (tokens_from Between t); Json_spec.line_answer_def t; Json_spec.words_in_def t; tokens_def t; Text_spec.line_end_def b i; Text_spec.lines_from_def b (e + 1); Text_spec.lines_from_def b (Iarray.length b));
    let l = Json_spec.words_said k in
    let t = Json_spec.answer_text l (Question_spec.reply l) in
    if e < View.length s then Line (t, { from = e + 1 }) else Line (t, { from = e })
  end else Done
