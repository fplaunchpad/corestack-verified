(* The whole program: from the characters of the input to those of the output, one line after the other. *)
open Question_spec
open Text_spec
module View = Vox_string_view

let rec (end_of @ total) (s : string) (i : {i : int | 0 <= i && i <= Iarray.length (View.contents s)}) : {e : int | e = line_end (View.contents s) i && i <= e && e <= Iarray.length (View.contents s)} =
  ghost_ (line_end_def (View.contents s) i; at_def (View.contents s) i);
  if i < View.length s && Maps_spec.code_of (View.get s i) <> 10 then end_of s (i + 1) else i
[@@decreases let i : int = i in View.length s - i]

(* [written] in numbers of the machine where they are large enough. *)
let rec (few_digits @ total) (v : {v : int | 0 <= v}) (rest : text) : {t : text | t === digits (Bigint.of_int v) rest} =
  ghost_ (digits_def (Bigint.of_int v) rest; last_digit_def (Bigint.of_int v));
  let c = 48 + Int.Refined.rem v 10 in
  if v < 10 then c :: rest else few_digits (Int.Refined.div v 10) (c :: rest)
[@@decreases let v : int = v in v]
let (write @ total) (v : Bigint.t) (rest : text) : {t : text | t === written v rest} =
  ghost_ (written_def v rest);
  match Bigint.to_int_opt v with
  | Some n when 0 <= n -> few_digits n rest
  | Some n when -4_611_686_018_427_387_904 < n -> 45 :: few_digits (-n) rest
  | _ -> written v rest
let rec (write_line @ total) (l : Bigint.t list) : {t : text | t === line_of l} =
  ghost_ (line_of_def l);
  match l with [] -> [ 10 ] | v :: later -> (match later with [] -> write v [ 10 ] | _ -> let more = write_line later in write v (32 :: more))

(* A place is used up by asking for its line, and the answer comes with the next place. *)
type place = { from : int }
type step = Done | Line of text @@ aliased * place

let[@def transparent] is_place (b : characters) (i : int) = 0 <= i && i <= Iarray.length b

(* The place in front of the first line. *)
let (first @ total) (s : string) : {p : place | is_place (View.contents s) p.from && p.from = 0} @ unique = { from = 0 }

(* What was to come is the line that is given out and then what is to come after it, and nothing is lost at the end. *)
let (next @ total) (s : string) (p : {p : place | is_place (View.contents s) p.from} @ unique) :
    {r : step | match r with
      | Done -> answers (lines_from (View.contents s) p.from) === []
      | Line (t, later) -> answers (lines_from (View.contents s) p.from) === t :: answers (lines_from (View.contents s) later.from) && is_place (View.contents s) later.from && p.from < later.from} @ unique =
  let b = ghost_ (View.contents s) in
  let i = p.from in
  ghost_ (lines_from_def b i; answers_def (lines_from b i));
  if i < View.length s then begin
    let e = end_of s i in
    let l = Scan.line_numbers s i e in
    let t = write_line (Answer.reply_of l) in
    ghost_ (answer_line_def (chars b i e); line_end_def b i; lines_from_def b (e + 1); lines_from_def b (Iarray.length b));
    if e < View.length s then Line (t, { from = e + 1 }) else Line (t, { from = e })
  end else Done
