(* The whole program: from the characters of the input to those of the output, one line after the other. *)
open Question_spec
open Text_spec
module View = Vox_string_view

let rec (end_of @ total) (s : string) (i : {i : int | 0 <= i && i <= Iarray.length (View.contents s)}) : {e : int | e = line_end (View.contents s) i && i <= e && e <= Iarray.length (View.contents s)} =
  ghost_ (line_end_def (View.contents s) i; at_def (View.contents s) i);
  if i < View.length s && Maps_spec.code_of (View.get s i) <> 10 then end_of s (i + 1) else i
[@@decreases let i : int = i in View.length s - i]

(* [answer_line] once the numbers are read. *)
let (written_line @ total) (r : said) : {t : text | t === line_said r} = ghost_ (line_said_def r); match r with Numbers l -> line_of l | Words w -> 48 :: 32 :: append w [ 10 ]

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
    let t = written_line (reply l) in
    ghost_ (answer_line_def (chars b i e); line_end_def b i; lines_from_def b (e + 1); lines_from_def b (Iarray.length b));
    if e < View.length s then Line (t, { from = e + 1 }) else Line (t, { from = e })
  end else Done
