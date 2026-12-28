(* The whole program: from the characters of the input to those of the output, one line after the other. *)
open Text_spec
module View = Vox_string_view

let rec (end_of @ total) (s : string) (i : {i : int | 0 <= i && i <= Iarray.length (View.contents s)}) : {e : int | e = line_end (View.contents s) i && i <= e && e <= Iarray.length (View.contents s)} =
  ghost_ (line_end_def (View.contents s) i; at_def (View.contents s) i);
  if i < View.length s && Maps_spec.code_of (View.get s i) <> 10 then end_of s (i + 1) else i
[@@decreases let i : int = i in View.length s - i]

(* A place is used up by asking for its line, and the answer comes with the next place. *)
type place = { from : int }
type step = Done | Line of text @@ aliased * place

let[@def] is_place (b : characters) (i : int) = 0 <= i && i <= Iarray.length b

(* All of the output is to come. *)
let (first @ total) (s : string) : {p : place | is_place (View.contents s) p.from && answers (lines_from (View.contents s) p.from) === output (View.contents s)} @ unique =
  ghost_ (output_def (View.contents s); is_place_def (View.contents s) 0); { from = 0 }

(* What was to come is the line and what is to come after it. After each line there is less, and nothing is lost at the end. *)
let (next @ total) (s : string) (p : {p : place | is_place (View.contents s) p.from} @ unique) :
    {r : step | match r with
      | Done -> answers (lines_from (View.contents s) p.from) === []
      | Line (t, later) -> answers (lines_from (View.contents s) p.from) === append t (answers (lines_from (View.contents s) later.from)) && is_place (View.contents s) later.from && p.from < later.from} @ unique =
  let b = ghost_ (View.contents s) in
  let i = p.from in
  ghost_ (is_place_def b i; lines_from_def b i; answers_def (lines_from b i));
  if i < View.length s then begin
    let e = end_of s i in
    let l = Scan.line_numbers s i e in
    let t = line_of (Quick.reply l) in
    ghost_ (answer_line_def (chars b i e); lines_from_def b (e + 1); is_place_def b (e + 1); lines_from_def b (Iarray.length b); is_place_def b (Iarray.length b); answers_def []);
    ghost_ (line_end_def b i);
    if e < View.length s then Line (t, { from = e + 1 }) else Line (t, { from = e })
  end else Done
