(* A whole input of lines as it runs. *)
open Map_spec
open Lines_spec
module View = Vox_string_view

let rec (end_of @ total) (s : string) (i : {i : int | 0 <= i && i <= Iarray.length (View.contents s)}) : {e : int | e = line_end (View.contents s) i} =
  ghost_ (line_end_def (View.contents s) i);
  if i < View.length s && Map.byte_of s i <> 10 then end_of s (i + 1) else i
[@@decreases let i : int = i in View.length s - i]

(* The bytes from [i] on, from the last to the first. [l] are those from [at] on. *)
let rec (text_of @ total) (s : string) (i : {i : int | 0 <= i}) (stop : {e : int | i <= e} @ ghost) (at : {a : int | i <= a && a <= stop}) (l : {l : Digits.text | l === chars (View.contents s) at stop}) :
    {l : Digits.text | l === chars (View.contents s) i stop} =
  if at = i then l else begin
    ghost_ (chars_def (View.contents s) (at - 1) stop);
    text_of s i stop (at - 1) (Map.byte_of s (at - 1) :: l)
  end
[@@decreases let i : int = i in let at : int = at in at - i]

(* {1 The answers, one at a time} *)

(* The next line is [j], and it begins at byte [i]. *)
type place = { j : int; i : int }

let[@def] is_place (b : bytes) (p : place) =
  0 <= p.j && p.j <= p.i && p.i = line_start b p.j && (if p.i < Iarray.length b then p.j + lines_from b p.i = lines b else p.j = lines b)

let (first @ total) (s : string) : {p : place | is_place (View.contents s) p && p.j = 0} @ unique =
  ghost_ (is_place_def (View.contents s) { j = 0; i = 0 }; line_start_def (View.contents s) 0; lines_def (View.contents s); lines_from_def (View.contents s) 0);
  { j = 0; i = 0 }

type step = Done | Line of Digits.text @@ aliased * place

(* A place is used up by asking for its answer, and the answer comes with the place of the next line. After the last line
   there is none. *)
let (next @ total) (s : string) (p : {p : place | is_place (View.contents s) p} @ unique) :
    {r : step | match r with
      | Done -> p.j = lines (View.contents s)
      | Line (o, later) -> p.j < lines (View.contents s) && o === answer (View.contents s) p.j && later.j = p.j + 1 && is_place (View.contents s) later} @ unique =
  let j = p.j in let i = p.i in
  ghost_ (is_place_def (View.contents s) p);
  if i < View.length s then begin
    let e = end_of s i in
    ghost_ (end_is (View.contents s) i 0; answer_def (View.contents s) j; line_start_def (View.contents s) (j + 1); lines_from_def (View.contents s) i;
      lines_from_def (View.contents s) (e + 1); fits (View.contents s) (if e < View.length s then e + 1 else e); chars_def (View.contents s) e e; is_place_def (View.contents s) { j = j + 1; i = e + 1 });
    let out = Program.line (text_of s i (ghost_ e) e []) in
    Line (Words.append out [10], { j = j + 1; i = e + 1 })
  end else Done
