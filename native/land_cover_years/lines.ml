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

(* Gives [f] what is written for each line, in order. [f] hands a state on, and [seen] is any way to say how
   many lines a state has got. *)
let each (type a) (s : string) (seen : (a @ immutable -> int) @ total ghost)
    (f : (j : int) -> {o : Digits.text | o === answer (View.contents s) j} -> {x : a | seen x = j} -> {x : a | seen x = j + 1}) (x : {x : a | seen x = 0}) :
    {x : a | seen x = lines (View.contents s)} =
  let rec go : (j : {j : int | 0 <= j}) -> (i : {i : int | i = line_start (View.contents s) j && 0 <= i && j <= i
        && (if i < Iarray.length (View.contents s) then j + lines_from (View.contents s) i = lines (View.contents s) else j = lines (View.contents s))}) ->
      {x : a | seen x = j} -> {x : a | seen x = lines (View.contents s)} = fun j i x ->
    if i < View.length s then begin
      let e = end_of s i in
      ghost_ (end_is (View.contents s) i 0; answer_def (View.contents s) j; line_start_def (View.contents s) (j + 1); lines_from_def (View.contents s) i;
        lines_from_def (View.contents s) (e + 1); chars_def (View.contents s) e e);
      let out = Program.line (text_of s i (ghost_ e) e []) in
      let x = f j (Words.append out [10]) x in
      go (j + 1) (e + 1) x
    end else x in
  ghost_ (line_start_def (View.contents s) 0; lines_def (View.contents s); lines_from_def (View.contents s) 0);
  go 0 0 x
