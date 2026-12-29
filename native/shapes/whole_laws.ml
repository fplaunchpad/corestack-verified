(* The whole program, from the characters of the input to those of the output. *)
open Bigint
open Asked_laws
open Text_spec
open Text_laws
open Plain
module View = Vox_string_view

(* {1 One line}  [t] is a line of the input and [out] the one that is given out for it. [v] are the numbers of [t], and [a] those of [out].

   1 alone: some word is no whole number. 2 alone: the numbers are no question. One other number alone: the first reason of the rule that holds.
   Otherwise a 0 and the numbers of the answer. *)

let[@def] line_right (t : text) (out : text) : bool @ ghost = ghost_ (
  let v = values (cut t) in let a = values (cut (bare out)) in
  one_line out && is_cut t (cut t) && is_cut (bare out) (cut (bare out)) && neat 0 out && not (some_bad (cut (bare out)))
  && (if some_bad (cut t) then a === [ 1Z ] else a === said_for v))
let (line_told @ total) (t : text) : {u : unit | line_right t (answer_line t)} = ghost_ (
  let w = cut t in let r = Reading.reply (numbers_of w) in let out = answer_line t in
  cut_is t; cut_is (bare out); answer_line_def t; line_right_def t out; numbers_told w; reply_told (numbers_of w);
  written_told r; is_line_of_def r out)

(* {1 All lines} *)

let rec (amount_0 @ total) (l : t list) : {u : unit | 0Z <= amount l} = amount_def l; match l with [] -> () | _ :: rest -> amount_0 rest

(* As many lines are given out as there are, in the same order, and each is right. *)
let[@def] rec all_right (l : text list) (out : text list) : bool @ ghost = ghost_ (
  match l, out with [], [] -> true | t :: l, o :: out -> line_right t o && all_right l out | _ -> false)
let rec (all_told @ total) (l : text list) : {u : unit | all_right l (answers l)} =
  answers_def l; all_right_def l (answers l); match l with [] -> () | t :: rest -> ghost_ (line_told t); all_told rest

(* The program is asked for one piece after the other until there is none, as run.ml does. *)
let rec (numbers_asked @ total) (s : string) (p : {p : Program.standing | Program.is_place (View.contents s) p}) : {r : text list | together r === Program.to_come (View.contents s) p} =
  ghost_ (amount_0 p.todo; amount_def p.todo; together_def []);
  match Program.next s p with
  | Program.Done -> []
  | Program.Piece (t, later) -> ghost_ (amount_0 later.todo); let more = numbers_asked s later in ghost_ (together_def (t :: more)); t :: more
[@@decreases (Stdlib.( - ) (View.length s) p.Program.from), (amount p.Program.todo)]

(* For every input the pieces joined are the lines of the definition one behind the other, and each of these is right by the second statement for the line
   of the input in its place. *)
let[@def] all_says (b : characters) (pieces : text list) : bool @ ghost = ghost_ (let l = lines_from b 0 in together pieces === together (output b) && cut_into b l && all_right l (output b))
let (everything @ total) (s : string) : {r : text list | all_says (View.contents s) r} =
  let p = Program.first s in let r = numbers_asked s p in
  ghost_ (let b = View.contents s in Program.to_come_def b p; all_says_def b r; output_def b; cut_told b; all_told (lines_from b 0)); r
